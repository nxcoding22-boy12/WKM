from __future__ import annotations

import base64
import hashlib
import html
import json
import logging
import mimetypes
import os
import random
import re
import shutil
import sqlite3
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from bs4 import BeautifulSoup
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from dotenv import load_dotenv
from ebooklib import epub
from seleniumbase import Driver
from selenium.common.exceptions import (
    InvalidSessionIdException,
    NoSuchWindowException,
    TimeoutException,
    WebDriverException,
)
import telebot

telebot.logger.setLevel(logging.INFO)

# ---------------------------------------------------------------------------
# Configuration — fully local (SQLite on this PC, no shared Postgres)
# ---------------------------------------------------------------------------

BASE_DIR = Path(__file__).resolve().parent
load_dotenv(BASE_DIR / ".env")

BOT_TOKEN = os.environ.get("BOT_TOKEN", "").strip()
if not BOT_TOKEN:
    raise SystemExit(
        "BOT_TOKEN is missing. Copy .env.example to .env and set BOT_TOKEN "
        "from @BotFather."
    )

def parse_id_list(raw: str) -> set[int]:
    """Accept '123', '123,456', '123, 456', '123 456' style lists."""
    if not raw or not str(raw).strip():
        return set()
    parts = re.split(r"[,;\s]+", str(raw).strip())
    out: set[int] = set()
    for part in parts:
        part = part.strip()
        if part.lstrip("-").isdigit():
            out.add(int(part))
    return out


# Who may use the bot. Empty = anyone who can message it.
ALLOWED_USER_IDS = parse_id_list(os.environ.get("ALLOWED_USER_IDS", ""))

# Admins: immune to CHAPTER_CAP and DAILY_TASK_LIMIT. Comma/space separated.
ADMIN_USER_IDS = parse_id_list(os.environ.get("ADMIN_USER_IDS", ""))

# Optional chat that receives a *copy* of finished books (not an admin privilege).
ADMIN_CHAT_ID = os.environ.get("ADMIN_CHAT_ID", "").strip()
OUTPUT_GROUPS = [
    item.strip()
    for item in os.environ.get("OUTPUT_GROUPS", "").split(",")
    if item.strip()
]

CHROME_PROFILE_DIR = BASE_DIR / os.environ.get(
    "CHROME_PROFILE_DIR", "data/chrome-profile"
)
DATA_DIR = BASE_DIR / "data"
LIBRARY_DIR = DATA_DIR / "library"
SQLITE_PATH = DATA_DIR / "worker.sqlite3"

PROGRESS_UPDATE_SECONDS = int(os.environ.get("PROGRESS_UPDATE_SECONDS", "25"))

_legacy = os.environ.get("CHAPTER_THROTTLE_SECONDS")
if _legacy is not None:
    _mid = max(0.0, float(_legacy))
    CHAPTER_THROTTLE_MIN = max(0.0, _mid * 0.75)
    CHAPTER_THROTTLE_MAX = max(CHAPTER_THROTTLE_MIN, _mid * 1.25)
else:
    CHAPTER_THROTTLE_MIN = max(
        0.0, float(os.environ.get("CHAPTER_THROTTLE_MIN", "10"))
    )
    CHAPTER_THROTTLE_MAX = max(
        CHAPTER_THROTTLE_MIN,
        float(os.environ.get("CHAPTER_THROTTLE_MAX", "18")),
    )


def next_chapter_throttle() -> float:
    if CHAPTER_THROTTLE_MAX <= 0:
        return 0.0
    if CHAPTER_THROTTLE_MAX <= CHAPTER_THROTTLE_MIN:
        return CHAPTER_THROTTLE_MIN
    return random.uniform(CHAPTER_THROTTLE_MIN, CHAPTER_THROTTLE_MAX)


# 0 or empty = no chapter cap (full novel / any range). Same idea as leaving
# ALLOWED_USER_IDS empty for a private bot.
_raw_cap = (os.environ.get("CHAPTER_CAP") or "0").strip()
DEFAULT_CHAPTER_CAP = int(_raw_cap) if _raw_cap.isdigit() else 0
DAILY_TASK_LIMIT = int(os.environ.get("DAILY_TASK_LIMIT", "0") or "0")

WTR_HOSTS = {"wtr-lab.com", "www.wtr-lab.com"}

bot = telebot.TeleBot(BOT_TOKEN, threaded=True)

DATA_DIR.mkdir(parents=True, exist_ok=True)
LIBRARY_DIR.mkdir(parents=True, exist_ok=True)
CHROME_PROFILE_DIR.mkdir(parents=True, exist_ok=True)

stop_event = threading.Event()
pending_download: dict[int, dict[str, Any]] = {}


def is_wtr_url(url: str) -> bool:
    try:
        host = (urllib.parse.urlparse(url).hostname or "").lower()
    except Exception:
        return False
    return host in WTR_HOSTS


def user_allowed(user_id: int) -> bool:
    if not ALLOWED_USER_IDS:
        return True
    return user_id in ALLOWED_USER_IDS


def is_admin(user_id: int) -> bool:
    """Admins skip chapter cap and daily task limits."""
    return user_id in ADMIN_USER_IDS

# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------

class TaskCancelled(Exception):
    pass


class WtrError(Exception):
    pass


class ManualChallengeRequired(WtrError):
    pass


class ChapterLocked(WtrError):
    def __init__(self, chapter_no: int):
        self.chapter_no = chapter_no
        super().__init__(f"Chapter {chapter_no} is AI-locked on WTR-Lab")


class DeadBrowser(WtrError):
    pass


DEAD_SESSION_MARKERS = (
    "invalid session id",
    "no such window",
    "target window already closed",
    "not connected to devtools",
    "web view not found",
    "chrome not reachable",
    "disconnected",
)


def is_dead_session(error: BaseException) -> bool:
    text = f"{type(error).__name__}: {error}".lower()
    return any(marker in text for marker in DEAD_SESSION_MARKERS)


def user_facing_error(error: BaseException) -> str:
    if isinstance(error, ChapterLocked):
        return (
            f"Stopped at chapter {error.chapter_no}: later chapters are still "
            "AI-locked on WTR-Lab (paywall / unlock bar)."
        )
    if isinstance(error, ManualChallengeRequired):
        return "Cloudflare Turnstile auto-solve failed. Awaiting human intervention in Chrome."
    if is_dead_session(error) or isinstance(error, DeadBrowser):
        return "Chrome closed or the browser session died. The worker will reopen Chrome and retry."
    if isinstance(error, TimeoutException) or "script timeout" in str(error).lower():
        return "WTR-Lab took too long to respond (timeout)."
    if isinstance(error, WtrError):
        return str(error)[:400]
    return "The download failed. Cached chapters are kept for a later retry."


def novel_status_label(value: Any) -> str:
    # WTR-Lab serie_data.status: 0 Ongoing, 1 Completed, 2 Hiatus, 3 Dropped
    mapping = {
        0: "Ongoing",
        1: "Completed",
        2: "Hiatus",
        3: "Dropped",
        "0": "Ongoing",
        "1": "Completed",
        "2": "Hiatus",
        "3": "Dropped",
        "ongoing": "Ongoing",
        "completed": "Completed",
        "complete": "Completed",
        "finished": "Completed",
        "hiatus": "Hiatus",
        "dropped": "Dropped",
    }
    if isinstance(value, str):
        key = value.strip().lower()
        return mapping.get(key, mapping.get(value, value.strip() or "Unknown"))
    return mapping.get(value, str(value if value is not None else "Unknown"))


def looks_mostly_cjk(text: str) -> bool:
    if not text:
        return False
    cjk = sum(1 for ch in text if "\u4e00" <= ch <= "\u9fff")
    letters = sum(1 for ch in text if ch.isalpha() or ("\u4e00" <= ch <= "\u9fff"))
    return letters > 0 and (cjk / letters) >= 0.4



# ---------------------------------------------------------------------------
# Local SQLite task queue (replaces shared Postgres)
# ---------------------------------------------------------------------------

def local_db() -> sqlite3.Connection:
    conn = sqlite3.connect(SQLITE_PATH, timeout=60)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute("PRAGMA busy_timeout=30000;")
    return conn


def setup_local_db():
    conn = local_db()
    try:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS tasks (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                chat_id INTEGER NOT NULL,
                user_id INTEGER NOT NULL,
                username TEXT,
                url TEXT NOT NULL,
                chapter_range TEXT NOT NULL DEFAULT 'all',
                status TEXT NOT NULL DEFAULT 'pending',
                novel_title TEXT,
                total_chapters INTEGER,
                error TEXT,
                created_at TEXT DEFAULT (datetime('now')),
                completed_at TEXT,
                last_progress_at TEXT
            );

            CREATE INDEX IF NOT EXISTS tasks_status_idx
                ON tasks (status, id);

            CREATE TABLE IF NOT EXISTS novels (
                novel_id TEXT PRIMARY KEY,
                source_url TEXT NOT NULL,
                title TEXT,
                author TEXT,
                synopsis TEXT,
                cover_url TEXT,
                updated_at TEXT DEFAULT CURRENT_TIMESTAMP
            );

            CREATE TABLE IF NOT EXISTS chapters (
                novel_id TEXT NOT NULL,
                chapter_no INTEGER NOT NULL,
                chapter_id TEXT,
                title TEXT,
                xhtml_path TEXT NOT NULL,
                downloaded_at TEXT DEFAULT CURRENT_TIMESTAMP,
                PRIMARY KEY (novel_id, chapter_no)
            );

            CREATE TABLE IF NOT EXISTS task_cache (
                task_id INTEGER PRIMARY KEY,
                novel_id TEXT,
                epub_path TEXT,
                display_title TEXT,
                updated_at TEXT DEFAULT CURRENT_TIMESTAMP
            );

            CREATE TABLE IF NOT EXISTS settings (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );
            """
        )
        conn.execute(
            "INSERT OR IGNORE INTO settings(key, value) VALUES ('chapter_cap', ?)",
            (str(DEFAULT_CHAPTER_CAP),),
        )
        conn.commit()
    finally:
        conn.close()


def get_chapter_cap() -> int:
    """Return max chapter span, or 0 for unlimited."""
    conn = local_db()
    try:
        row = conn.execute(
            "SELECT value FROM settings WHERE key='chapter_cap'"
        ).fetchone()
        if not row:
            return DEFAULT_CHAPTER_CAP
        return max(0, int(row["value"]))
    except Exception:
        return DEFAULT_CHAPTER_CAP
    finally:
        conn.close()


def apply_range_cap(chapter_range: str, unlimited: bool = False) -> str:
    """Clamp range only when a positive CHAPTER_CAP is configured."""
    if unlimited:
        return chapter_range
    cap = get_chapter_cap()
    if cap <= 0:
        return chapter_range  # unlimited
    text = (chapter_range or "all").strip().lower()
    if text in ("", "all", "full"):
        return f"1 {cap}"
    numbers = [int(n) for n in re.findall(r"\d+", text)]
    if len(numbers) == 1:
        start = end = numbers[0]
    elif len(numbers) >= 2:
        start, end = numbers[0], numbers[1]
    else:
        return chapter_range
    start = max(1, start)
    if end < start:
        end = start
    if end - start + 1 > cap:
        end = start + cap - 1
    return f"{start} {end}"


def normalize_novel_url(url: str) -> str:
    """Strip query/fragment so the same novel matches across retries."""
    try:
        parts = urllib.parse.urlsplit(url.strip())
        path = parts.path.rstrip("/") or "/"
        return urllib.parse.urlunsplit(
            (parts.scheme.lower(), parts.netloc.lower(), path, "", "")
        )
    except Exception:
        return (url or "").strip().lower()


def count_recent_tasks(user_id: int, hours: int = 24) -> int:
    """Count tasks that consume daily quota (not pure retries of failures)."""
    conn = local_db()
    try:
        row = conn.execute(
            """
            SELECT COUNT(*) AS c FROM tasks
            WHERE user_id = ?
              AND status IN ('pending', 'running', 'done', 'upload_failed')
              AND created_at >= datetime('now', ?)
            """,
            (user_id, f"-{hours} hours"),
        ).fetchone()
        return int(row["c"])
    finally:
        conn.close()


def is_same_link_retry(user_id: int, url: str, hours: int = 24) -> bool:
    """
    True if this user already started the same novel recently and the latest
    attempt for that link was not a full success — resend is a resume and
    does not consume another daily task slot.
    """
    target = normalize_novel_url(url)
    conn = local_db()
    try:
        rows = conn.execute(
            """
            SELECT url, status FROM tasks
            WHERE user_id = ?
              AND created_at >= datetime('now', ?)
            ORDER BY id DESC
            LIMIT 50
            """,
            (user_id, f"-{hours} hours"),
        ).fetchall()
        for row in rows:
            if normalize_novel_url(row["url"]) != target:
                continue
            # Latest row for this novel decides: only free-retry if not fully done.
            return row["status"] != "done"
        return False
    finally:
        conn.close()


def insert_task(
    chat_id: int,
    user_id: int,
    url: str,
    chapter_range: str,
    username: Optional[str] = None,
    unlimited_cap: bool = False,
) -> tuple[Optional[int], Optional[str]]:
    """Returns (task_id, error_message). error_message is None on success."""
    if not is_wtr_url(url):
        return None, "Only wtr-lab.com links are supported."

    # Admins ignore chapter cap and daily task limits.
    if is_admin(user_id):
        unlimited_cap = True

    retry = is_same_link_retry(user_id, url)

    if DAILY_TASK_LIMIT > 0 and not unlimited_cap and not retry:
        used = count_recent_tasks(user_id)
        if used >= DAILY_TASK_LIMIT:
            return None, (
                f"Daily limit reached ({DAILY_TASK_LIMIT} task(s) / 24h). "
                "You can still re-send a novel you already started today "
                "(failed/partial) to resume from cache. New novels must wait."
            )

    chapter_range = apply_range_cap(chapter_range, unlimited=unlimited_cap)

    conn = local_db()
    try:
        cur = conn.execute(
            """
            INSERT INTO tasks (chat_id, user_id, username, url, chapter_range, status)
            VALUES (?, ?, ?, ?, ?, 'pending')
            """,
            (chat_id, user_id, username, url, chapter_range),
        )
        conn.commit()
        return int(cur.lastrowid), None
    finally:
        conn.close()


def claim_task() -> Optional[dict]:
    conn = local_db()
    try:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            """
            SELECT * FROM tasks
            WHERE status = 'pending'
            ORDER BY id ASC
            LIMIT 1
            """
        ).fetchone()
        if not row:
            conn.commit()
            return None
        conn.execute(
            """
            UPDATE tasks
            SET status = 'running', last_progress_at = datetime('now')
            WHERE id = ? AND status = 'pending'
            """,
            (row["id"],),
        )
        conn.commit()
        return dict(row)
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def recover_interrupted_tasks():
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET status = 'pending'
            WHERE status = 'running'
            """
        )
        conn.commit()
    finally:
        conn.close()


def update_task_metadata(task_id: int, title: str, total: int):
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET novel_title = ?, total_chapters = ?,
                last_progress_at = datetime('now')
            WHERE id = ?
            """,
            (title, total, task_id),
        )
        conn.commit()
    finally:
        conn.close()


def touch_progress(task_id: int):
    conn = local_db()
    try:
        conn.execute(
            "UPDATE tasks SET last_progress_at = datetime('now') WHERE id = ?",
            (task_id,),
        )
        conn.commit()
    except Exception:
        pass
    finally:
        conn.close()


def is_cancelled(task_id: int) -> bool:
    conn = local_db()
    try:
        row = conn.execute(
            "SELECT status FROM tasks WHERE id = ?", (task_id,)
        ).fetchone()
        return bool(row and row["status"] == "cancelled")
    finally:
        conn.close()


def mark_done(task_id: int):
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET status = 'done', completed_at = datetime('now')
            WHERE id = ? AND status != 'cancelled'
            """,
            (task_id,),
        )
        conn.commit()
    finally:
        conn.close()


def mark_failed(task_id: int, error: str = ""):
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET status = 'failed', error = ?, completed_at = datetime('now')
            WHERE id = ? AND status != 'cancelled'
            """,
            ((error or "")[:500], task_id),
        )
        conn.commit()
    finally:
        conn.close()


def requeue_task(task_id: int):
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET status = 'pending'
            WHERE id = ? AND status NOT IN ('cancelled', 'done')
            """,
            (task_id,),
        )
        conn.commit()
    finally:
        conn.close()


def mark_upload_failed(task_id: int):
    conn = local_db()
    try:
        conn.execute(
            """
            UPDATE tasks
            SET status = 'upload_failed', completed_at = datetime('now')
            WHERE id = ? AND status != 'cancelled'
            """,
            (task_id,),
        )
        conn.commit()
    finally:
        conn.close()


def cancel_user_tasks(user_id: int) -> int:
    conn = local_db()
    try:
        cur = conn.execute(
            """
            UPDATE tasks
            SET status = 'cancelled', completed_at = datetime('now')
            WHERE user_id = ? AND status IN ('pending', 'running')
            """,
            (user_id,),
        )
        conn.commit()
        return cur.rowcount
    finally:
        conn.close()


def list_user_queue(user_id: int) -> list[dict]:
    conn = local_db()
    try:
        rows = conn.execute(
            """
            SELECT id, status, url, chapter_range, novel_title, created_at
            FROM tasks
            WHERE user_id = ? AND status IN ('pending', 'running')
            ORDER BY id ASC
            """,
            (user_id,),
        ).fetchall()
        return [dict(r) for r in rows]
    finally:
        conn.close()

# ---------------------------------------------------------------------------
# Chapter / novel cache helpers (same SQLite file as the task queue)
# ---------------------------------------------------------------------------

def cache_has_chapter(novel_id: str, chapter_no: int) -> bool:
    conn = local_db()
    try:
        row = conn.execute(
            """
            SELECT xhtml_path FROM chapters
            WHERE novel_id=? AND chapter_no=?
            """,
            (novel_id, chapter_no),
        ).fetchone()

        if not (row and Path(row["xhtml_path"]).is_file()):
            return False

        try:
            text = Path(row["xhtml_path"]).read_text(encoding="utf-8")
        except Exception:
            return False

        # Older builds left WTR-Lab glossary slots (※12⛬) in the XHTML.
        # Treat those as missing so the chapter is fetched and filled in.
        if xhtml_has_unresolved_placeholders(text):
            print(
                f"[CACHE] Re-download chapter {chapter_no}: "
                "unresolved glossary placeholders in cached XHTML"
            )
            return False

        return True
    finally:
        conn.close()


def cache_chapter(
    novel_id: str,
    chapter_no: int,
    chapter_id: str,
    title: str,
    file_path: Path,
):
    conn = local_db()
    try:
        conn.execute(
            """
            INSERT INTO chapters(novel_id, chapter_no, chapter_
