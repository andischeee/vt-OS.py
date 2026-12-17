#!/usr/bin/env python3
# VTOS — Vibecoded Terminal Operating System 
# Python terminal environment for Linux

import curses
import math
import os
import sys
import time
import shutil
import socket
import subprocess
import platform
import ast
import operator
import json
import calendar as calendar_module
import datetime as datetime_module
import shlex
import hashlib
import hmac
import secrets
import random
import atexit
import re
import csv
import io
import struct
import zlib
import base64
import textwrap
import threading
import queue
import errno
import signal
import locale
import ipaddress
import html as html_module
import ssl
import urllib.request
import urllib.parse
import urllib.error
import http.cookiejar
from array import array
from html.parser import HTMLParser
from pathlib import Path

try:
    import psutil
except ImportError:
    psutil = None

VERSION = "2.3"
HOME = Path.home()
CONFIG = HOME / ".config" / "vtos"
DATA = HOME / ".local" / "share" / "vtos"
NOTES = DATA / "notes.txt"
ORIGINAL_TZ = os.environ.get("TZ")   # TZ of the shell VTOS was started from
os.environ.setdefault("ESCDELAY", "50")   # Esc reacts quickly (default is 1 second)

def private_dir(path):
    # VTOS keeps notes, to-dos and the lock record here: only the owner may enter (mode 700), also for folders made by older versions.
    path.mkdir(parents=True, exist_ok=True, mode=0o700)
    try: os.chmod(path, 0o700)
    except OSError: pass

private_dir(CONFIG)
private_dir(DATA)

# ─────────────────────────────────────────────
# Colors
# ─────────────────────────────────────────────

THEMES = {
    "cyan": {
        "accent": curses.COLOR_CYAN,
        "secondary": curses.COLOR_BLUE,
    },
    "green": {
        "accent": curses.COLOR_GREEN,
        "secondary": curses.COLOR_CYAN,
    },
    "magenta": {
        "accent": curses.COLOR_MAGENTA,
        "secondary": curses.COLOR_BLUE,
    },
    "amber": {"accent": curses.COLOR_YELLOW, "secondary": curses.COLOR_RED},
    "red": {"accent": curses.COLOR_RED, "secondary": curses.COLOR_YELLOW},
    "blue": {"accent": curses.COLOR_BLUE, "secondary": curses.COLOR_CYAN},
    "white": {"accent": curses.COLOR_WHITE, "secondary": curses.COLOR_MAGENTA},
}

# vt> Find colors: "theme" follows the system theme, the others are fixed.
FIND_COLORS = {
    "theme": None,
    "cyan": curses.COLOR_CYAN,
    "green": curses.COLOR_GREEN,
    "amber": curses.COLOR_YELLOW,
    "red": curses.COLOR_RED,
    "magenta": curses.COLOR_MAGENTA,
    "blue": curses.COLOR_BLUE,
    "white": curses.COLOR_WHITE,
}

theme_name = "cyan"
SETTINGS = {"theme":"cyan", "time_format":"24h", "date_format":"%d.%m.%Y",
            "timezone":"local", "refresh_rate":1, "show_seconds":True, "confirm_external":True, "dashboard_extra":True,
            "show_hidden":False, "file_icons":True, "process_sort":"memory", "confirm_kill":True,
            "week_start":"monday", "package_list":100, "clock_style":"blocks",
            "find_color":"theme", "find_results":10, "sleep_after":5, "lock_after":10,
            "graphics":"auto", "lock_clock":True, "image_style":"unicode_color", "video_fps":12, "notify_time":8,
            "hide_hints":False, "volume":80, "music_dir":"", "badapple_path":"", "find_save_cookies":False}
DEFAULT_SETTINGS = dict(SETTINGS)


# ─────────────────────────────────────────────
# Graphics symbols: Unicode or ASCII (2.2; 2.3 adds Bottom hints, Wi-Fi repair, audio and the Player)
# ─────────────────────────────────────────────
# VTOS is drawn with Unicode symbols. When ASCII mode is on, every text that is drawn passes through gfx(), which turns
# the symbols into plain look-alikes: ▲ ▼ █ ▒ │ ─ ● ✕ ↑↓  ->  ^ v # : | - o x. Settings → "Unicode / ASCII":
# Auto (default) picks ASCII on the Linux console (TERM=linux) and in a terminal without a UTF-8 locale.

GRAPHICS_CHOICES = ("auto", "unicode", "ascii")
GFX = {"unicode": True}
ASCII_TERMS = {"linux", "vt100", "vt102", "vt220", "dumb", "ansi", "cons25", "unknown", ""}
ASCII_SYMBOLS = {
    # frames and lines
    "─": "-", "━": "-", "│": "|", "┃": "|", "┌": "+", "┐": "+", "└": "+", "┘": "+", "├": "+", "┤": "+", "┬": "+", "┴": "+", "┼": "+",
    "═": "=", "║": "|", "╔": "+", "╗": "+", "╚": "+", "╝": "+",
    # blocks and bars
    "█": "#", "▓": "#", "▒": ":", "░": ".", "▂": "_", "▄": ".", "▆": ":", "▀": "^",
    # triangles, arrows
    "▲": "^", "▼": "v", "▾": "v", "▴": "^", "▶": ">", "◀": "<", "❯": ">", "↑": "^", "↓": "v", "←": "<", "→": ">", "↰": "<", "↵": "~", "⇄": "~",
    # dots, marks
    "●": "o", "○": ".", "•": "*", "·": ".", "✕": "x", "☑": "v", "␣": "_", "✎": "/",
    # punctuation
    "…": "...", "—": "-", "–": "-", "‘": "'", "’": "'", "“": '"', "”": '"',
    # file icons and menu icons
    "📁": "+", "📄": "-", "🎮": "G", "⌂": "H", "⏻": "P", "⚙": "*", "◉": "O", "◎": "@", "⊕": "+", "⌘": "%", "▤": "=", "▥": "#",
    "▦": ":", "∑": "S", "◷": "t", "⏲": "T", "◴": "w", "⚿": "k", "♪": "M", "◐": "B", "◈": "S",
}
ASCII_TABLE = {ord(k): v for k, v in ASCII_SYMBOLS.items()}
for _code in range(0x2800, 0x2900):      # Braille pattern -> dots only: a cell with 3 or more dots is ":", a sparser one "."
    _dots = bin(_code - 0x2800).count("1")
    ASCII_TABLE[_code] = " " if _dots == 0 else "." if _dots <= 2 else ":"

def console_prefers_ascii():
    term = os.environ.get("TERM", "").lower()
    if term in ASCII_TERMS: return True
    try: encoding = (locale.getpreferredencoding(False) or "").lower()
    except Exception: encoding = ""
    return "utf" not in encoding

def apply_graphics():
    choice = SETTINGS.get("graphics", "auto")
    if choice == "unicode": GFX["unicode"] = True
    elif choice == "ascii": GFX["unicode"] = False
    else: GFX["unicode"] = not console_prefers_ascii()

def graphics_label():
    choice = SETTINGS.get("graphics", "auto")
    if choice == "unicode": return "Unicode"
    if choice == "ascii": return "ASCII"
    return "Auto (" + ("Unicode" if GFX["unicode"] else "ASCII") + ")"

def preload_graphics():
    # Called before the first screen is drawn (the full settings are loaded later, during the boot logo).
    try:
        data = json.loads((CONFIG / "settings.json").read_text(encoding="utf-8"))
        if isinstance(data, dict) and data.get("graphics") in GRAPHICS_CHOICES: SETTINGS["graphics"] = data["graphics"]
    except Exception:
        pass
    apply_graphics()

def gfx(text):
    return text if GFX["unicode"] else text.translate(ASCII_TABLE)

apply_graphics()


def init_colors():
    curses.start_color()
    curses.use_default_colors()
    curses.init_pair(1, curses.COLOR_WHITE, -1)
    curses.init_pair(2, curses.COLOR_BLACK, THEMES.get(theme_name, THEMES["cyan"])["accent"])
    curses.init_pair(3, curses.COLOR_CYAN, -1)
    curses.init_pair(4, curses.COLOR_GREEN, -1)
    curses.init_pair(5, curses.COLOR_YELLOW, -1)
    curses.init_pair(6, curses.COLOR_RED, -1)
    curses.init_pair(7, curses.COLOR_MAGENTA, -1)
    curses.init_pair(8, curses.COLOR_BLUE, -1)
    curses.init_pair(9, THEMES.get(theme_name, THEMES["cyan"])["accent"], -1)
    curses.init_pair(10, THEMES.get(theme_name, THEMES["cyan"])["accent"], -1)
    curses.init_pair(13, THEMES.get(theme_name, THEMES["cyan"])["secondary"], -1)
    curses.init_pair(14, curses.COLOR_BLACK, curses.COLOR_YELLOW)      # notifications: warning
    curses.init_pair(15, curses.COLOR_BLACK, curses.COLOR_RED)         # notifications: alert
    curses.init_pair(16, curses.COLOR_BLACK, curses.COLOR_GREEN)       # notifications: done / ok


def accent():
    return 9

def refresh_theme_pairs():
    theme = THEMES.get(theme_name, THEMES["cyan"])
    try:
        curses.init_pair(2, curses.COLOR_BLACK, theme["accent"])
        curses.init_pair(9, theme["accent"], -1)
        curses.init_pair(10, theme["accent"], -1)
        curses.init_pair(13, theme["secondary"], -1)
    except curses.error:
        pass


# ─────────────────────────────────────────────
# Helpers
# ─────────────────────────────────────────────

TEXT_CONTROL_CHARS = re.compile("[\x00-\x08\x0a-\x1f\x7f-\x9f\u2028\u2029\u200b\u200e\u200f\u202a-\u202e\u2066-\u2069]")


def clean_text(text):
    # Text from outside (file names, web pages, port banners, notes) must not act as a command of the screen: a carriage return would draw over the
    # start of the line, a line feed would break the layout, bidirectional marks would reverse the words. Such characters become "·", a tab becomes
    # one space. The length never changes, so columns stay where the callers computed them.
    text = str(text)
    if text.isprintable(): return text
    return TEXT_CONTROL_CHARS.sub("·", text.replace("\t", " "))


def safe_add(win, y, x, text, color=1):
    try:
        height, width = win.getmaxyx()
        if y < height and x < width:
            # A NUL character makes addstr raise ValueError (binary files in the viewer).
            win.addstr(y, x, gfx(clean_text(text))[:max(0, width - x - 1)],
                       curses.color_pair(color))
    except (curses.error, ValueError):
        pass


def center(win, y, text, color=1):
    try:
        _, width = win.getmaxyx()
        text = gfx(clean_text(text))
        x = max(0, (width - len(text)) // 2)
        safe_add(win, y, x, text, color)
    except Exception:
        pass


def hint_add(win, y, x, text, color=5):
    # Yellow key hints at the bottom of the apps (2.3). Settings → "Bottom hints" hides them in every app.
    if SETTINGS.get("hide_hints", False): return
    safe_add(win, y, x, text, color)


def hint_center(win, y, text, color=5):
    if SETTINGS.get("hide_hints", False): return
    center(win, y, text, color)


def hg(rows=1):
    # Rows that the content may use when the bottom hints are hidden (2.3): the lists and texts grow into the space of the hints.
    return rows if SETTINGS.get("hide_hints", False) else 0


def put_char(win, y, x, ch, color=1):
    # One symbol at any cell, also the last column / bottom-right corner (curses reports an error there, the symbol is drawn anyway).
    try: win.addstr(y, x, gfx(clean_text(ch)), curses.color_pair(color))
    except curses.error: pass


def box(win, title="", color=None):
    # Frame around a whole window, drawn with Unicode lines (plain + - | in ASCII mode).
    if color is None:
        color = accent()
    h, w = win.getmaxyx()
    if h < 2 or w < 2:
        return
    for x in range(1, w - 1):
        put_char(win, 0, x, "─", color); put_char(win, h - 1, x, "─", color)
    for y in range(1, h - 1):
        put_char(win, y, 0, "│", color); put_char(win, y, w - 1, "│", color)
    for y, x, ch in ((0, 0, "┌"), (0, w - 1, "┐"), (h - 1, 0, "└"), (h - 1, w - 1, "┘")):
        put_char(win, y, x, ch, color)
    if title:
        safe_add(win, 0, 2, f" {title} ", color)


def draw_hline(win, y, x, length, color=0):
    # Horizontal separator line ─ (one symbol per cell, so ASCII mode turns it into -)
    safe_add(win, y, x, "─" * max(0, length), color)


def draw_vline(win, y, x, length, color=0):
    for i in range(max(0, length)):
        safe_add(win, y + i, x, "│", color)


def framed_box(win, y, x, height, width, title="", color=None):
    # Thin-line frame with the title set into the top border: ┌──Title──┐
    # Used by Tetris and by the Snake map so both games share one look.
    if color is None:
        color = accent()
    if height < 2 or width < 2:
        return
    inner = width - 2
    title = str(title)[:inner]
    left = (inner - len(title)) // 2
    top_line = "┌" + "─" * left + title + "─" * (inner - left - len(title)) + "┐"
    safe_add(win, y, x, top_line, color)
    for row in range(1, height - 1):
        safe_add(win, y + row, x, "│", color)
        safe_add(win, y + row, x + width - 1, "│", color)
    safe_add(win, y + height - 1, x, "└" + "─" * inner + "┘", color)


def draw_scrollbar(win, top, height, offset, visible, total, color=None, x=None):
    # Scroll indicator on the right edge: a block that moves with the position, plus ▲ / ▼ only for the
    # directions in which there is more content. Nothing is drawn when everything fits on the screen.
    h, w = win.getmaxyx()
    if total <= visible or height < 3 or w < 8: return
    color = accent() if color is None else color
    x = w - 2 if x is None else x
    max_offset = max(1, total - visible)
    offset = max(0, min(offset, max_offset))
    track = height - 2
    thumb = max(1, min(track, round(track * visible / total)))
    thumb_top = round((track - thumb) * offset / max_offset)
    safe_add(win, top, x, "▲" if offset > 0 else " ", color)
    for i in range(track):
        inside = thumb_top <= i < thumb_top + thumb
        safe_add(win, top + 1 + i, x, "█" if inside else "│", color if inside else 1)
    safe_add(win, top + height - 1, x, "▼" if offset < total - visible else " ", color)


PAGE_UP_KEYS = tuple(k for k in (curses.KEY_PPAGE, getattr(curses, "KEY_A3", None), 2, 21) if k is not None)     # PgUp, numpad 9, Ctrl+B, Ctrl+U
PAGE_DOWN_KEYS = tuple(k for k in (curses.KEY_NPAGE, getattr(curses, "KEY_C3", None), 6, 4) if k is not None)   # PgDn, numpad 3, Ctrl+F, Ctrl+D
KEY_DEBUG = {"unknown": ""}      # the last escape sequence that could not be recognised (shown by Find)

NORMALIZED_KEYS = {"[5~": "PPAGE", "[6~": "NPAGE", "[H": "HOME", "OH": "HOME", "[1~": "HOME", "[7~": "HOME",
                   "[F": "END", "OF": "END", "[4~": "END", "[8~": "END",
                   "[A": "UP", "OA": "UP", "[B": "DOWN", "OB": "DOWN", "[C": "RIGHT", "OC": "RIGHT", "[D": "LEFT", "OD": "LEFT",
                   "[3~": "DC"}

def normalize_key(win, key):
    # Some terminals send PgUp / PgDn / Home / End as escape sequences that curses does not recognise. They then
    # arrive as Esc followed by characters (Esc closes the app, the rest is junk). Here such a sequence is read
    # to the end and turned into the proper key. A lone Esc stays Esc.
    if key != 27: return key
    seq = []
    win.timeout(15)
    try:
        while len(seq) < 6:
            nxt = win.getch()
            if nxt == -1: break
            seq.append(nxt)
            if len(seq) >= 2 and seq[0] in (91, 79) and 64 <= nxt <= 126: break
    finally:
        win.timeout(-1)
    if not seq: return 27
    name = NORMALIZED_KEYS.get("".join(chr(c) for c in seq if 0 < c < 256))
    if not name: KEY_DEBUG["unknown"] = "ESC " + " ".join(str(c) for c in seq)
    return getattr(curses, "KEY_" + name, -1) if name else -1


def pick_from_list(win, title, labels, hint="↑↓ select │ ENTER choose │ q cancel", subtitle="", subtitle_color=5,
                   extra=(), selected=0, color=None):
    # Generic list. Returns ("choose", index), ("key", key, index) for a key listed in `extra`, or None if cancelled.
    try: win.keypad(True)
    except Exception: pass
    color = accent() if color is None else color
    selected = max(0, min(selected, max(0, len(labels) - 1))); offset = 0
    while True:
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, f" {title} ", color)
        if subtitle: safe_add(win, 1, 2, subtitle[:max(10, w - 4)], subtitle_color)
        visible = max(1, h - 6 + hg(1))
        if selected < offset: offset = selected
        if selected >= offset + visible: offset = selected - visible + 1
        for i, label in enumerate(labels[offset:offset + visible]):
            pointer_line(win, 3 + i, 2, label[:max(10, w - 8)], i + offset == selected)
        draw_scrollbar(win, 3, visible, offset, visible, len(labels), color)
        if labels: safe_add(win, h - 3 + hg(1), 2, f"{selected + 1}/{len(labels)}", 4)
        hint_add(win, h - 2, 2, hint[:max(10, w - 4)], 5)
        win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(max(0, len(labels) - 1), selected + 1)
        elif key in PAGE_UP_KEYS: selected = max(0, selected - visible)
        elif key in PAGE_DOWN_KEYS: selected = min(max(0, len(labels) - 1), selected + visible)
        elif key == curses.KEY_HOME: selected = 0
        elif key == curses.KEY_END: selected = max(0, len(labels) - 1)
        elif key in (10, 13, curses.KEY_ENTER) and labels: return ("choose", selected)
        elif key in extra: return ("key", key, selected)


def wait_key(win, message="Press any key to continue"):
    h, w = win.getmaxyx()
    safe_add(win, h - 2, 2, message, 5)
    status_bar(win)
    win.refresh()
    win.getch()


PROMPT_CANCELLED = False

def prompt(win, message, initial=""):
    # Text input line. Esc cancels: returns "" and sets PROMPT_CANCELLED.
    global PROMPT_CANCELLED
    PROMPT_CANCELLED = False
    buffer = initial
    win.timeout(-1)
    try: curses.curs_set(1)
    except curses.error: pass
    while True:
        h, w = win.getmaxyx()
        limit = max(1, w - 6)
        safe_add(win, h - 3, 2, " " * max(0, w - 4), 1)
        safe_add(win, h - 2, 2, " " * max(0, w - 4), 1)
        safe_add(win, h - 3, 2, message, 5)
        safe_add(win, h - 2, 2, "❯ ", 4)
        safe_add(win, h - 2, 4, buffer[-limit:], 1)
        try: win.move(h - 2, min(w - 2, 4 + len(buffer[-limit:])))
        except curses.error: pass
        win.refresh()
        try: ch = win.get_wch()
        except curses.error: continue
        if ch in ("\n", "\r") or ch == curses.KEY_ENTER: break
        if ch == "\x1b": buffer = ""; PROMPT_CANCELLED = True; break
        if ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE: buffer = buffer[:-1]
        elif isinstance(ch, str) and ch.isprintable(): buffer += ch
    try: curses.curs_set(0)
    except curses.error: pass
    return buffer


def child_env():
    # The VTOS timezone setting must not leak into programs launched from VTOS.
    env = dict(os.environ)
    if ORIGINAL_TZ is None: env.pop("TZ", None)
    else: env["TZ"] = ORIGINAL_TZ
    return env


def run_external(win, command):
    """Temporarily leave curses to run an external command."""
    try:
        if SETTINGS.get("confirm_external",True):
            if prompt(win,"Run external command? y/N: ").strip().lower()!="y": return
        curses.def_prog_mode()
        curses.endwin()

        subprocess.run(command, shell=True, env=child_env())  # nosec B602 - the command is the one the person typed and confirmed

        input("\nPress Enter to return to VTOS...")
    except Exception as e:
        print(f"Error: {e}")
        input("Press Enter...")
    finally:
        curses.reset_prog_mode()
        curses.curs_set(0)
        win.clear()
        status_bar(win)
        win.refresh()


def pointer_line(win, y, x, text, is_selected, color=1):
    # Selection arrow is drawn in the theme color, the selected text keeps the highlight.
    if is_selected:
        safe_add(win, y, x, "▶", accent())
        safe_add(win, y, x + 2, text, 2)
    else:
        safe_add(win, y, x + 2, text, color)


def bar(value, maximum, length=20):
    if maximum <= 0:
        return "░" * length

    filled = int((value / maximum) * length)
    filled = min(length, max(0, filled))

    return "█" * filled + "░" * (length - filled)




def apply_timezone():
    zone = SETTINGS.get("timezone", "local")
    if zone == "local":
        if ORIGINAL_TZ is None: os.environ.pop("TZ", None)
        else: os.environ["TZ"] = ORIGINAL_TZ
    else: os.environ["TZ"] = zone
    if hasattr(time, "tzset"): time.tzset()

def clock_text():
    fmt = ("%I:%M:%S %p" if SETTINGS["time_format"] == "12h" else "%H:%M:%S") if SETTINGS.get("show_seconds", True) else ("%I:%M %p" if SETTINGS["time_format"] == "12h" else "%H:%M")
    return time.strftime(fmt)

def date_text():
    try: return time.strftime(SETTINGS["date_format"])
    except Exception: return time.strftime("%d.%m.%Y")

def compact_date_text():
    # Short variant of the chosen date format (weekday/month names abbreviated).
    fmt = SETTINGS.get("date_format", "%d.%m.%Y").replace("%A", "%a").replace("%B", "%b")
    try: return time.strftime(fmt)
    except Exception: return time.strftime("%d.%m.%Y")

def clock_format():
    # Same format string that clock_text() uses; needed by apps that format other timezones.
    if SETTINGS.get("time_format") == "12h":
        return "%I:%M:%S %p" if SETTINGS.get("show_seconds", True) else "%I:%M %p"
    return "%H:%M:%S" if SETTINGS.get("show_seconds", True) else "%H:%M"

# ─────────────────────────────────────────────
# Network indicator (top bar), battery, big clock
# ─────────────────────────────────────────────

NET_STATE = {"time": None, "bytes": None, "speed": 0.0, "ok": True}

def net_rx_bytes():
    # Total received bytes of all interfaces except loopback. Linux: /proc/net/dev; elsewhere (Windows, Android) psutil.
    # None = the system gives no access to network statistics.
    try:
        total = 0
        for line in Path("/proc/net/dev").read_text().splitlines()[2:]:
            name, _, data = line.partition(":")
            if name.strip() == "lo" or not data.split(): continue
            total += int(data.split()[0])
        return total
    except Exception:
        pass
    try:
        if psutil:
            counters = psutil.net_io_counters(pernic=True)
            if counters:
                return sum(c.bytes_recv for name, c in counters.items() if not name.lower().startswith("lo") and "loopback" not in name.lower())
    except Exception:
        pass
    return None

def net_speed():
    # Download speed in bytes/sec. It is re-measured once per refresh interval from Settings,
    # extra redraws (key presses) keep the last measured value.
    now = time.monotonic()
    interval = max(0.25, float(SETTINGS.get("refresh_rate", 1)))
    last = NET_STATE["time"]
    if last is None:
        first = net_rx_bytes()
        NET_STATE.update(time=now, bytes=first, speed=0.0, ok=first is not None)
    elif now - last >= interval * 0.9:
        current = net_rx_bytes()
        if current is not None and NET_STATE["bytes"] is not None:
            NET_STATE["speed"] = max(0.0, (current - NET_STATE["bytes"]) / (now - last))
        NET_STATE.update(time=now, bytes=current, ok=current is not None)
    return NET_STATE["speed"] if NET_STATE["ok"] else None     # None = no statistics available

def format_speed(bytes_per_sec):
    if bytes_per_sec is None: return "NO DATA".rjust(11)
    if bytes_per_sec < 1024: text = f"{bytes_per_sec:.0f} B/s"
    elif bytes_per_sec < 1024 ** 2: text = f"{bytes_per_sec / 1024:.1f} KB/s"
    elif bytes_per_sec < 1024 ** 3: text = f"{bytes_per_sec / 1024 ** 2:.1f} MB/s"
    else: text = f"{bytes_per_sec / 1024 ** 3:.1f} GB/s"
    return text.rjust(11)

def wifi_level():
    # 0 = no signal at all (no Wi-Fi adapter / not connected), 1..5 = signal strength.
    try:
        lines = Path("/proc/net/wireless").read_text().splitlines()[2:]
    except Exception:
        return 0
    best = 0
    for line in lines:
        parts = line.replace(":", " ").split()
        if len(parts) < 4: continue
        try:
            link = float(parts[2].rstrip(".")); level = float(parts[3].rstrip("."))
        except ValueError:
            continue
        if link > 0: percent = min(100.0, link / 70.0 * 100.0)
        elif level < 0: percent = max(0.0, min(100.0, 2 * (level + 100)))
        elif level >= 100: percent = max(0.0, min(100.0, 2 * (level - 256 + 100)))      # 2.3: some drivers give dBm as an unsigned byte (196 = -60 dBm)
        else: percent = 0.0
        if percent <= 0: continue
        best = max(best, 5 if percent >= 80 else 4 if percent >= 60 else 3 if percent >= 40 else 2 if percent >= 20 else 1)
    return best

def ethernet_connected(root="/sys/class/net"):
    # True if a physical (non-wireless, non-virtual) Ethernet adapter has a link.
    try:
        for path in Path(root).iterdir():
            if path.name == "lo" or (path / "wireless").exists() or (path / "phy80211").exists(): continue
            if "/devices/virtual/" in str(path.resolve()): continue
            if (path / "type").read_text().strip() != "1": continue
            state = (path / "operstate").read_text().strip()
            carrier = ""
            try: carrier = (path / "carrier").read_text().strip()
            except Exception: pass
            if state == "up" or (state == "unknown" and carrier == "1"): return True
    except Exception:
        pass
    return False

def wifi_text(level):
    return "✕" * 5 if level <= 0 else "●" * level + "○" * (5 - level)

# Connection indicator for the top bar. wifi_level() reads /proc/net/wireless, which does not exist on Windows
# and is blocked on newer Android, so the crosses used to appear even with a working connection. link_text()
# tries more sources and shows crosses only when no connection is found at all.
LINK_CACHE = {"text": None, "time": 0.0, "busy": False}

def signal_percent_level(percent):
    return 5 if percent >= 80 else 4 if percent >= 60 else 3 if percent >= 40 else 2 if percent >= 20 else 1 if percent > 0 else 0

def wifi_level_external():
    # Wi-Fi strength where /proc/net/wireless is unavailable. Returns 1..5, 0 = not connected, None = unknown.
    try:
        if os.name == "nt":
            out = subprocess.run(["netsh", "wlan", "show", "interfaces"], capture_output=True, timeout=3).stdout.decode("utf-8", "replace")
            match = re.search(r":\s*(\d{1,3})\s*%", out)      # the only line with a percent sign is "Signal"; works in any language
            return signal_percent_level(int(match.group(1))) if match else 0
        if shutil.which("termux-wifi-connectioninfo"):          # Android + Termux:API
            data = json.loads(subprocess.run(["termux-wifi-connectioninfo"], capture_output=True, timeout=4, text=True).stdout)
            state = str(data.get("supplicant_state", "")).upper()
            if state and state != "COMPLETED": return 0
            rssi = data.get("rssi")
            if isinstance(rssi, (int, float)) and rssi < 0:
                return signal_percent_level(max(0.0, min(100.0, 2 * (rssi + 100)))) or 1
    except Exception:
        pass
    try:                                                    # 2.3: Linux where /proc/net/wireless gives nothing: NetworkManager, then iw
        if shutil.which("nmcli"):
            env = child_env(); env["LC_ALL"] = "C"
            out = subprocess.run(["nmcli", "-t", "-f", "ACTIVE,SIGNAL", "dev", "wifi", "list", "--rescan", "no"], capture_output=True, text=True, timeout=3, env=env).stdout
            for line in out.splitlines():
                active, _, strength = line.partition(":")
                if active == "yes" and strength.strip().isdigit(): return signal_percent_level(int(strength)) or 1
        if shutil.which("iw"):
            for path in sorted(Path("/sys/class/net").iterdir()):
                if not (path / "wireless").exists(): continue
                out = subprocess.run(["iw", "dev", path.name, "link"], capture_output=True, text=True, timeout=3).stdout
                match = re.search(r"signal:\s*(-\d+)", out)
                if match: return signal_percent_level(max(0.0, min(100.0, 2 * (int(match.group(1)) + 100)))) or 1
    except Exception:
        pass
    return None

def wifi_associated(root="/sys/class/net"):
    # 2.3: True if a wireless interface is up (joined to a network), also when its signal strength cannot be read.
    try:
        for path in Path(root).iterdir():
            if (path / "wireless").exists() or (path / "phy80211").exists():
                if (path / "operstate").read_text().strip() == "up": return True
    except Exception:
        pass
    return False

def ethernet_connected_external():
    # Ethernet link where /sys/class/net is unavailable (Windows, some Android builds), via psutil.
    if not psutil or Path("/sys/class/net").exists(): return False
    try:
        for name, stats in psutil.net_if_stats().items():
            if stats.isup and re.match(r"(?i)^(ethernet|eth\d|en\d|enp|eno|ens)", name): return True
    except Exception:
        pass
    return False

def link_compute():
    if ethernet_connected() or ethernet_connected_external(): return "ETHERNET"
    level = wifi_level()
    if level <= 0: level = wifi_level_external() or 0
    if level > 0: return wifi_text(level)
    if local_ip() != "Unavailable": return "ONLINE"     # a route exists, but the link type or signal strength is unknown
    if wifi_associated(): return wifi_text(1)             # 2.3: joined to a network (no address yet), strength unknown: not crosses
    return wifi_text(0)                                    # really no connection: crosses

def link_worker():
    try: LINK_CACHE.update(text=link_compute(), time=time.monotonic())
    except Exception: pass
    finally: LINK_CACHE["busy"] = False

def link_text():
    # Cached for 3 seconds; slow lookups (netsh, termux-wifi-connectioninfo) run in a background thread.
    now = time.monotonic()
    if LINK_CACHE["text"] is None:
        try: LINK_CACHE.update(text=link_compute(), time=now)
        except Exception: LINK_CACHE.update(text=wifi_text(0), time=now)
    elif now - LINK_CACHE["time"] > 3 and not LINK_CACHE["busy"]:
        LINK_CACHE["busy"] = True
        threading.Thread(target=link_worker, daemon=True).start()
    return LINK_CACHE["text"]


def battery_charging(battery):
    try:
        for path in sorted(Path("/sys/class/power_supply").glob("BAT*")):
            status = (path / "status").read_text().strip().lower()
            if status: return status == "charging"
    except Exception:
        pass
    return bool(battery.power_plugged) and float(battery.percent) < 100


def battery_state():
    # (percent, plugged in, charging, color) or None without a battery / statistics. The color is the one of the main menu:
    # green above 50 %, yellow from 20 %, red below; blue while charging.
    if not psutil: return None
    try: battery = psutil.sensors_battery()
    except Exception: return None
    if not battery: return None
    percent = max(0.0, min(100.0, float(battery.percent)))
    plugged = bool(battery.power_plugged); charging = battery_charging(battery)
    return percent, plugged, charging, (8 if charging else 4 if percent > 50 else 5 if percent >= 20 else 6)


# Big digital clock: every glyph is 5 rows high; digits are 5 columns wide, the colon is 3.
CLOCK_GLYPHS = {
    "blocks": {
        "0": ["█████", "█   █", "█   █", "█   █", "█████"],
        "1": ["  █  ", " ██  ", "  █  ", "  █  ", " ███ "],
        "2": ["█████", "    █", "█████", "█    ", "█████"],
        "3": ["█████", "    █", "█████", "    █", "█████"],
        "4": ["█   █", "█   █", "█████", "    █", "    █"],
        "5": ["█████", "█    ", "█████", "    █", "█████"],
        "6": ["█████", "█    ", "█████", "█   █", "█████"],
        "7": ["█████", "    █", "    █", "    █", "    █"],
        "8": ["█████", "█   █", "█████", "█   █", "█████"],
        "9": ["█████", "█   █", "█████", "    █", "█████"],
        ":": ["   ", " █ ", "   ", " █ ", "   "],
    },
    "slashes": {
        "0": [" ___ ", "/   \\", "|   |", "|   |", "\\___/"],
        "1": ["  _  ", " /|  ", "  |  ", "  |  ", " _|_ "],
        "2": [" ___ ", "/   \\", "  __/", " /   ", "/____"],
        "3": [" ___ ", "/   \\", "  __/", "    \\", "\\___/"],
        "4": ["  /| ", " / | ", "/__|_", "   | ", "   | "],
        "5": [" ____", "|    ", "|___ ", "    \\", "\\___/"],
        "6": [" ___ ", "/    ", "|___ ", "|   \\", "\\___/"],
        "7": ["_____", "    /", "   / ", "  /  ", " /   "],
        "8": [" ___ ", "/   \\", "\\___/", "/   \\", "\\___/"],
        "9": [" ___ ", "/   \\", "\\___|", "    |", "\\___/"],
        ":": ["   ", " . ", "   ", " . ", "   "],
    },
}

# Style "digits": the big number is built from its own digit (a big 7 is made of small 7s).
CLOCK_GLYPHS["digits"] = {ch: [row.replace("█", ch) for row in rows] for ch, rows in CLOCK_GLYPHS["blocks"].items()}

def _braille_clock_glyphs():
    # Style "Dots" (stored as "braille"): digits drawn like a seven-segment display on a 10x20 grid of dots; every Braille character
    # holds 2x4 dots, so a digit is 5 characters wide and 5 rows high (like the other styles).
    segments = {"0": "abcdef", "1": "bc", "2": "abged", "3": "abgcd", "4": "fgbc", "5": "afgcd",
                "6": "afgecd", "7": "abc", "8": "abcdefg", "9": "abcdfg"}
    areas = {"a": (0, 1, 1, 8), "g": (9, 10, 1, 8), "d": (18, 19, 1, 8),      # rows from-to, columns from-to
             "f": (1, 8, 0, 1), "b": (1, 8, 8, 9), "e": (11, 18, 0, 1), "c": (11, 18, 8, 9)}
    dot_bits = ((0, 0, 0x01), (1, 0, 0x02), (2, 0, 0x04), (3, 0, 0x40), (0, 1, 0x08), (1, 1, 0x10), (2, 1, 0x20), (3, 1, 0x80))

    def to_rows(grid, columns):
        rows = []
        for cell_row in range(5):
            line = ""
            for cell_col in range(columns):
                bits = 0
                for dy, dx, bit in dot_bits:
                    if grid[cell_row * 4 + dy][cell_col * 2 + dx]: bits |= bit
                line += chr(0x2800 + bits) if bits else " "
            rows.append(line)
        return rows

    glyphs = {}
    for digit, names in segments.items():
        grid = [[False] * 10 for _ in range(20)]
        if digit == "1": parts = [(0, 19, 4, 5)]                       # one bar in the middle: the clock stays centered
        else: parts = [areas[name] for name in names]
        for r0, r1, c0, c1 in parts:
            for r in range(r0, r1 + 1):
                for c in range(c0, c1 + 1): grid[r][c] = True
        glyphs[digit] = to_rows(grid, 5)
    colon = [[False] * 6 for _ in range(20)]
    for r0 in (6, 12):
        for r in (r0, r0 + 1):
            for c in (2, 3): colon[r][c] = True
    glyphs[":"] = to_rows(colon, 3)
    return glyphs

CLOCK_GLYPHS["braille"] = _braille_clock_glyphs()
CLOCK_STYLES = ("blocks", "slashes", "digits", "braille")
CLOCK_STYLE_NAMES = {"blocks": "Blocks", "slashes": "Slashes", "digits": "Digits", "braille": "Dots"}      # "braille" is the stored name
CLOCK_WIDTH = 27   # "HH:MM" = 4 digits + colon + 4 gaps
CLOCK_HEIGHT = 5

def big_clock_time():
    # Returns ("HH:MM", "AM"/"PM"/"") following the clock format chosen in Settings.
    if SETTINGS.get("time_format") == "12h":
        return time.strftime("%I:%M"), time.strftime("%p")
    return time.strftime("%H:%M"), ""

def big_clock_lines(text, style=None):
    glyphs = CLOCK_GLYPHS.get(style or SETTINGS.get("clock_style", "blocks"), CLOCK_GLYPHS["blocks"])
    return [" ".join(glyphs[ch][row] for ch in text if ch in glyphs) for row in range(CLOCK_HEIGHT)]

def draw_big_clock(win, y, x, color=None, center_ink=False):
    # Big HH:MM clock in the theme color (also used on the lock screen).
    # center_ink: the Braille clock is moved so that the visible dots (not the empty cells around them) are centered.
    text, suffix = big_clock_time()
    lines = big_clock_lines(text)
    if center_ink and SETTINGS.get("clock_style") == "braille":
        lead = min(len(l) - len(l.lstrip(" ")) for l in lines); trail = min(len(l) - len(l.rstrip(" ")) for l in lines)
        x = max(0, x + int((trail - lead) / 2))
    for row, line in enumerate(lines):
        safe_add(win, y + row, x, line, accent() if color is None else color)
    if suffix:
        safe_add(win, y + CLOCK_HEIGHT, x + CLOCK_WIDTH - len(suffix), suffix, accent() if color is None else color)


def top_bar_options(speed_text="", wifi="", extra=""):
    # The right part of the top bar from the richest to the shortest version; the time is always there.
    clock = clock_text()
    full, compact = date_text(), compact_date_text()
    if extra and speed_text:             # the speed is padded to a fixed width: the padding goes before the extra, so "♪ paused │ 0 B/s" sits tight
        first = (extra + " │ " + speed_text.strip()).rjust(len(extra) + 3 + len(speed_text))
        with_speed = [p for p in (first, wifi) if p]
    else:
        with_speed = [p for p in (extra, speed_text, wifi) if p]
    without_speed = [p for p in (extra, wifi) if p]
    options = []
    for group in (with_speed, without_speed):
        for date in (full, compact):
            options.append(" │ ".join(group + [date, clock]))
    options.append(" │ ".join(without_speed + [clock]))
    options.append(" │ ".join([p for p in (extra, clock) if p]))
    options.append(clock)
    return options


def top_bar_text(width, left_end, speed_text="", wifi="", extra=""):
    # Right-aligned "timer | speed | link | date | time" for the top bar. The time is always there;
    # when space is short, the speed, then the date, are shortened or dropped.
    free = width - 2 - left_end
    options = top_bar_options(speed_text, wifi, extra)
    return next((t for t in options if len(t) <= free), options[-1])


def top_bar_layout(width, titles, options, note_len):
    # With a note on the bar: the note gets the middle. The bar gives up as little as possible: first the long title,
    # then the speed / date, never the time. Returns (title, right text, first free column, end of the free columns).
    for need in (min(note_len, 34), 18):
        for right in options:
            for title in titles:
                a = 2 + len(title) + 1; b = width - 2 - len(right) - 1
                if b - a >= need: return title, right, a, b
    title, right = titles[-1], options[-1]
    return title, right, 2 + len(title) + 1, max(2 + len(title) + 1, width - 2 - len(right) - 1)


def draw_top_right(win, width, text, speed_text=""):
    x = max(0, width - len(text) - 2)
    safe_add(win, 0, x, text, accent())
    core = speed_text.strip()
    if core == "NO DATA" and core in text:      # no network statistics: the words are red
        safe_add(win, 0, x + text.index(core), core, 6)


def draw_top_datetime(win, width, left_end=54, speed_text="", wifi="", extra=""):   # wifi = link text: ETHERNET or the Wi-Fi circles
    draw_top_right(win, width, top_bar_text(width, left_end, speed_text, wifi, extra), speed_text)



# ─────────────────────────────────────────────
# Notifications in the top bar (2.2): low battery, timer finished, drives, finished file jobs, downloads
# ─────────────────────────────────────────────
# notify("text", kind) shows a colored note in the middle of the top bar (home screen) and at the top center of every app.
# kind: "info" (theme color), "ok" (green), "warning" (yellow), "alert" (red). urgent=True also wakes a sleeping screen.

NOTIFY_TIME_CHOICES = (3, 5, 8, 12, 20, 30)                   # seconds a note stays in the top bar (Settings → Notifications)
NOTIFY = {"items": [], "urgent": False, "skip_overlay": False, "last_poll": 0.0, "sig": None, "bat_next": 0.0, "bat_level": None}
NOTIFY_COLORS = {"info": 2, "ok": 16, "warning": 14, "alert": 15}
TIMER = {"state": "idle", "total": 0, "left": 0.0, "end_at": 0.0}      # the timer keeps running when the Timer app is closed


def notify(text, kind="info", urgent=False, live=None):
    seconds = SETTINGS.get("notify_time", 8)                 # Settings → Notification time; alerts (timer, critical battery) stay at least 15 s
    if kind == "alert": seconds = max(seconds, 15)
    NOTIFY["items"].append({"text": str(text), "kind": kind, "until": time.monotonic() + seconds, "live": live})
    del NOTIFY["items"][:-20]
    if urgent: NOTIFY["urgent"] = True


def notify_current():
    now = time.monotonic()
    NOTIFY["items"] = [n for n in NOTIFY["items"] if n["until"] > now]
    return (NOTIFY["items"][-1], len(NOTIFY["items"])) if NOTIFY["items"] else (None, 0)


def notification_text(note, count):
    mark = "!" if note["kind"] in ("warning", "alert") else "i"
    text = note["text"]
    if note.get("live"):                                    # a note whose text changes while it is shown (the music time)
        try: text = str(note["live"]())
        except Exception: pass
    return gfx(f" {mark} {clean_text(text)}" + (f" (+{count - 1})" if count > 1 else "") + " ")


def draw_notification(win, left, right):
    # Draws into the window itself (home screen top bar), in the middle of the free columns left..right.
    note, count = notify_current()
    if not note: return 0
    h, w = win.getmaxyx()
    room = right - left
    if room < 8: return 0
    text = notification_text(note, count)[:room]
    x = max(left, min((w - len(text)) // 2, right - len(text)))          # the middle of the screen when it fits, else the middle of the free part
    safe_add(win, 0, x, text, NOTIFY_COLORS.get(note["kind"], 2))
    return len(text)


def overlay_notification(real):
    # Inside apps: a small separate window above the screen, so the app underneath is never damaged.
    note, count = notify_current()
    text = notification_text(note, count)[:max(1, real.getmaxyx()[1] - 4)] if note else ""
    NOTIFY["sig"] = (id(note), count, text) if note else None
    if not note: return
    h, w = real.getmaxyx()
    try:
        overlay = curses.newwin(1, len(text), 0, max(0, (w - len(text)) // 2))
        try: overlay.addstr(0, 0, text, curses.color_pair(NOTIFY_COLORS.get(note["kind"], 2)))
        except curses.error: pass                       # the last cell of a window always reports an error
        overlay.refresh()
    except curses.error:
        pass


def overlay_sync(real):
    # Called while an app waits for a key: shows a new note, or removes an expired one, without waiting for the app to redraw.
    note, count = notify_current()
    sig = (id(note), count, notification_text(note, count)[:max(1, real.getmaxyx()[1] - 4)]) if note else None
    if sig == NOTIFY["sig"]: return
    if note:
        if NOTIFY["sig"] is not None:                       # the text changed (the time runs): the old one is wiped first
            try: real.touchwin(); real.refresh()
            except curses.error: pass
        overlay_notification(real)
    else:
        NOTIFY["sig"] = None
        try: real.touchwin(); real.refresh()
        except curses.error: pass


def timer_poll():
    if TIMER["state"] == "running":
        if time.monotonic() >= TIMER["end_at"]:
            TIMER.update(state="finished", left=0.0)
            try: curses.beep()
            except curses.error: pass
            notify("Timer finished", "alert", urgent=True)


def timer_top_text():
    if TIMER["state"] not in ("running", "paused"): return ""
    left = max(0.0, TIMER["end_at"] - time.monotonic()) if TIMER["state"] == "running" else TIMER["left"]
    seconds = int(left) + (1 if left > int(left) else 0)
    return f"TIMER {seconds // 3600:02d}:{seconds // 60 % 60:02d}:{seconds % 60:02d}" if seconds >= 3600 else f"TIMER {seconds // 60:02d}:{seconds % 60:02d}"


def battery_poll(now):
    if now < NOTIFY["bat_next"] or not psutil: return
    NOTIFY["bat_next"] = now + 30
    try: battery = psutil.sensors_battery()
    except Exception: return
    if not battery: return
    percent = int(round(float(battery.percent))); level = NOTIFY["bat_level"]
    if battery.power_plugged or percent > 25 or battery_charging(battery): NOTIFY["bat_level"] = None; return
    if percent <= 10 and level != "critical":
        NOTIFY["bat_level"] = "critical"; notify(f"Battery critical: {percent}% - plug in the charger", "alert", urgent=True)
    elif percent <= 20 and level is None:
        NOTIFY["bat_level"] = "low"; notify(f"Battery low: {percent}%", "warning")


def notifications_poll():
    try: music_background_poll()                      # 2.3: the music that plays in the background (next track, end)
    except Exception: pass
    now = time.monotonic()
    if now - NOTIFY["last_poll"] < 1.0: return
    NOTIFY["last_poll"] = now
    timer_poll(); battery_poll(now)


def process_sort_key(info):
    mode = SETTINGS.get("process_sort", "memory")
    if mode == "cpu": return -(info.get("cpu_percent") or 0)
    if mode == "pid": return info.get("pid") or 0
    return -(info.get("memory_percent") or 0)

def timed_key(win):
    win.timeout(max(250, int(1000 * SETTINGS.get("refresh_rate", 1))))
    try: key = win.getch()
    finally: win.timeout(-1)
    return normalize_key(win, key)

def status_bar(win):
    # No persistent bottom bar in VTOS 2.2; app-local hints are drawn by each app.
    return

def calendar_app(win):
    today=datetime_module.date.today(); shown=today.replace(day=1); selected_day=today.day
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," CALENDAR ",accent())
        sunday_first=SETTINGS.get("week_start","monday")=="sunday"
        calendar_module.setfirstweekday(6 if sunday_first else 0)
        center(win,2,shown.strftime("%B %Y"),accent()); center(win,4,"Su Mo Tu We Th Fr Sa" if sunday_first else "Mo Tu We Th Fr Sa Su",5)
        weeks=calendar_module.monthcalendar(shown.year,shown.month)
        for r,week in enumerate(weeks):
            y=6+r
            if y>=h-5: break
            x=max(2,(w-20)//2)
            for c,d in enumerate(week):
                if d:
                    col=2 if (shown.year==today.year and shown.month==today.month and d==today.day) else (accent() if d==selected_day else 1)
                    safe_add(win,y,x+c*3,f"{d:2}",col)
        center(win,h-5,f"Selected: {shown.replace(day=selected_day).strftime('%d.%m.%Y')} │ Today: {today.strftime('%d.%m.%Y')}",4)
        hint_center(win,h-3,"←/→ day  ↑/↓ week  PgUp/PgDn month  t today  q exit",5)
        status_bar(win); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        delta=0
        if key in (curses.KEY_LEFT,ord('h')): delta=-1
        elif key in (curses.KEY_RIGHT,ord('l')): delta=1
        elif key==curses.KEY_UP: delta=-7
        elif key==curses.KEY_DOWN: delta=7
        elif key in (curses.KEY_PPAGE,curses.KEY_NPAGE):
            shown=(shown-datetime_module.timedelta(days=1)).replace(day=1) if key==curses.KEY_PPAGE else (shown+datetime_module.timedelta(days=32)).replace(day=1)
            selected_day=min(selected_day,calendar_module.monthrange(shown.year,shown.month)[1])
        elif key==ord('t'): shown=today.replace(day=1); selected_day=today.day
        if delta:   # moving past the first / last day of a month goes on into the neighbouring month
            moved_to=shown.replace(day=selected_day)+datetime_module.timedelta(days=delta)
            shown=moved_to.replace(day=1); selected_day=moved_to.day

def process_manager(win):
    if not psutil:
        win.erase(); center(win,4,"Install python3-psutil",5); wait_key(win); return
    selected=0; offset=0
    while True:
        win.erase(); h,w=win.getmaxyx()
        safe_add(win,0,2," PROCESS MANAGER ",accent()); hint_add(win,1,2,"↑↓ select │ k terminate │ PgUp/PgDn scroll │ q exit",5)
        procs=[]
        for proc in psutil.process_iter(["pid","name","memory_percent","cpu_percent"]):
            try: procs.append(proc.info)
            except (psutil.NoSuchProcess,psutil.AccessDenied): pass
        procs.sort(key=process_sort_key)
        selected=min(selected,max(0,len(procs)-1)); visible=max(1,h-5)
        offset=max(0,min(offset,max(0,len(procs)-visible)))
        if selected<offset: offset=selected
        if selected>=offset+visible: offset=selected-visible+1
        safe_add(win,2,2,f"{'PID':>7} {'PROCESS':<27} {'CPU':>7} {'RAM':>7}",accent())
        for i,p in enumerate(procs[offset:offset+visible]):
            idx=i+offset
            line=f"{p.get('pid',0):>7} {str(p.get('name') or '?')[:27]:<27} {p.get('cpu_percent') or 0:6.1f}% {p.get('memory_percent') or 0:6.1f}%"
            safe_add(win,3+i,2,line,2 if idx==selected else 1)
        draw_scrollbar(win,3,visible,offset,visible,len(procs))
        status_bar(win); win.refresh(); key=timed_key(win)
        if key in (ord("q"),27): return
        elif key==curses.KEY_UP: selected=max(0,selected-1)
        elif key==curses.KEY_DOWN: selected=min(max(0,len(procs)-1),selected+1)
        elif key==curses.KEY_NPAGE: selected=min(max(0,len(procs)-1),selected+visible)
        elif key==curses.KEY_PPAGE: selected=max(0,selected-visible)
        elif key==ord("k") and procs:
            p=procs[selected]
            if SETTINGS.get("confirm_kill",True):
                safe_add(win,h-2,2,f"Terminate {p['name']} PID {p['pid']}? y/N",6); win.refresh()
                confirmed=win.getch() in (ord("y"),ord("Y"))
            else: confirmed=True
            if confirmed:
                try: psutil.Process(p["pid"]).terminate()
                except Exception as e: safe_add(win,h-2,2,str(e)[:w-4],6); win.refresh(); time.sleep(1)

def dpkg_package_rows():
    # Largest installed packages. Read once when Disk opens (r refreshes): dpkg-query is slow.
    rows=[("INSTALLED PACKAGE SIZE (apt/dpkg)", "", 1)]
    if shutil.which("dpkg-query"):
        try:
            output=subprocess.check_output(["dpkg-query","-W","-f=${Installed-Size}\t${binary:Package}\n"],text=True,stderr=subprocess.DEVNULL)
            packages=[]
            for line in output.splitlines():
                bits=line.split("\t",1)
                if len(bits)==2:
                    try: packages.append((int(bits[0]),bits[1]))
                    except ValueError: pass
            packages.sort(reverse=True)
            rows += [(f"{size/1024:7.1f} MiB  {name}", "", 1) for size,name in packages[:int(SETTINGS.get("package_list",100))]]
        except Exception: rows.append(("Unable to read dpkg package sizes", "", 1))
    else: rows.append(("dpkg-query not found", "", 1))
    return rows


def disk_usage_view(win):
    offset=0
    package_rows=dpkg_package_rows()
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," DISK & APPLICATION STORAGE ",accent())
        rows=[]; seen=set()
        try:
            for part in (psutil.disk_partitions(all=False) if psutil else []):
                # Skip snap/loop images and repeated mounts of the same device.
                if part.device in seen or part.device.startswith("/dev/loop") or part.fstype=="squashfs" or part.mountpoint.startswith("/snap"): continue
                try:
                    d=psutil.disk_usage(part.mountpoint)
                    # Same layout, bar length and colors as DISK in SYSTEM MONITOR.
                    rows.append((f"DISK     {d.percent:5.1f}%  {bar(d.percent, 100)}", "", 5))
                    rows.append((f"         {d.used / 1024**3:.1f} / {d.total / 1024**3:.1f} GB", "", 1))
                    rows.append(("", "", 1))
                    seen.add(part.device)
                except (PermissionError,OSError): continue
        except Exception: pass
        rows += package_rows
        visible=max(1,h-4+hg(1)); offset=max(0,min(offset,max(0,len(rows)-visible)))
        for i,row in enumerate(rows[offset:offset+visible]):
            line,_,row_color=row
            safe_add(win,2+i,2,line[:w-4],row_color)
        draw_scrollbar(win,2,visible,offset,visible,len(rows))
        hint_add(win,h-1,2,"↑↓ scroll │ PgUp/PgDn │ r reload packages │ Tab drives │ q return",5); win.refresh(); key=timed_key(win)
        if key==9: return "switch"
        if key in (ord("q"),27): return
        elif key==ord("r"): package_rows=dpkg_package_rows()
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max(0,len(rows)-visible),offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max(0,len(rows)-visible),offset+visible)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-visible)


# ─────────────────────────────────────────────
# Drives (2.2): list of disks, mount, unmount, safe removal
# ─────────────────────────────────────────────
# The Disk app opens on the list of drives (lsblk). ENTER mounts a partition (or opens it when it is mounted), u unmounts,
# e prepares a drive for removal (unmounts everything, syncs, powers it off), o opens the mount point in the File Manager.
# udisksctl is used (no root needed); without it, sudo mount / umount / eject run in the real terminal.

DRIVES_CRITICAL = ("/", "/boot", "/boot/efi", "/home", "/usr", "/var", "/etc", "/opt", "[SWAP]")
DRIVES_NO_MOUNT = {"swap", "LVM2_member", "crypto_LUKS", "linux_raid_member", "ceph_bluestore", "zfs_member"}
DRIVES_AUTH = re.compile(r"authori[sz]|polkit|permission|not permitted|interactive authentication", re.I)


def drives_truthy(value):
    return value in (True, 1, "1", "true")


def drives_flatten(nodes):
    rows = []

    def walk(node, depth, disk_row):
        kind = node.get("type") or ""
        name = str(node.get("name") or "")
        if kind == "loop" or name.startswith(("ram", "zram")): return
        mounts = node.get("mountpoints") if "mountpoints" in node else [node.get("mountpoint")]
        mounts = [m for m in (mounts or []) if m]
        path = node.get("path") or "/dev/" + name
        row = {"name": name, "path": path, "type": kind, "size": int(node.get("size") or 0), "fstype": node.get("fstype") or "",
               "label": node.get("label") or "", "mounts": mounts, "model": (node.get("model") or "").strip(), "tran": node.get("tran") or "",
               "removable": drives_truthy(node.get("rm")) or drives_truthy(node.get("hotplug")) or node.get("tran") == "usb",
               "ro": drives_truthy(node.get("ro")), "depth": depth, "disk": path if disk_row is None else disk_row["path"]}
        if disk_row is not None: row["removable"] = row["removable"] or disk_row["removable"]; row["model"] = row["model"] or disk_row["model"]
        rows.append(row)
        for child in node.get("children") or []: walk(child, depth + 1, row if disk_row is None else disk_row)

    for node in nodes: walk(node, 0, None)
    return rows


def drives_from_psutil():
    rows = []
    try:
        for part in (psutil.disk_partitions(all=False) if psutil else []):
            if part.device.startswith("/dev/loop") or part.fstype == "squashfs": continue
            try: size = psutil.disk_usage(part.mountpoint).total
            except OSError: size = 0
            rows.append({"name": Path(part.device).name, "path": part.device, "type": "part", "size": size, "fstype": part.fstype, "label": "",
                         "mounts": [part.mountpoint], "model": "", "tran": "", "removable": False, "ro": False, "depth": 0, "disk": part.device})
    except Exception:
        pass
    return rows


def drives_collect():
    if shutil.which("lsblk"):
        for columns in ("NAME,PATH,TYPE,SIZE,FSTYPE,LABEL,MOUNTPOINTS,RM,HOTPLUG,MODEL,TRAN,RO",
                        "NAME,PATH,TYPE,SIZE,FSTYPE,LABEL,MOUNTPOINT,RM,HOTPLUG,MODEL,TRAN,RO",
                        "NAME,TYPE,SIZE,FSTYPE,LABEL,MOUNTPOINT,RM,MODEL,TRAN,RO"):
            try: result = subprocess.run(["lsblk", "-J", "-b", "-o", columns], capture_output=True, text=True, timeout=10)
            except Exception: continue
            if result.returncode == 0 and result.stdout.strip():
                try: return drives_flatten(json.loads(result.stdout).get("blockdevices", []))
                except ValueError: continue
    return drives_from_psutil()


def drives_try(argv):
    try:
        result = subprocess.run(argv, capture_output=True, text=True, timeout=40)
        return result.returncode, (result.stdout + result.stderr).strip()
    except FileNotFoundError: return 127, "command not found"
    except subprocess.TimeoutExpired: return 124, "the command timed out"


def drives_mountable(row):
    return bool(row["fstype"]) and row["fstype"] not in DRIVES_NO_MOUNT


def drives_is_system(row):
    return any(m in DRIVES_CRITICAL or m.startswith("/boot") for m in row["mounts"])


def drives_do_mount(win, row):
    if not drives_mountable(row): return ("This cannot be mounted (no file system, or it is swap / RAID / encrypted)", 5)
    if row["mounts"]: return (f"Already mounted at {row['mounts'][0]}", 5)
    if shutil.which("udisksctl"):
        status, value = run_task(win, f"Mounting {row['name']}...", lambda: drives_try(["udisksctl", "mount", "-b", row["path"], "--no-user-interaction"]))
        if status != "ok": return ("Cancelled", 5)
        code, text = value
        if code == 0:
            match = re.search(r" at (.+?)\.?$", text); where = match.group(1) if match else "?"
            notify(f"Mounted {row['name']} at {where}", "ok"); return (f"Mounted at {where}", 4)
        if not DRIVES_AUTH.search(text): return (f"Cannot mount: {text[-110:]}", 6)
    mount_dir = f"/mnt/{row['name']}"
    run_external(win, f"sudo mkdir -p {shlex_quote(mount_dir)} && sudo mount {shlex_quote(row['path'])} {shlex_quote(mount_dir)} && echo Mounted at {shlex_quote(mount_dir)}")
    return (f"The mount command ran (mount point: {mount_dir})", 5)


def drives_unmount_one(win, row):
    # Returns (ok, text)
    if shutil.which("udisksctl"):
        status, value = run_task(win, f"Unmounting {row['name']}...", lambda: drives_try(["udisksctl", "unmount", "-b", row["path"], "--no-user-interaction"]))
        if status != "ok": return False, "Cancelled"
        code, text = value
        if code == 0: return True, ""
        if not DRIVES_AUTH.search(text): return False, text[-110:]
    run_external(win, f"sudo umount {shlex_quote(row['path'])}")
    return None, ""                                          # done in the real terminal: the caller reloads and looks


def drives_do_unmount(win, rows, row):
    targets = [r for r in rows if r["disk"] == row["path"] and r["mounts"]] if row["type"] == "disk" else ([row] if row["mounts"] else [])
    if not targets: return ("Nothing is mounted here", 5)
    for item in targets:
        if drives_is_system(item): return (f"{item['name']} is part of the running system ({', '.join(item['mounts'])}): it is not unmounted", 6)
    for item in targets:
        ok, text = drives_unmount_one(win, item)
        if ok is False: return (f"Cannot unmount {item['name']}: {text}", 6)
    notify(f"Unmounted {row['name']}", "info")
    return (f"Unmounted {row['name']}", 4)


def drives_do_eject(win, rows, row):
    disk = next((r for r in rows if r["path"] == row["disk"]), row)
    family = [r for r in rows if r["disk"] == disk["path"]]
    if any(drives_is_system(r) for r in family): return (f"{disk['name']} holds the running system: it cannot be removed", 6)
    if not disk["removable"] and disk["type"] != "rom": return (f"{disk['name']} is an internal disk: it cannot be ejected (use u to unmount a partition)", 5)
    mounted = [r for r in family if r["mounts"]]
    for item in mounted:
        ok, text = drives_unmount_one(win, item)
        if ok is False: return (f"Cannot unmount {item['name']}: {text}", 6)
    try: os.sync()
    except (AttributeError, OSError): pass
    title = disk["model"] or disk["name"]
    if disk["type"] == "rom":
        code, text = drives_try(["eject", disk["path"]]) if shutil.which("eject") else (127, "eject is not installed")
        if code == 0: notify(f"Disc ejected: {title}", "ok"); return ("Disc ejected", 4)
        return (f"Cannot eject: {text[-100:]}", 6)
    if shutil.which("udisksctl"):
        status, value = run_task(win, f"Powering off {disk['name']}...", lambda: drives_try(["udisksctl", "power-off", "-b", disk["path"], "--no-user-interaction"]))
        if status != "ok": return ("Cancelled", 5)
        code, text = value
        if code == 0: notify(f"Safe to remove: {title}", "ok"); return (f"{title}: it is safe to remove it now", 4)
        if not DRIVES_AUTH.search(text): return (f"Cannot power off: {text[-100:]}", 6)
    run_external(win, f"sudo sync; sudo udisksctl power-off -b {shlex_quote(disk['path'])} || sudo eject {shlex_quote(disk['path'])} || echo 1 | sudo tee /sys/block/{shlex_quote(disk['name'])}/device/delete")
    return (f"The removal command ran: check the messages, then unplug {title}", 5)


def drives_line(row, width):
    size = fm_size_text(row["size"]) if row["size"] else ""
    if row["depth"] == 0:
        kind = {"rom": "disc drive", "disk": "disk"}.get(row["type"], row["type"] or "disk")
        extra = " ".join(x for x in (row["tran"], "removable" if row["removable"] else "") if x)
        text = f"{row['name']:<9} {size:>9}  {row['model'][:24]:<24} {kind}{'  ' + extra if extra else ''}"
        if row["fstype"] and not row["mounts"]: text += f"  {row['fstype']} not mounted"
        elif row["mounts"]: text += "  ▸ " + ", ".join(row["mounts"])
    else:
        pad = "  " * row["depth"]
        where = ("▸ " + ", ".join(row["mounts"])) if row["mounts"] else ("not mounted" if drives_mountable(row) else "")
        text = f"{pad}{row['name']:<{max(4, 10 - len(pad))}} {size:>9}  {row['fstype'][:9]:<9} {row['label'][:16]:<16} {where}"
    return text[:max(10, width)]


def disk_drives_view(win):
    # Returns "switch" (Tab: go to the storage page) or None.
    try: win.keypad(True)
    except Exception: pass
    rows = drives_collect(); selected = 0; offset = 0; notice = None; scanned = time.monotonic()
    known = {r["path"] for r in rows if r["depth"] == 0}
    while True:
        if time.monotonic() - scanned > 3:                       # a plugged-in drive appears by itself
            fresh = drives_collect(); scanned = time.monotonic()
            for r in fresh:
                if r["depth"] == 0 and r["path"] not in known and (r["removable"] or r["type"] == "rom"):
                    notify(f"Drive connected: {r['model'] or r['name']} ({fm_size_text(r['size'])})", "info")
            known = {r["path"] for r in fresh if r["depth"] == 0}; rows = fresh
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, " DISKS & DRIVES ", accent())
        hint_add(win, 1, 2, "Tab: storage and packages", 5)
        visible = max(1, h - 8 + hg(2))
        selected = max(0, min(selected, max(0, len(rows) - 1)))
        if selected < offset: offset = selected
        if selected >= offset + visible: offset = selected - visible + 1
        if not rows: safe_add(win, 3, 2, "No drives found (lsblk is not available)", 6)
        for i, row in enumerate(rows[offset:offset + visible]):
            index = i + offset
            color = 2 if index == selected else (accent() if row["depth"] == 0 else 4 if row["mounts"] else 1)
            safe_add(win, 3 + i, 2, drives_line(row, w - 8), color)
        draw_scrollbar(win, 3, visible, offset, visible, len(rows))
        if notice: safe_add(win, h - 5 + hg(2), 2, notice[0][:max(10, w - 4)], notice[1])
        hint_add(win, h - 4, 2, "↑↓ move │ ENTER open / mount │ m mount │ u unmount │ e eject safely"[:max(10, w - 4)], 5)
        hint_add(win, h - 3, 2, "o open in File Manager │ r reload │ Tab storage │ q return"[:max(10, w - 4)], 5)
        safe_add(win, h - 2, 2, "▸ = mounted. Eject unmounts everything on the drive and powers it off."[:max(10, w - 4)], 1)
        win.refresh(); key = timed_key(win)
        if key != -1: notice = None
        if key in (ord("q"), 27): return None
        elif key == 9: return "switch"
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(max(0, len(rows) - 1), selected + 1)
        elif key == curses.KEY_PPAGE: selected = max(0, selected - visible)
        elif key == curses.KEY_NPAGE: selected = min(max(0, len(rows) - 1), selected + visible)
        elif key == ord("r"): rows = drives_collect(); scanned = time.monotonic(); notice = ("Reloaded", 4)
        elif rows and key in (10, 13, curses.KEY_ENTER, ord("m"), ord("u"), ord("e"), ord("o")):
            row = rows[selected]; path_before = row["path"]
            if key in (10, 13, curses.KEY_ENTER) and row["mounts"] or key == ord("o"):
                if row["mounts"]: file_manager(win, row["mounts"][0])
                else: notice = ("Not mounted: press m to mount it", 5)
                continue
            if key in (10, 13, curses.KEY_ENTER, ord("m")): notice = drives_do_mount(win, row)
            elif key == ord("u"): notice = drives_do_unmount(win, rows, row)
            elif key == ord("e"): notice = drives_do_eject(win, rows, row)
            rows = drives_collect(); scanned = time.monotonic(); known = {r["path"] for r in rows if r["depth"] == 0}
            selected = next((i for i, r in enumerate(rows) if r["path"] == path_before), min(selected, max(0, len(rows) - 1)))


def disk_usage_app(win):
    page = "drives"
    while True:
        result = disk_drives_view(win) if page == "drives" else disk_usage_view(win)
        if result == "switch": page = "usage" if page == "drives" else "drives"
        else: return


# ─────────────────────────────────────────────
# Dashboard
# ─────────────────────────────────────────────

def dashboard(win):
    logo_art = [
        '                           █████          █████          ',
        '                                                         ',
        '                           █████             █████       ',
        '                                                         ',
        '█████        █████  ██████████████████          █████    ',
        '                                                         ',
        '  █████     █████          █████                    █████',
        '                                                         ',
        '   █████  █████            █████                █████    ',
        '                                                         ',
        '     ████████              █████             █████       ',
        '                                                         ',
        '       █████                ██████████    █████          ',
    ]
    base=1+len(logo_art)
    try:
        win.keypad(True)
    except Exception:
        pass
    offset=0
    while True:
        win.erase(); h,w=win.getmaxyx()
        for row, art_line in enumerate(logo_art): center(win,1+row,art_line,accent())
        center(win,base+2,f"Vibecoded Terminal Operating System │ Version {VERSION}",accent())
        draw_hline(win,base+4,2,w-4)
        full_details=SETTINGS.get("dashboard_extra",True)
        content=["", "— ABOUT SYSTEM —",
            f"User: {os.getenv('USER','user')}",
            f"Host: {platform.node()}"]
        if full_details:
            content += [f"OS / Distribution: {platform.platform()}",
                f"Architecture: {platform.machine()}"]
        content += [f"Python: {platform.python_version()}"]
        if full_details:
            content += [f"Shell: {os.getenv('SHELL','unknown')}",
                f"Terminal: {os.getenv('TERM','unknown')}",
                f"Current directory: {Path.cwd()}"]
        if psutil:
            content += [f"CPU: {platform.processor() or 'Unknown'} │ {psutil.cpu_count(logical=False) or '?'} physical / {psutil.cpu_count() or '?'} logical",
                f"RAM installed: {psutil.virtual_memory().total/1024**3:.2f} GB"]
        try:
            du=shutil.disk_usage('/')
            content += [f"Root disk: {du.used/1024**3:.1f} GB used / {du.total/1024**3:.1f} GB total"]
        except Exception: pass
        content += ["", "GitHub: https://github.com/andischeee/vt-OS.py"]
        top=base+6
        available=max(1,h-top-2)
        max_offset=max(0,len(content)-available)
        offset=max(0,min(offset,max_offset))
        for i,line in enumerate(content[offset:offset+available]):
            safe_add(win,top+i,3,line,accent() if line.startswith("—") or line.startswith("GitHub:") else 1)
        draw_scrollbar(win,top,available,offset,available,len(content))
        hint_add(win,h-2,2,"↑↓ scroll │ PgUp/PgDn │ q / ESC return",5)
        win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max_offset,offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max_offset,offset+available)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-available)


# ─────────────────────────────────────────────
# File manager
# ─────────────────────────────────────────────

def fm_collect(root, query):
    # Names under `root` that contain `query` (up to 500 results, up to 20 seconds).
    found = []; started = time.monotonic(); needle = query.casefold()
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in {".git", "__pycache__", ".cache", "node_modules"}]
        for name in dirs + files:
            if needle in name.casefold():
                found.append(Path(base) / name)
                if len(found) >= 500: return found
        if time.monotonic() - started > 20: break
    return found


def fm_search(win, root):
    # Search inside the file manager. Returns the chosen Path or None.
    query = prompt(win, f"Search in {root}: name contains ").strip()
    if PROMPT_CANCELLED or not query: return None
    status, value = run_task(win, f"Searching for {query}"[:70], lambda: fm_collect(root, query))
    if status == "cancel": return None
    if status == "error":
        message_screen(win, [f"Search failed: {value}"], 6, "FILE SEARCH"); return None
    if not value:
        message_screen(win, ["No matches found"], 5, "FILE SEARCH"); return None
    labels = []
    for path in value:
        try: shown = str(path.relative_to(root))
        except ValueError: shown = str(path)
        labels.append(("📁 " if path.is_dir() else "📄 ") + shown if SETTINGS.get("file_icons", True) else shown + ("/" if path.is_dir() else ""))
    chosen = pick_from_list(win, f"SEARCH: {query}", labels, hint="↑↓ select │ ENTER show in the file manager │ q cancel",
                            subtitle=f"{len(value)} match{'es' if len(value) != 1 else ''} in {root}")
    return value[chosen[1]] if chosen else None


def fm_run_command(target):
    # The command that runs a file, or None if the file is not a program.
    quoted = shlex_quote(str(target)); suffix = target.suffix.lower()
    if suffix == ".py": return f"python3 {quoted}"
    if suffix == ".sh": return f"bash {quoted}"
    if os.access(str(target), os.X_OK): return quoted
    return None


def fm_open_file(win, target):
    # ENTER on a file: pictures and videos are played, text goes to the viewer, other binary files to the hex viewer.
    try:
        if is_video_path(target):
            fm_open_video(win, target); return
        if is_image_path(target):
            fm_open_image(win, target); return
        if is_audio_path(target):
            fm_open_audio(win, target); return                     # 2.3: the audio player (1)
        size = target.stat().st_size
        with target.open("rb") as handle: sample = handle.read(8192)
        if b"\x00" in sample:
            hex_viewer_app(win, target)
        elif size > 2_000_000:
            run_external(win, f"less {shlex_quote(str(target))}")
        else:
            text_viewer(win, target.name, target.read_text(errors="replace"))
    except Exception as error:
        message_screen(win, [f"Cannot open file: {error}"], 6, "FILE MANAGER")


# ─────────────────────────────────────────────
# File manager (2.2): selection, copy / move, rename, folders, Trash, bookmarks, Terminal here
# ─────────────────────────────────────────────
# Space marks files, c copy, m move, p paste, r rename, N new folder, d moves to the Trash (with the size of what goes),
# D deletes for good, t opens the Trash (restore / delete / empty), b bookmarks, B bookmark this folder, T Terminal here.
# The Trash follows the freedesktop.org layout (~/.local/share/Trash), so other file managers see the same Trash.

TRASH_ROOT = HOME / ".local" / "share" / "Trash"
BOOKMARKS_FILE = CONFIG / "bookmarks.json"


def fm_size_text(size):
    value = float(size)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1024 or unit == "TB": return f"{value:.0f} {unit}" if unit == "B" else f"{value:.1f} {unit}"
        value /= 1024


def fm_scan(paths, cancel=None):
    # (files, folders, bytes) of the given paths; folders are counted inside, symbolic links are not followed.
    files = folders = size = 0; stack = list(paths)
    while stack:
        if cancel is not None and cancel.is_set(): break
        path = stack.pop()
        try:
            if path.is_symlink(): files += 1
            elif path.is_dir():
                folders += 1
                with os.scandir(path) as entries: stack.extend(Path(e.path) for e in entries)
            else:
                files += 1; size += path.stat().st_size
        except OSError:
            continue
    return files, folders, size


def fm_unique(dest, is_dir=False):
    # A free name next to `dest`: "name (1).ext". Nothing is ever overwritten by a paste.
    if not os.path.lexists(dest): return dest
    stem, suffix = (dest.name, "") if is_dir else (dest.stem, dest.suffix)
    number = 1
    while True:
        candidate = dest.with_name(f"{stem} ({number}){suffix}")
        if not os.path.lexists(candidate): return candidate
        number += 1


def fm_confirm(win, title, lines, color=5, yes="y"):
    win.erase(); h, w = win.getmaxyx()
    safe_add(win, 0, 2, f" {title} ", accent())
    shown = []
    for i, line in enumerate(lines):
        for part in (textwrap.wrap(str(line), max(10, w - 8)) or [""]): shown.append((part, color if i == 0 else 1))
    top = max(2, h // 2 - len(shown) // 2 - 1)
    for i, (part, part_color) in enumerate(shown): center(win, top + i, part, part_color)
    center(win, top + len(shown) + 1, f"Press {yes} to confirm, any other key cancels", 5)
    win.refresh(); win.timeout(-1)
    return normalize_key(win, win.getch()) == ord(yes)


def fm_job(win, title, work):
    # Runs work(job) in a thread and shows progress; q / Esc cancels (the job stops between two files).
    # Returns ("ok", value, seconds), ("error", exception, seconds).
    job = {"cancel": threading.Event(), "done": 0, "total": 0, "bytes": 0, "total_bytes": 0, "current": ""}
    result = {}

    def runner():
        try: result["value"] = work(job)
        except BaseException as error: result["error"] = error

    thread = threading.Thread(target=runner, daemon=True); thread.start()
    busy = IdleBusy(); busy.begin(); started = time.monotonic(); step = 0
    frames = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏" if GFX["unicode"] else "|/-\\"
    try:
        try: curses.curs_set(0)
        except curses.error: pass
        while thread.is_alive():
            win.erase(); h, w = win.getmaxyx()
            center(win, h // 2 - 3, f"{frames[step % len(frames)]}  {title}"[:max(10, w - 4)], accent())
            if job["total"]: center(win, h // 2 - 1, f"{job['done']} / {job['total']} items │ {fm_size_text(job['bytes'])} of {fm_size_text(job['total_bytes'])}", 1)
            if job["total_bytes"]: center(win, h // 2, bar(job["bytes"], job["total_bytes"], 30), accent())
            if job["current"]: center(win, h // 2 + 2, job["current"][-max(10, w - 10):], 5)
            hint_center(win, h // 2 + 4, "q / Esc cancel (the files already done stay)", 5)
            win.refresh(); win.timeout(120)
            try: key = win.getch()
            finally: win.timeout(-1)
            if key in (27, ord("q")): job["cancel"].set()
            step += 1
        thread.join()
    finally:
        busy.end()
    elapsed = time.monotonic() - started
    if "error" in result: return ("error", result["error"], elapsed)
    return ("ok", result.get("value"), elapsed)


def fm_copy_tree(src, dst, job):
    # Copies src to dst (dst does not exist yet). Returns False if the job was cancelled.
    if job["cancel"].is_set(): return False
    if src.is_symlink():
        os.symlink(os.readlink(src), dst); job["done"] += 1; return True
    if src.is_dir():
        dst.mkdir()
        for child in sorted(src.iterdir()):
            if not fm_copy_tree(child, dst / child.name, job): return False
        try: shutil.copystat(src, dst)
        except OSError: pass
        job["done"] += 1; return True
    if not stat_is_regular(src):                        # sockets, devices, pipes are skipped
        job["done"] += 1; return True
    job["current"] = src.name; cancelled = False
    with src.open("rb") as source, dst.open("wb") as target:
        while True:
            if job["cancel"].is_set(): cancelled = True; break
            chunk = source.read(1024 * 1024)
            if not chunk: break
            target.write(chunk); job["bytes"] += len(chunk)
    if cancelled:
        try: dst.unlink()
        except OSError: pass
        return False
    try: shutil.copystat(src, dst)
    except OSError: pass
    job["done"] += 1; return True


def stat_is_regular(path):
    import stat as stat_module
    try: return stat_module.S_ISREG(os.stat(path).st_mode)
    except OSError: return False


def fm_remove_tree(path):
    if path.is_dir() and not path.is_symlink(): shutil.rmtree(path)
    else: path.unlink()


def fm_move_tree(src, dst, job):
    # Rename when it is the same disk, otherwise copy and then remove the original.
    try:
        os.rename(src, dst); job["done"] += 1; return True
    except OSError as error:
        if error.errno != errno.EXDEV: raise
    existed = os.path.lexists(dst)
    files, folders, size = fm_scan([src], job["cancel"])       # the item was counted as one: now it is copied file by file
    job["total"] += max(0, files + folders - 1); job["total_bytes"] += size
    try: finished = fm_copy_tree(src, dst, job)
    except BaseException:                                  # a file that cannot be read...: the half-made copy must not stay behind
        if not existed and os.path.lexists(dst):
            try: fm_remove_tree(dst)
            except OSError: pass
        raise
    if not finished:
        try: fm_remove_tree(dst)
        except OSError: pass
        return False
    fm_remove_tree(src)
    return True


def fm_paste_work(items, mode, dest_dir):
    def work(job):
        if mode == "copy":
            files, folders, size = fm_scan(items, job["cancel"]); job["total"] = files + folders; job["total_bytes"] = size
        else: job["total"] = len(items)                          # a move on one disk is a rename: one step per item (a copy across disks adds its files)
        copied = renamed = skipped = 0; errors = []; failed = []
        for src in items:
            if job["cancel"].is_set(): break
            try:
                if not os.path.lexists(src): errors.append(f"{src.name}: it no longer exists"); continue
                if src.is_dir() and not src.is_symlink():          # compared as real paths: a link into the folder is also "inside" it
                    try: real_src = src.resolve(); real_dest = dest_dir.resolve()
                    except (OSError, RuntimeError): errors.append(f"{src.name}: cannot check the destination (a link loop?)"); continue
                    if real_dest == real_src or real_src in real_dest.parents:
                        errors.append(f"{src.name}: a folder cannot be put into itself"); failed.append(src); continue
                if mode == "move" and src.parent == dest_dir: skipped += 1; continue
                target = dest_dir / src.name
                if os.path.lexists(target): target = fm_unique(target, src.is_dir() and not src.is_symlink()); renamed += 1
                job["current"] = src.name
                if (fm_copy_tree if mode == "copy" else fm_move_tree)(src, target, job): copied += 1
            except OSError as error:
                if mode == "copy" and os.path.lexists(target) and target != src:      # an error: the half-made copy is removed (a move cleans up by itself)
                    try: fm_remove_tree(target)
                    except OSError: pass
                errors.append(f"{src.name}: {error.strerror or error}"); failed.append(src)
        return {"done": copied, "renamed": renamed, "skipped": skipped, "errors": errors, "cancelled": job["cancel"].is_set(), "failed": failed}
    return work


# ---------- Trash ----------

def trash_dirs():
    files = TRASH_ROOT / "files"; info = TRASH_ROOT / "info"
    files.mkdir(parents=True, exist_ok=True); info.mkdir(parents=True, exist_ok=True)
    return files, info


def trash_unique_name(name):
    files, info = trash_dirs(); candidate = name; number = 1
    while os.path.lexists(files / candidate) or (info / (candidate + ".trashinfo")).exists():
        number += 1; candidate = f"{name}.{number}"
    return candidate


def trash_put(path, job):
    # Moves a file or folder into the Trash and remembers where it came from. Returns the name inside the Trash.
    files, info = trash_dirs(); name = trash_unique_name(path.name)
    note = info / (name + ".trashinfo")
    note.write_text("[Trash Info]\nPath=" + urllib.parse.quote(os.path.abspath(path)) + "\nDeletionDate=" + time.strftime("%Y-%m-%dT%H:%M:%S") + "\n", encoding="utf-8")
    try:
        if not fm_move_tree(path, files / name, job):
            note.unlink(missing_ok=True); return None
    except BaseException:
        note.unlink(missing_ok=True); raise
    return name


def trash_entries():
    files, info = trash_dirs(); entries = []; seen = set()
    for note in info.glob("*.trashinfo"):
        name = note.name[:-len(".trashinfo")]; target = files / name
        if not os.path.lexists(target): continue
        orig = None; date = ""
        try:
            for line in note.read_text(encoding="utf-8", errors="replace").splitlines():
                if line.startswith("Path="): orig = Path(urllib.parse.unquote(line[5:]))
                elif line.startswith("DeletionDate="): date = line[13:].replace("T", " ")
        except OSError:
            pass
        entries.append({"name": name, "orig": orig, "date": date, "file": target, "info": note}); seen.add(name)
    for target in files.iterdir():                                 # items without a note (put there by other programs)
        if target.name not in seen: entries.append({"name": target.name, "orig": None, "date": "", "file": target, "info": None})
    entries.sort(key=lambda e: e["date"], reverse=True)
    return entries


def trash_restore_work(entries):
    def work(job):
        files, folders, size = fm_scan([e["file"] for e in entries], job["cancel"]); job["total"] = files + folders; job["total_bytes"] = size
        restored = []; errors = []
        for entry in entries:
            if job["cancel"].is_set(): break
            try:
                dest = entry["orig"] or (HOME / entry["name"])
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest = fm_unique(dest, entry["file"].is_dir() and not entry["file"].is_symlink()); job["current"] = dest.name
                if fm_move_tree(entry["file"], dest, job):
                    if entry["info"]: entry["info"].unlink(missing_ok=True)
                    restored.append(dest)
            except OSError as error:
                errors.append(f"{entry['name']}: {error.strerror or error}")
        return {"restored": restored, "errors": errors}
    return work


def trash_delete_entries(entries):
    for entry in entries:
        fm_remove_tree(entry["file"])
        if entry["info"]: entry["info"].unlink(missing_ok=True)


def fm_trash_view(win):
    # The Trash: ENTER / r restore, d delete for good, E empty, q back.
    notice = None; selected = 0
    while True:
        entries = trash_entries()
        labels = []
        for entry in entries:
            where = str(entry["orig"].parent) if entry["orig"] else "(unknown place)"
            labels.append(f"{entry['name'][:32]:<32}  {entry['date'][:16]:<16}  from {where}")
        subtitle = notice or (f"{len(entries)} item{'s' if len(entries) != 1 else ''} in the Trash" if entries else "The Trash is empty")
        chosen = pick_from_list(win, "TRASH", labels, hint="ENTER / r restore │ d delete for good │ E empty the Trash │ q back",
                                subtitle=subtitle, subtitle_color=5, extra=(ord("r"), ord("d"), ord("E")), selected=selected)
        notice = None
        if chosen is None: return
        if chosen[0] == "choose": action, index = ord("r"), chosen[1]
        else: action, index = chosen[1], chosen[2]
        selected = index
        if action == ord("E"):
            if not entries: continue
            files, folders, size = fm_scan([e["file"] for e in entries])
            if fm_confirm(win, "EMPTY THE TRASH", [f"Delete {len(entries)} items for good?", f"{files} files, {max(0, folders)} folders, {fm_size_text(size)}", "This cannot be undone."], 6, "Y"):
                try: trash_delete_entries(entries); notice = "The Trash is empty now"
                except OSError as error: notice = f"Cannot empty: {error}"
        elif entries:
            entry = entries[index]
            if action == ord("r"):
                status, value, _ = fm_job(win, f"Restoring {entry['name']}"[:60], trash_restore_work([entry]))
                if status == "ok" and value["restored"]: notice = f"Restored to {value['restored'][0]}"
                else: notice = "Cannot restore: " + (value["errors"][0] if status == "ok" and value["errors"] else str(value))
            elif action == ord("d"):
                files, folders, size = fm_scan([entry["file"]])
                if fm_confirm(win, "DELETE FOR GOOD", [f"Delete {entry['name']} for good?", f"{files} files, {max(0, folders)} folders, {fm_size_text(size)}", "This cannot be undone."], 6, "Y"):
                    try: trash_delete_entries([entry]); notice = f"Deleted: {entry['name']}"
                    except OSError as error: notice = f"Cannot delete: {error}"
        selected = max(0, min(selected, len(trash_entries()) - 1))


# ---------- bookmarks ----------

def bookmarks_load():
    try:
        data = json.loads(BOOKMARKS_FILE.read_text(encoding="utf-8"))
        marks = [str(item) for item in data if isinstance(item, str)]
    except Exception:
        marks = []
    return marks or [str(HOME)]


def bookmarks_save(marks):
    try:
        private_dir(CONFIG); BOOKMARKS_FILE.write_text(json.dumps(marks, ensure_ascii=False, indent=1), encoding="utf-8")
    except OSError:
        pass


def fm_bookmarks(win, current):
    # Returns the chosen folder (Path) or None.
    selected = 0
    while True:
        marks = bookmarks_load()
        labels = [f"{Path(m).name or m:<24}  {m}" + ("" if Path(m).is_dir() else "   (missing)") for m in marks]
        chosen = pick_from_list(win, "BOOKMARKS", labels, hint="ENTER go │ a add this folder │ d remove │ q back",
                                subtitle=f"Current folder: {current}", extra=(ord("a"), ord("d")), selected=selected)
        if chosen is None: return None
        if chosen[0] == "choose":
            target = Path(marks[chosen[1]])
            if target.is_dir(): return target
            message_screen(win, [f"This folder does not exist any more: {target}"], 6, "BOOKMARKS"); selected = chosen[1]
        elif chosen[1] == ord("a"):
            if str(current) not in marks: marks.append(str(current)); bookmarks_save(marks)
            selected = marks.index(str(current))
        elif chosen[1] == ord("d") and marks:
            index = chosen[2]; del marks[index]; bookmarks_save(marks); selected = max(0, min(index, len(marks) - 1))


def file_manager(win, start=None):
    try: win.keypad(True)
    except Exception: pass
    try: current = Path(start) if start else Path.cwd()
    except OSError: current = HOME
    if not current.is_dir(): current = HOME
    selected = 0
    scroll = 0
    notice = None
    reveal = None
    hidden_dir = None        # folder in which a hidden search result is shown although hidden files are off
    marked = set()           # files marked with SPACE (full paths, they stay marked when you change folder)
    clipboard = None         # {"mode": "copy" | "move", "items": [Path, ...]}
    dircache = {"stamp": None, "items": [], "dirty": True, "time": 0.0}     # the folder is read again only when it changed

    def targets_of(entries, index):
        if marked: return sorted(p for p in marked if os.path.lexists(p))
        if entries[index].name == "..": return []
        return [current / entries[index]]

    def short(items):
        return items[0].name if len(items) == 1 else f"{len(items)} items"

    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " FILE MANAGER ", accent())
        safe_add(win, 1, 2, str(current), 5)
        info_parts = []
        if marked: info_parts.append(f"{len(marked)} marked")
        if clipboard: info_parts.append(f"clipboard: {clipboard['mode']} {len(clipboard['items'])}")
        if info_parts: safe_add(win, 2, 2, " │ ".join(info_parts)[:max(10, w - 4)], 4)

        try: stamp = (current, current.stat().st_mtime_ns)
        except OSError: stamp = (current, None)
        if dircache["dirty"] or dircache["stamp"] != stamp or time.monotonic() - dircache["time"] > 5:
            try: scanned = sorted(current.iterdir(), key=lambda p: (not p.is_dir(), p.name.lower()))
            except (PermissionError, OSError): scanned = []
            dircache.update(stamp=stamp, items=scanned, dirty=False, time=time.monotonic())
        items = dircache["items"]

        if hidden_dir is not None and hidden_dir != current: hidden_dir = None
        if not SETTINGS.get("show_hidden", False) and hidden_dir != current:
            items = [p for p in items if not p.name.startswith(".")]

        entries = [Path("..")] + items
        if reveal is not None:
            for position, entry in enumerate(entries):
                if entry.name == reveal: selected = position
            reveal = None
        selected = max(0, min(selected, len(entries) - 1))

        list_height = max(1, h - 10 + hg(4))

        if selected >= scroll + list_height:
            scroll = selected - list_height + 1
        if selected < scroll:
            scroll = selected
        scroll = max(0, min(scroll, max(0, len(entries) - list_height)))

        for i, item in enumerate(entries[scroll:scroll + list_height]):
            idx = i + scroll
            y = 3 + i

            if item.name == "..":
                name = "↰  Parent directory"
                is_dir = True
            else:
                is_dir = item.is_dir()
                if SETTINGS.get("file_icons", True):
                    name = ("📁 " if is_dir else "📄 ") + item.name
                else:
                    name = item.name + ("/" if is_dir else "")

            color = 2 if idx == selected else (accent() if is_dir else 1)
            is_marked = item.name != ".." and (current / item) in marked
            safe_add(win, y, 2, "● " if is_marked else "  ", accent())
            safe_add(win, y, 4, name[:max(10, w - 8)], color)

        draw_scrollbar(win, 3, list_height, scroll, list_height, len(entries))
        if notice: safe_add(win, h - 6 + hg(4), 2, notice[0][:max(0, w - 6)], notice[1])
        hint_add(win, h - 5, 2, "↑↓ move │ ENTER open │ BACKSPACE up │ SPACE mark │ a all │ / search"[:max(10, w - 4)], 5)
        hint_add(win, h - 4, 2, "c copy │ m move │ p paste │ r rename │ n new file │ N new folder"[:max(10, w - 4)], 5)
        hint_add(win, h - 3, 2, "d to Trash │ D delete for good │ t Trash │ b bookmarks │ B add bookmark"[:max(10, w - 4)], 5)
        hint_add(win, h - 2, 2, "e edit │ x run │ h hex │ o system app │ T Terminal here │ q exit"[:max(10, w - 4)], 5)

        status_bar(win)

        win.refresh()
        key = timed_key(win)
        if key != -1: notice = None
        if key not in (-1, curses.KEY_UP, curses.KEY_DOWN, curses.KEY_PPAGE, curses.KEY_NPAGE, curses.KEY_HOME, curses.KEY_END, ord("j"), ord("k")):
            dircache["dirty"] = True              # anything but moving the cursor may change the folder

        if key == 27:
            if marked: marked.clear()
            else: return
        elif key == ord("q"):
            return None

        elif key in (curses.KEY_UP, ord("k")):
            selected = max(0, selected - 1)

        elif key in (curses.KEY_DOWN, ord("j")):
            selected = min(len(entries) - 1, selected + 1)

        elif key == curses.KEY_PPAGE:
            selected = max(0, selected - list_height)

        elif key == curses.KEY_NPAGE:
            selected = min(len(entries) - 1, selected + list_height)

        elif key == curses.KEY_HOME:
            selected = 0

        elif key == curses.KEY_END:
            selected = len(entries) - 1

        elif key in (curses.KEY_BACKSPACE, 127, 8):
            came = current.name; current = current.parent
            selected = 0
            scroll = 0
            reveal = came or None                       # the cursor stands on the folder we came from

        elif key == ord(" "):
            if entries[selected].name == "..": notice = ("Select a file or folder first", 5)
            else:
                path = current / entries[selected]
                if path in marked: marked.discard(path)
                else: marked.add(path)
                selected = min(len(entries) - 1, selected + 1)

        elif key == ord("a"):
            everything = {current / p for p in items}
            if everything and everything <= marked: marked -= everything
            else: marked |= everything

        elif key in (ord("c"), ord("m")):
            targets = targets_of(entries, selected)
            if not targets: notice = ("Select a file or folder first (SPACE marks several)", 5)
            else:
                mode = "copy" if key == ord("c") else "move"
                clipboard = {"mode": mode, "items": targets}; marked.clear()
                notice = (f"{'Copied' if mode == 'copy' else 'Cut'} {short(targets)}: open the destination folder and press p", 4)

        elif key == ord("p"):
            if not clipboard: notice = ("Nothing to paste: mark files, then press c (copy) or m (move)", 5)
            else:
                mode, source_items = clipboard["mode"], clipboard["items"]
                status, value, seconds = fm_job(win, f"{'Copying' if mode == 'copy' else 'Moving'} {short(source_items)}"[:60], fm_paste_work(source_items, mode, current))
                if status == "error": notice = (f"Cannot paste: {value}", 6)
                else:
                    text = f"{'Copied' if mode == 'copy' else 'Moved'} {value['done']} of {len(source_items)}"
                    if value["renamed"]: text += f" ({value['renamed']} got a new name: nothing was overwritten)"
                    if value["skipped"]: text += f", {value['skipped']} already here"
                    if value["cancelled"]: text += " - cancelled"
                    notice = (text, 6 if value["errors"] or value["cancelled"] else 4)
                    if value["errors"]: message_screen(win, value["errors"][:8], 6, "FILE MANAGER")
                    if seconds > 3: notify(text, "ok")
                    if mode == "move" and not value["cancelled"]:
                        left = [path for path in value.get("failed", []) if os.path.lexists(path)]
                        clipboard = {"mode": "move", "items": left} if left else None      # what could not be moved stays on the clipboard
                    reveal = None

        elif key in (ord("r"), curses.KEY_F2):
            if marked and len(marked) > 1: notice = ("Rename works on one item: clear the marks (Esc) first", 5)
            elif entries[selected].name == "..": notice = ("Select a file or folder first", 5)
            else:
                old = current / entries[selected]
                new_name = prompt(win, f"Rename {old.name} to: ", old.name).strip()
                if not PROMPT_CANCELLED and new_name and new_name != old.name:
                    if "/" in new_name or new_name in (".", ".."): notice = ("A name cannot contain / and cannot be . or ..", 6)
                    elif os.path.lexists(current / new_name): notice = (f"{new_name} already exists here", 6)
                    else:
                        try:
                            os.rename(old, current / new_name); reveal = new_name; marked.discard(old)
                            notice = (f"Renamed to {new_name}", 4)
                        except OSError as error: notice = (f"Cannot rename: {error.strerror or error}", 6)

        elif key == ord("N"):
            name = prompt(win, "New folder name: ").strip()
            if name and not PROMPT_CANCELLED:
                if name in (".", "..") or name.startswith("/"): notice = ("Give a name or a path inside this folder", 6)
                elif os.path.lexists(current / name): notice = (f"{name} already exists here", 6)
                else:
                    try:
                        (current / name).mkdir(parents=True); reveal = Path(name).parts[0]; notice = (f"Created folder {name}", 4)
                    except OSError as error: notice = (f"Cannot create the folder: {error.strerror or error}", 6)

        elif key == ord("/"):
            found = fm_search(win, current)
            if found is not None:
                current = found.parent; reveal = found.name; scroll = 0
                if found.name.startswith("."): hidden_dir = current      # a hidden result is shown in its folder even if hidden files are off

        elif key == ord("n"):
            name = prompt(win, "New file name: ").strip()
            if name and not PROMPT_CANCELLED:
                path = Path(name).expanduser()
                text_editor_app(win, current / path if not path.is_absolute() else path)

        elif key in (ord("d"), curses.KEY_DC, ord("D")):
            targets = targets_of(entries, selected)
            forever = key == ord("D")
            if not targets: notice = ("Select a file or folder first (SPACE marks several)", 5)
            elif any(TRASH_ROOT in t.parents or t == TRASH_ROOT for t in targets) and not forever:
                notice = ("This is the Trash itself: press t to restore, or D to delete for good", 5)
            else:
                status, scan = run_task(win, "Calculating the size...", lambda t=targets: fm_scan(t))
                if status != "ok": continue
                files, folders, size = scan
                inside = max(0, folders - sum(1 for t in targets if t.is_dir() and not t.is_symlink()))
                detail = f"{files} file{'s' if files != 1 else ''}" + (f" and {inside} folder{'s' if inside != 1 else ''} inside" if inside else "") + f", {fm_size_text(size)}"
                names = [t.name + ("/" if t.is_dir() and not t.is_symlink() else "") for t in targets]
                listing = ", ".join(names[:4]) + (f" and {len(names) - 4} more" if len(names) > 4 else "")
                if forever:
                    sure = fm_confirm(win, "DELETE FOR GOOD", [f"Delete {short(targets)} for good?", listing, detail, "This cannot be undone (it does not go to the Trash)."], 6, "Y")
                else:
                    sure = fm_confirm(win, "MOVE TO THE TRASH", [f"Move {short(targets)} to the Trash?", listing, detail, "You can restore it later in the Trash (t)."], 5)
                if not sure: notice = ("Cancelled", 5); continue

                def delete_work(job, targets=targets, forever=forever):
                    job["total"] = len(targets); moved = 0; errors = []
                    for t in targets:
                        if job["cancel"].is_set(): break
                        job["current"] = t.name
                        try:
                            if forever: fm_remove_tree(t); job["done"] += 1; moved += 1
                            elif trash_put(t, job) is not None: moved += 1
                        except OSError as error: errors.append(f"{t.name}: {error.strerror or error}")
                    return moved, errors

                status, value, seconds = fm_job(win, ("Deleting " if forever else "Moving to the Trash: ") + short(targets), delete_work)
                if status == "error": notice = (f"Cannot delete: {value}", 6)
                else:
                    moved, errors = value
                    marked.difference_update(targets)
                    notice = (f"{'Deleted' if forever else 'Moved to the Trash'}: {moved} of {len(targets)}", 6 if errors else 4)
                    if errors: message_screen(win, errors[:8], 6, "FILE MANAGER")
                    if seconds > 3: notify(f"{'Deleted' if forever else 'Moved to the Trash'}: {moved} items", "ok")

        elif key == ord("t"):
            fm_trash_view(win)

        elif key == ord("b"):
            chosen = fm_bookmarks(win, current)
            if chosen is not None: current = chosen; selected = 0; scroll = 0

        elif key == ord("B"):
            marks = bookmarks_load()
            if str(current) in marks: notice = ("This folder is already in the bookmarks", 5)
            else: marks.append(str(current)); bookmarks_save(marks); notice = (f"Bookmarked: {current}", 4)

        elif key == ord("T"):
            terminal_app(win, start=current)

        elif key in (ord("e"), ord("x"), ord("h"), ord("o")):
            item = entries[selected]
            if item.name == "..":
                notice = ("Select a file first", 5)
                continue
            target = current / item
            if target.is_dir():
                notice = ("This is a folder: press ENTER to open it", 5)
            elif key == ord("e"):
                text_editor_app(win, target)
            elif key == ord("h"):
                hex_viewer_app(win, target)
            elif key == ord("x"):
                command = fm_run_command(target)
                if command is None:
                    notice = ("Not a program: it has no execute permission (and is not .py / .sh)", 5)
                else:
                    run_external(win, f"cd {shlex_quote(str(current))} && {command}")
            elif key == ord("o"):
                notice = open_with_system(win, target)

        elif key in (10, 13, curses.KEY_ENTER):
            item = entries[selected]

            if item.name == "..":
                came = current.name; current = current.parent
                selected = 0
                scroll = 0
                reveal = came or None
                continue

            target = current / item

            if target.is_dir():
                current = target
                selected = 0
                scroll = 0

            else:
                fm_open_file(win, target)


def shlex_quote(text):
    import shlex
    return shlex.quote(text)


# ─────────────────────────────────────────────
# Text viewer
# ─────────────────────────────────────────────

def text_viewer(win, title, text):
    lines = text.splitlines() or [""]
    offset = 0

    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, f" {title} ", accent())

        visible = max(1, h - 4 + hg(1))

        for i, line in enumerate(lines[offset:offset + visible]):
            safe_add(win, 2 + i, 1, line[:w - 4], 1)
        draw_scrollbar(win, 2, visible, offset, visible, len(lines))

        hint_add(win, h - 1, 2, "↑↓ Scroll  PgUp/PgDn  q Close", 5)
        status_bar(win)
        win.refresh()

        key = timed_key(win)

        if key in (ord("q"), 27):
            return
        elif key in (curses.KEY_UP, ord("k")):
            offset = max(0, offset - 1)
        elif key in (curses.KEY_DOWN, ord("j")):
            offset = min(max(0, len(lines) - visible), offset + 1)
        elif key == curses.KEY_NPAGE:
            offset = min(max(0, len(lines) - visible), offset + visible)
        elif key == curses.KEY_PPAGE:
            offset = max(0, offset - visible)


# ─────────────────────────────────────────────
# System monitor
# ─────────────────────────────────────────────

def system_monitor(win):
    process_offset=0
    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " SYSTEM MONITOR ", accent())
        hint_add(win, 1, 2, f"Refresh: {SETTINGS.get('refresh_rate', 1)} sec │ ↑↓ scroll processes │ q: exit", 5)

        if psutil:
            cpu = psutil.cpu_percent(interval=None)
            memory = psutil.virtual_memory()
            disk = psutil.disk_usage("/")
            swap = psutil.swap_memory()

            safe_add(win, 3, 2, f"CPU      {cpu:5.1f}%  {bar(cpu, 100)}", 4)
            safe_add(win, 5, 2,
                     f"RAM      {memory.percent:5.1f}%  "
                     f"{bar(memory.percent, 100)}", 3)

            safe_add(win, 6, 2,
                     f"         {memory.used / 1024**3:.2f} / "
                     f"{memory.total / 1024**3:.2f} GB", 1)

            safe_add(win, 8, 2,
                     f"DISK     {disk.percent:5.1f}%  "
                     f"{bar(disk.percent, 100)}", 5)

            safe_add(win, 9, 2,
                     f"         {disk.used / 1024**3:.1f} / "
                     f"{disk.total / 1024**3:.1f} GB", 1)

            safe_add(win, 11, 2,
                     f"SWAP     {swap.percent:5.1f}%  "
                     f"{bar(swap.percent, 100)}", 7)

            safe_add(win, 13, 2, "TOP PROCESSES", 3)

            try:
                processes = sorted(
                    psutil.process_iter(
                        ["pid", "name", "memory_percent", "cpu_percent"]
                    ),
                    key=lambda p: process_sort_key(p.info)
                )

                visible=max(1,h-17); process_offset=max(0,min(process_offset,max(0,len(processes)-visible)))
                for i, p in enumerate(processes[process_offset:process_offset+visible]):
                    info = p.info
                    name = (info["name"] or "?")[:24]
                    safe_add(
                        win, 14 + i, 2,
                        f"{info['pid']:>6} {name:<25} "
                        f"RAM {info['memory_percent'] or 0:5.1f}%  "
                        f"CPU {info['cpu_percent'] or 0:5.1f}%",
                        1
                    )

            except Exception:
                pass

        else:
            center(win, 5, "Install python3-psutil for monitoring", 5)

        status_bar(win)

        win.refresh()
        win.timeout(max(250, int(1000 * SETTINGS.get("refresh_rate", 1))))
        key = win.getch()
        win.timeout(-1)
        win.timeout(-1)

        if key in (ord("q"), 27):
            return
        elif key==curses.KEY_DOWN: process_offset+=1
        elif key==curses.KEY_UP: process_offset=max(0,process_offset-1)
        elif key==curses.KEY_NPAGE: process_offset+=max(1,h-17)
        elif key==curses.KEY_PPAGE: process_offset=max(0,process_offset-max(1,h-17))


# ─────────────────────────────────────────────
# Network tools
# ─────────────────────────────────────────────

def monitor_hub(win):
    modes = [("System Monitor", system_monitor), ("Process Manager", process_manager), ("Disk & Installed Apps", disk_usage_app)]
    selected = 0
    while True:
        win.erase(); h,w=win.getmaxyx()
        safe_add(win,0,2," SYSTEM CENTER ",accent())
        hint_add(win,2,2,"←→ select module │ ENTER open │ q return",5)
        for i,(name,fn) in enumerate(modes):
            pointer_line(win,4+i,3,name,i==selected)
        status_bar(win); win.refresh()
        key=timed_key(win)
        if key in (ord("q"),27): return
        if key in (curses.KEY_LEFT,curses.KEY_UP): selected=(selected-1)%len(modes)
        elif key in (curses.KEY_RIGHT,curses.KEY_DOWN): selected=(selected+1)%len(modes)
        elif key in (10,13,curses.KEY_ENTER): modes[selected][1](win)

# ─────────────────────────────────────────────
# Minesweeper (2.3, step 4)
# ─────────────────────────────────────────────
# Menu: size and difficulty. Keys: ←↑↓→ move, ENTER open (on a number with enough flags around it: open the rest), F flag, ENTER / R new game
# after a loss (or the next level after a win), q back to the menu. Unicode: frame from the Unicode table, closed cell ╬ (looks like the # of ASCII), mine ✕.
# ASCII: frame |-+, closed cell #, mine *. The numbers are colored as in the original game.

MINE_SIZES = [("Small", 9, 9), ("Medium", 16, 16), ("Large", 30, 16), ("Screen", 0, 0)]       # Screen: as large as the terminal allows
MINE_LEVELS = [("Easy", 0.12), ("Normal", 0.16), ("Hard", 0.21)]                             # share of the cells that are mines
MINE_RECORD_FILE = DATA / "minesweeper_record.json"


def mine_number_attr(number):
    # The colors of the original game (blue, green, red, dark blue, dark red, teal, black -> magenta here, gray), as far as a terminal has them.
    pairs = {1: curses.color_pair(8) | curses.A_BOLD, 2: curses.color_pair(4), 3: curses.color_pair(6) | curses.A_BOLD, 4: curses.color_pair(8),
             5: curses.color_pair(6), 6: curses.color_pair(3), 7: curses.color_pair(7), 8: curses.color_pair(1) | curses.A_DIM}
    return pairs.get(number, curses.color_pair(1))


def mine_put(win, y, x, text, attr):
    try: win.addstr(y, x, gfx(text), attr)
    except curses.error: pass


def mine_dims(size_idx, level_idx, w, h):
    # (columns, rows, mines) for the chosen size and difficulty on a terminal of w x h (a cell is two characters wide, the frame takes three).
    _, cols, rows = MINE_SIZES[size_idx]
    if cols == 0: cols, rows = (w - 8) // 2, h - 10
    cols = max(8, min(cols, (w - 6) // 2, 50)); rows = max(6, min(rows, h - 9, 30))
    mines = max(1, min(cols * rows - 9, round(cols * rows * MINE_LEVELS[level_idx][1])))
    return cols, rows, mines


def mine_load_records():
    try:
        data = json.loads(MINE_RECORD_FILE.read_text(encoding="utf-8"))
        return {str(k): int(v) for k, v in data.items()} if isinstance(data, dict) else {}
    except Exception:
        return {}


def mine_save_records(records):
    try: MINE_RECORD_FILE.write_text(json.dumps(records), encoding="utf-8")
    except Exception: pass


class MineField:
    # The game board: mines are placed at the first opening (that cell and its neighbours are free), then flood fill, flags, chords.
    def __init__(self, cols, rows, mines):
        self.cols, self.rows, self.mines = cols, rows, mines
        self.mine = [[False] * cols for _ in range(rows)]; self.adj = [[0] * cols for _ in range(rows)]
        self.open = [[False] * cols for _ in range(rows)]; self.flag = [[False] * cols for _ in range(rows)]
        self.placed = False; self.state = "play"; self.opened = 0; self.boom = None

    def around(self, r, c):
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if (dr or dc) and 0 <= r + dr < self.rows and 0 <= c + dc < self.cols: yield r + dr, c + dc

    def place(self, r0, c0):
        free = {(r0, c0)} | set(self.around(r0, c0))
        if self.rows * self.cols - len(free) < self.mines: free = {(r0, c0)}
        cells = [(r, c) for r in range(self.rows) for c in range(self.cols) if (r, c) not in free]
        for r, c in random.sample(cells, self.mines): self.mine[r][c] = True
        for r in range(self.rows):
            for c in range(self.cols): self.adj[r][c] = sum(self.mine[y][x] for y, x in self.around(r, c))
        self.placed = True

    def flags(self): return sum(row.count(True) for row in self.flag)

    def toggle_flag(self, r, c):
        if self.state == "play" and not self.open[r][c]: self.flag[r][c] = not self.flag[r][c]

    def reveal(self, r, c):
        if self.state != "play" or self.open[r][c] or self.flag[r][c]: return
        if not self.placed: self.place(r, c)
        if self.mine[r][c]: self.state = "lost"; self.boom = (r, c); self.open[r][c] = True; return
        stack = [(r, c)]
        while stack:
            y, x = stack.pop()
            if self.open[y][x] or self.flag[y][x] or self.mine[y][x]: continue
            self.open[y][x] = True; self.opened += 1
            if self.adj[y][x] == 0: stack.extend(self.around(y, x))
        if self.opened == self.rows * self.cols - self.mines:
            self.state = "won"
            for y in range(self.rows):
                for x in range(self.cols):
                    if self.mine[y][x]: self.flag[y][x] = True

    def chord(self, r, c):
        # ENTER on an opened number whose flags are all set: opens the other cells around it
        if self.state != "play" or not self.open[r][c] or self.adj[r][c] == 0: return
        near = list(self.around(r, c))
        if sum(self.flag[y][x] for y, x in near) != self.adj[r][c]: return
        for y, x in near:
            if not self.flag[y][x]: self.reveal(y, x)


def minesweeper_app(win):
    try: win.keypad(True)
    except Exception: pass
    size_idx, level_idx, selected = 0, 0, 0
    records = mine_load_records()

    def record_key(): return f"{MINE_SIZES[size_idx][0]}-{MINE_LEVELS[level_idx][0]}".lower()

    def settings_menu():
        nonlocal size_idx, level_idx, selected
        while True:
            win.erase(); h, w = win.getmaxyx(); safe_add(win, 0, 2, " MINESWEEPER ", accent())
            cols, rows, mines = mine_dims(size_idx, level_idx, w, h)
            options = [("Size", MINE_SIZES[size_idx][0]), ("Difficulty", f"{MINE_LEVELS[level_idx][0]} ({round(MINE_LEVELS[level_idx][1] * 100)}% mines)"), ("Start game", "ENTER")]
            sy = max(3, (h - len(options)) // 2 - 1); sx = max(2, (w - 34) // 2)
            for i, (label, value) in enumerate(options): safe_add(win, sy + i, sx, f"{label:<12}: {value}", 2 if i == selected else 1)
            center(win, sy + len(options) + 1, f"{cols} x {rows} cells, {mines} mines │ Record: {records.get(record_key(), 0)} level{'s' if records.get(record_key(), 0) != 1 else ''}", 1)
            hint_center(win, h - 2, "↑↓ choose option │ ←→ adjust │ ENTER start │ q games menu", 5); win.refresh(); k = timed_key(win)
            if k in (ord("q"), 27): return False
            if k == curses.KEY_UP: selected = max(0, selected - 1)
            elif k == curses.KEY_DOWN: selected = min(len(options) - 1, selected + 1)
            elif k in (curses.KEY_LEFT, curses.KEY_RIGHT):
                direction = -1 if k == curses.KEY_LEFT else 1
                if selected == 0: size_idx = (size_idx + direction) % len(MINE_SIZES)
                elif selected == 1: level_idx = (level_idx + direction) % len(MINE_LEVELS)
            elif k in (10, 13, curses.KEY_ENTER) and selected == len(options) - 1: return True

    while settings_menu():
        h, w = win.getmaxyx()
        cols, rows, mines = mine_dims(size_idx, level_idx, w, h)
        level = 1; field = MineField(cols, rows, mines); cr, cc = rows // 2, cols // 2
        while True:
            win.erase(); h, w = win.getmaxyx()
            ox = max(1, (w - (cols * 2 + 3)) // 2); oy = max(4, (h - (rows + 2)) // 2)
            safe_add(win, 0, 2, " MINESWEEPER ", accent())
            record = records.get(record_key(), 0)
            center(win, max(1, oy - 2), f"Level {level} │ Record {record} │ Mines {field.mines - field.flags()}", 5)
            framed_box(win, oy, ox, rows + 2, cols * 2 + 3, MINE_SIZES[size_idx][0], accent())
            closed = "╬" if GFX["unicode"] else "#"; bomb = "✕" if GFX["unicode"] else "*"
            for r in range(rows):
                for c in range(cols):
                    x = ox + 2 + c * 2; y = oy + 1 + r
                    if field.state == "lost" and field.mine[r][c] and not field.flag[r][c]:
                        glyph, attr = bomb, (curses.color_pair(15) if field.boom == (r, c) else curses.color_pair(6) | curses.A_BOLD)
                    elif field.flag[r][c]:
                        wrong = field.state == "lost" and not field.mine[r][c]
                        glyph, attr = "F", curses.color_pair(6 if wrong else accent()) | curses.A_BOLD
                    elif not field.open[r][c]: glyph, attr = closed, curses.color_pair(5)
                    elif field.adj[r][c] == 0: glyph, attr = " ", curses.color_pair(1)
                    else: glyph, attr = str(field.adj[r][c]), mine_number_attr(field.adj[r][c])
                    if (r, c) == (cr, cc) and field.state == "play": mine_put(win, y, x - 1, " " + glyph + " ", curses.color_pair(2))      # the selected cell
                    else: mine_put(win, y, x, glyph, attr)
            if field.state == "lost": center(win, oy + rows + 3, "GAME OVER │ ENTER / R new game │ q menu", 6)
            elif field.state == "won": center(win, oy + rows + 3, f"LEVEL {level} CLEARED │ ENTER / R next level │ q menu", 4)
            hint_center(win, h - 2, "←↑↓→ move │ ENTER open │ F flag │ q menu", 5)
            win.refresh(); k = timed_key(win)
            if k in (ord("q"), 27): break
            if field.state == "play":
                if k == curses.KEY_UP: cr = max(0, cr - 1)
                elif k == curses.KEY_DOWN: cr = min(rows - 1, cr + 1)
                elif k == curses.KEY_LEFT: cc = max(0, cc - 1)
                elif k == curses.KEY_RIGHT: cc = min(cols - 1, cc + 1)
                elif k in (ord("f"), ord("F")): field.toggle_flag(cr, cc)
                elif k in (10, 13, curses.KEY_ENTER):
                    if field.open[cr][cc]: field.chord(cr, cc)
                    else: field.reveal(cr, cc)
                    if field.state == "won" and level > records.get(record_key(), 0):          # the record: most levels cleared in a row
                        records[record_key()] = level; mine_save_records(records)
            elif k in (10, 13, curses.KEY_ENTER, ord("r"), ord("R")):
                level = level + 1 if field.state == "won" else 1                               # after a win the next level, after a loss from level 1
                field = MineField(cols, rows, mines); cr, cc = rows // 2, cols // 2


def games_app(win):
    try: win.keypad(True)
    except Exception: pass
    games=[("Snake",snake_app),("2048",game_2048),("Tetris",tetris_app),("Minesweeper",minesweeper_app)]
    selected=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," GAMES ",accent())
        hint_center(win,max(2,h//2-len(games)-3),"↑↓ select │ ENTER play │ q return",5)
        gx=max(1,(w-14)//2); gy=max(4,(h-len(games))//2)
        for i,(name,fn) in enumerate(games): pointer_line(win,gy+i,gx,name,i==selected)
        win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: selected=max(0,selected-1)
        elif key==curses.KEY_DOWN: selected=min(len(games)-1,selected+1)
        elif key in (10,13,curses.KEY_ENTER) and games[selected][1]: games[selected][1](win)


def snake_app(win):
    import random
    try: win.keypad(True)
    except Exception: pass
    h,w=win.getmaxyx()
    presets=[("Small",22,10),("Medium",32,14),("Large",min(48,w-8),min(20,h-9))]
    selected=0; field_idx=1; speed_idx=1; food_idx=0
    speeds=[150,115,85,60]; food_counts=[1,2,3]
    record_file=DATA/"snake_record.json"
    try: record=int(json.loads(record_file.read_text()).get("record",0))
    except Exception: record=0
    def settings_menu():
        nonlocal selected,field_idx,speed_idx,food_idx
        while True:
            win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," SNAKE SETTINGS ",accent())
            opts=[("Field size",presets[field_idx][0]),("Speed",["Slow","Normal","Fast","Very fast"][speed_idx]),("Food count",str(food_counts[food_idx])),("Start game","ENTER")]
            sy=max(3,(h-len(opts))//2); sx=max(2,(w-26)//2)
            for i,(label,value) in enumerate(opts): safe_add(win,sy+i,sx,f"{label:<16}: {value}",2 if i==selected else 1)
            hint_center(win,h-2,"↑↓ choose option │ ←→ adjust │ ENTER start │ q games menu",5); win.refresh(); k=timed_key(win)
            if k in (ord('q'),27): return False
            if k==curses.KEY_UP: selected=max(0,selected-1)
            elif k==curses.KEY_DOWN: selected=min(3,selected+1)
            elif k in (curses.KEY_LEFT,curses.KEY_RIGHT):
                direction=-1 if k==curses.KEY_LEFT else 1
                if selected==0: field_idx=(field_idx+direction)%len(presets)
                elif selected==1: speed_idx=(speed_idx+direction)%len(speeds)
                elif selected==2: food_idx=(food_idx+direction)%len(food_counts)
            elif k in (10,13,curses.KEY_ENTER) and selected==3: return True
    while settings_menu():
        _,field_w,field_h=presets[field_idx]
        field_w=max(14,min(field_w,w-8)); field_h=max(8,min(field_h,h-9))
        def make_food(body, foods):
            free=[(yy,xx) for yy in range(1,field_h-1) for xx in range(1,field_w-1) if (yy,xx) not in body]
            random.shuffle(free); return free[:foods]
        snake=[(field_h//2,field_w//2),(field_h//2,field_w//2-1),(field_h//2,field_w//2-2)]
        direction=(0,1); foods=make_food(snake,food_counts[food_idx]); score=0; gameover=False
        moved=direction     # direction of the last real step: a reversal is judged against it
        def step_delay(d): return speeds[speed_idx]/1000*(1.65 if d[0] else 1.0)   # vertical steps are slower: terminal cells are taller than wide
        next_step=time.monotonic()+step_delay(direction)
        while not gameover:
            win.erase(); h,w=win.getmaxyx(); ox=max(1,(w-field_w)//2); oy=max(3,(h-field_h)//2)
            safe_add(win,0,2," SNAKE ",accent()); center(win,max(1,oy-2),f"Score {score} │ Record {record}"+("" if SETTINGS.get("hide_hints",False) else " │ ←↑↓→ move │ q quit"),5)
            framed_box(win,oy,ox,field_h,field_w,"Snake",accent())   # same frame as in Tetris
            for yy,xx in snake: safe_add(win,oy+yy,ox+xx,"█",accent())
            for yy,xx in foods: safe_add(win,oy+yy,ox+xx,"●",5)
            win.refresh(); win.timeout(max(1,math.ceil((next_step-time.monotonic())*1000))); k=win.getch(); win.timeout(-1)
            if k in (ord('q'),27): gameover=True; break
            dirs={curses.KEY_UP:(-1,0),curses.KEY_DOWN:(1,0),curses.KEY_LEFT:(0,-1),curses.KEY_RIGHT:(0,1)}
            if k in dirs and dirs[k]!=(-moved[0],-moved[1]): direction=dirs[k]
            # The snake moves only on the timer. A key press just steers; it used to cut the wait short
            # (and holding an arrow key made the snake run), which looked like speeding up.
            if time.monotonic()+0.002<next_step: continue
            moved=direction; next_step=time.monotonic()+step_delay(direction)
            head=(snake[0][0]+direction[0],snake[0][1]+direction[1]); eating=head in foods
            hit=head[0]<=0 or head[0]>=field_h-1 or head[1]<=0 or head[1]>=field_w-1 or head in (snake if eating else snake[:-1])
            if hit:
                gameover=True
                break
            snake.insert(0,head)
            if eating:
                score+=10; foods.remove(head)
                if not foods: foods=make_food(snake,food_counts[food_idx])
                if score>record:
                    record=score
                    try: record_file.write_text(json.dumps({"record":record}),encoding="utf-8")
                    except Exception: pass
            else: snake.pop()
        if score>record: record=score
        win.erase(); center(win,4,"GAME OVER" if score else "GAME ENDED",6); center(win,6,f"Score: {score} │ Record: {record}",5)
        center(win,8,"ENTER — restart with settings | q — games menu",1); win.refresh()
        while True:
            k=timed_key(win)
            if k in (ord('q'),27): break
            if k in (10,13,curses.KEY_ENTER): break
        if k in (ord('q'),27): break


def game_2048(win):
    import random
    size=4; board=[[0]*size for _ in range(size)]; score=0
    def spawn():
        empty=[(r,c) for r in range(size) for c in range(size) if not board[r][c]]
        if empty:
            r,c=random.choice(empty); board[r][c]=4 if random.random()<0.1 else 2
    def move(direction):
        nonlocal score
        changed=False
        for i in range(size):
            line=[board[i][j] for j in range(size)] if direction in ('left','right') else [board[j][i] for j in range(size)]
            if direction in ('right','down'): line.reverse()
            compact=[v for v in line if v]; merged=[]; j=0
            while j<len(compact):
                if j+1<len(compact) and compact[j]==compact[j+1]: merged.append(compact[j]*2); score+=compact[j]*2; j+=2
                else: merged.append(compact[j]); j+=1
            merged += [0]*(size-len(merged))
            if direction in ('right','down'): merged.reverse()
            old=[board[i][j] for j in range(size)] if direction in ('left','right') else [board[j][i] for j in range(size)]
            if merged!=old: changed=True
            if direction in ('left','right'):
                board[i]=merged
            else:
                for j,v in enumerate(merged): board[j][i]=v
        return changed
    def new_game():
        nonlocal score
        for r in range(size): board[r]=[0]*size
        score=0; spawn(); spawn()
    def can_move():
        for r in range(size):
            for c in range(size):
                if not board[r][c]: return True
                if c+1<size and board[r][c]==board[r][c+1]: return True
                if r+1<size and board[r][c]==board[r+1][c]: return True
        return False
    won=False; spawn(); spawn()
    while True:
        over=not can_move()
        if any(val>=2048 for row in board for val in row): won=True
        win.erase(); h,w=win.getmaxyx(); oy=max(4,(h-10)//2); ox=max(1,(w-26)//2)
        safe_add(win,0,2," 2048 ",accent()); center(win,max(1,oy-3),f"Score {score}"+("" if SETTINGS.get("hide_hints",False) else " │ Arrow keys move │ q exit"),5)
        for r in range(size):
            for c in range(size):
                val=board[r][c]; safe_add(win,oy+r*3, ox+c*7,f"{val or '.':^5}",accent() if val>=128 else 2 if val else 1)
        if over: center(win,max(1,oy-2),"GAME OVER: no moves left │ ENTER restart │ q exit",6)
        elif won: center(win,max(1,oy-2),"You reached 2048! Keep playing if you like",4)
        hint_center(win,min(h-2,oy+11),"Merge identical tiles to reach 2048",5); win.refresh(); k=timed_key(win)
        if k in (ord('q'),27): return
        dirs={curses.KEY_LEFT:'left',curses.KEY_RIGHT:'right',curses.KEY_UP:'up',curses.KEY_DOWN:'down'}
        if over:
            if k in (10,13,curses.KEY_ENTER): new_game(); won=False
        elif k in dirs and move(dirs[k]): spawn()


# ─────────────────────────────────────────────
# Tetris
# ─────────────────────────────────────────────

TETRIS_W, TETRIS_H = 10, 20
TETRIS_SHAPES = {
    "I": ["....", "####", "....", "...."],
    "O": ["##", "##"],
    "T": [".#.", "###", "..."],
    "S": [".##", "##.", "..."],
    "Z": ["##.", ".##", "..."],
    "J": ["#..", "###", "..."],
    "L": ["..#", "###", "..."],
}
TETRIS_LINE_POINTS = (0, 100, 300, 500, 800)   # score for 0..4 cleared lines, multiplied by the level
TETRIS_KICKS = ((0, 0), (0, -1), (0, 1), (0, -2), (0, 2), (1, 0), (-1, 0))   # (row, col) shifts tried when rotating


def tetris_matrix(name):
    return [[ch == "#" for ch in row] for row in TETRIS_SHAPES[name]]


def tetris_rotate(matrix):
    # Clockwise rotation of a square matrix.
    size = len(matrix)
    return [[matrix[size - 1 - c][r] for c in range(size)] for r in range(size)]


def tetris_cells(matrix):
    return [(r, c) for r, line in enumerate(matrix) for c, filled in enumerate(line) if filled]


def tetris_fits(board, cells, row, col):
    for r, c in cells:
        rr, cc = row + r, col + c
        if cc < 0 or cc >= TETRIS_W or rr < 0 or rr >= TETRIS_H or board[rr][cc]:
            return False
    return True


def tetris_clear_lines(board):
    # Removes full lines in place, returns how many were removed.
    kept = [line for line in board if not all(line)]
    cleared = TETRIS_H - len(kept)
    board[:] = [[0] * TETRIS_W for _ in range(cleared)] + kept
    return cleared


def tetris_ghost_row(board, cells, row, col):
    while tetris_fits(board, cells, row + 1, col):
        row += 1
    return row


def tetris_delay(level):
    # Seconds between automatic falls: 0.80 s on level 1, getting faster every level.
    return max(0.07, 0.8 * (0.86 ** (level - 1)))


TETRIS_HELP = [("Left", "h, ←"), ("Right", "l, →"), ("Down", "j, ↓"), ("Rotate", "k, ↑"),
               ("Drop", "space"), ("Quit", "q"), ("Restart", "enter")]


def tetris_app(win):
    import random
    try: win.keypad(True)
    except Exception: pass

    bag = []
    def next_name():
        if not bag:                       # 7-bag: every piece appears once per bag
            bag.extend(TETRIS_SHAPES); random.shuffle(bag)
        return bag.pop()

    g = {}
    def spawn():
        g["matrix"] = tetris_matrix(g["next"]); g["next"] = next_name()
        cells = tetris_cells(g["matrix"])
        g["row"] = -min(r for r, _ in cells)          # the top filled row of the piece sits on row 0
        g["col"] = (TETRIS_W - len(g["matrix"])) // 2
        if not tetris_fits(g["board"], cells, g["row"], g["col"]): g["over"] = True

    def new_game():
        g.update(board=[[0] * TETRIS_W for _ in range(TETRIS_H)], score=0, lines=0, level=1, over=False, next=next_name())
        spawn()

    def cur_cells(): return tetris_cells(g["matrix"])

    def try_move(dr, dc):
        if tetris_fits(g["board"], cur_cells(), g["row"] + dr, g["col"] + dc):
            g["row"] += dr; g["col"] += dc
            return True
        return False

    def try_rotate():
        rotated = tetris_rotate(g["matrix"]); cells = tetris_cells(rotated)
        for dr, dc in TETRIS_KICKS:
            if tetris_fits(g["board"], cells, g["row"] + dr, g["col"] + dc):
                g["matrix"] = rotated; g["row"] += dr; g["col"] += dc
                return

    def lock():
        for r, c in cur_cells(): g["board"][g["row"] + r][g["col"] + c] = 1
        cleared = tetris_clear_lines(g["board"])
        if cleared:
            g["score"] += TETRIS_LINE_POINTS[cleared] * g["level"]
            g["lines"] += cleared; g["level"] = g["lines"] // 10 + 1
        spawn()

    def draw():
        # Returns False when the terminal is too small to show the whole layout.
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, " TETRIS ", accent())
        gap = 4 if w >= 74 else 2
        total = 22 + gap + 22 + gap + 18
        if h < 24 or w < total + 2:
            center(win, max(0, h // 2 - 1), "Terminal is too small for Tetris", 6)
            center(win, h // 2 + 1, f"Need at least {total + 2}x24 │ q quit", 5)
            win.refresh(); return False
        top = (h - 22) // 2; left = (w - total) // 2
        sx = left; fx = sx + 22 + gap; nx = fx + 22 + gap

        # Stats (left)
        framed_box(win, top, sx, 5, 22, "Stats", accent())
        for row, (label, value) in ((1, ("Score", g["score"])), (3, ("Level", g["level"]))):
            safe_add(win, top + row, sx + 2, label, 1)
            safe_add(win, top + row, sx + 22 - 2 - len(str(value)), str(value), 1)

        # Playing field (center): the falling piece, its landing shadow and the Next piece use the second theme color,
        # settled blocks use the main theme color.
        framed_box(win, top, fx, 22, 22, "Tetris", accent())
        board = g["board"]; cells = cur_cells(); row0, col0 = g["row"], g["col"]
        active = set(); ghost = set()
        if not g["over"]:
            active = {(row0 + r, col0 + c) for r, c in cells}
            gr = tetris_ghost_row(board, cells, row0, col0)
            ghost = {(gr + r, col0 + c) for r, c in cells} - active
        for r in range(TETRIS_H):
            for c in range(TETRIS_W):
                y = top + 1 + r; x = fx + 1 + c * 2
                if (r, c) in active: safe_add(win, y, x, "██", 13)
                elif (r, c) in ghost: safe_add(win, y, x, "▒▒", 13)
                elif board[r][c]: safe_add(win, y, x, "██", accent())
                else: safe_add(win, y, x, "· ", 1)
        if g["over"]:
            framed_box(win, top + 8, fx + 2, 5, 18, "", 6)
            for yy in range(top + 9, top + 12): safe_add(win, yy, fx + 3, " " * 16, 1)
            safe_add(win, top + 9, fx + 3 + (16 - 9) // 2, "GAME OVER", 6)
            safe_add(win, top + 11, fx + 3 + (16 - 13) // 2, "Enter: restart", 1)

        # Next (right, top)
        framed_box(win, top, nx, 6, 18, "Next", accent())
        nxt = tetris_cells(tetris_matrix(g["next"]))
        min_r = min(r for r, _ in nxt); max_r = max(r for r, _ in nxt)
        min_c = min(c for _, c in nxt); max_c = max(c for _, c in nxt)
        ox = nx + 1 + (16 - (max_c - min_c + 1) * 2) // 2; oy = top + 1 + (4 - (max_r - min_r + 1)) // 2
        for r, c in nxt: safe_add(win, oy + r - min_r, ox + (c - min_c) * 2, "██", 13)

        # Help (right, under Next)
        framed_box(win, top + 9, nx, 10, 18, "Help", accent())
        for i, (label, keys) in enumerate(TETRIS_HELP):
            safe_add(win, top + 11 + i, nx + 2, f"{label:<8}{keys}", 1)
        win.refresh(); return True

    new_game(); next_drop = time.monotonic() + tetris_delay(1)
    while True:
        fits = draw()
        now = time.monotonic()
        playing = fits and not g["over"]
        if not playing:
            next_drop = now + tetris_delay(g["level"])          # the game is frozen while it is over or the window is too small
        elif now >= next_drop:
            if not try_move(1, 0): lock()
            next_drop = now + tetris_delay(g["level"])
            continue
        win.timeout(max(10, int((next_drop - now) * 1000)) if playing else 200)
        try: key = win.getch()
        finally: win.timeout(-1)
        # Falling speed depends only on this timer, so key presses never speed the piece up.
        kc = chr(key).lower() if 32 <= key < 127 else ""
        if kc == "q" or key == 27: return
        if key in (10, 13, curses.KEY_ENTER):
            new_game(); next_drop = time.monotonic() + tetris_delay(1); continue
        if not playing: continue
        if key == curses.KEY_LEFT or kc == "h": try_move(0, -1)
        elif key == curses.KEY_RIGHT or kc == "l": try_move(0, 1)
        elif key == curses.KEY_UP or kc == "k": try_rotate()
        elif key == curses.KEY_DOWN or kc == "j":
            if try_move(1, 0): g["score"] += 1
            else: lock()
            next_drop = time.monotonic() + tetris_delay(g["level"])
        elif kc == " ":
            dropped = 0
            while try_move(1, 0): dropped += 1
            g["score"] += 2 * dropped; lock()
            next_drop = time.monotonic() + tetris_delay(g["level"])


def local_ip():
    # Address used for outgoing traffic. A UDP "connect" sends nothing and needs no DNS.
    for target in (("8.8.8.8",80),("10.255.255.255",1)):
        try:
            with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as sock:
                sock.settimeout(0.3); sock.connect(target); return sock.getsockname()[0]
        except Exception: continue
    return "Unavailable"


def net_valid_host(value):
    return bool(re.fullmatch(r"[A-Za-z0-9._:\-\[\]]{1,253}", value)) and not value.startswith("-")


def net_ask(win, label, default=""):
    # Asks for a host name / address. Returns None if cancelled or invalid.
    tail = f" (blank = {default})" if default else ""
    value = prompt(win, f"{label}{tail}: ").strip()
    if PROMPT_CANCELLED: return None
    value = value or default
    if not value: return None
    try: value = value.encode("idna").decode("ascii")
    except UnicodeError: pass
    if not net_valid_host(value):
        message_screen(win, ["Invalid host name or address"], 6, "NETWORK"); return None
    return value


def default_gateway():
    try:
        for line in Path("/proc/net/route").read_text().splitlines()[1:]:
            fields = line.split()
            if len(fields) > 2 and fields[1] == "00000000" and int(fields[3], 16) & 2:
                return socket.inet_ntoa(struct.pack("<L", int(fields[2], 16)))
    except Exception:
        pass
    return None


def dns_servers():
    try:
        return [line.split()[1] for line in Path("/etc/resolv.conf").read_text().splitlines() if line.startswith("nameserver") and len(line.split()) > 1]
    except Exception:
        return []


def net_interfaces():
    # [{name, up, mac, mtu, speed, addrs:[...]}] – psutil if installed, otherwise /sys and `ip`.
    rows = []
    if psutil:
        try:
            stats = psutil.net_if_stats()
            for name, addrs in psutil.net_if_addrs().items():
                info = {"name": name, "up": bool(stats[name].isup) if name in stats else False, "mac": "", "mtu": stats[name].mtu if name in stats else 0,
                        "speed": stats[name].speed if name in stats else 0, "addrs": []}
                for a in addrs:
                    if a.family == socket.AF_INET: info["addrs"].append(f"IPv4  {a.address}" + (f" / {a.netmask}" if a.netmask else ""))
                    elif a.family == socket.AF_INET6: info["addrs"].append(f"IPv6  {a.address.split('%')[0]}")
                    elif a.family == getattr(psutil, "AF_LINK", -1): info["mac"] = a.address
                rows.append(info)
            return rows
        except Exception:
            rows = []
    try:
        for path in sorted(Path("/sys/class/net").iterdir()):
            def read(name):
                try: return (path / name).read_text().strip()
                except Exception: return ""
            rows.append({"name": path.name, "up": read("operstate") in ("up", "unknown"),
                         "mac": read("address"), "mtu": int(read("mtu") or 0), "speed": 0, "addrs": []})
        if shutil.which("ip"):
            output = subprocess.run(["ip", "-o", "addr"], capture_output=True, text=True, timeout=3).stdout
            for line in output.splitlines():
                bits = line.split()
                if len(bits) >= 4:
                    for row in rows:
                        if row["name"] == bits[1]: row["addrs"].append(("IPv4  " if bits[2] == "inet" else "IPv6  ") + bits[3])
    except Exception:
        pass
    return rows


def net_overview_lines():
    link = "Ethernet" if ethernet_connected() else ("Wi-Fi" if wifi_level() > 0 else "no link")
    try: host = socket.gethostname()
    except Exception: host = "Unknown"
    lines = [f"Hostname       : {host}", f"Local IP       : {local_ip()}", f"Default gateway: {default_gateway() or 'n/a'}",
             f"DNS servers    : {', '.join(dns_servers()) or 'n/a'}", f"Connection     : {link}",
             f"Download rate  : {format_speed(net_speed()).strip()}", "", "INTERFACES"]
    for info in net_interfaces():
        extra = (f" │ {info['speed']} Mbit/s" if info["speed"] else "") + (f" │ MTU {info['mtu']}" if info["mtu"] else "")
        lines.append(f"{info['name']:<14} {'UP' if info['up'] else 'DOWN'}{extra}")
        if info["mac"]: lines.append(f"   MAC   {info['mac']}")
        lines += [f"   {a}" for a in info["addrs"]]
    return lines


def net_traffic_lines():
    def human(n):
        for unit in ("B", "KiB", "MiB", "GiB", "TiB"):
            if n < 1024 or unit == "TiB": return f"{n:.1f} {unit}" if unit != "B" else f"{int(n)} B"
            n /= 1024
    lines = [f"{'INTERFACE':<14} {'RECEIVED':>12} {'SENT':>12} {'RX err/drop':>12} {'TX err/drop':>12}"]
    try:
        for line in Path("/proc/net/dev").read_text().splitlines()[2:]:
            name, _, data = line.partition(":"); f = data.split()
            if len(f) < 16: continue
            lines.append(f"{name.strip():<14} {human(int(f[0])):>12} {human(int(f[8])):>12} {f'{f[2]}/{f[3]}':>12} {f'{f[10]}/{f[11]}':>12}")
    except Exception as error:
        lines.append(f"Cannot read /proc/net/dev: {error}")
    lines += ["", f"Current download rate: {format_speed(net_speed()).strip()}", "(totals since the system started)"]
    return lines


def net_dns_lines(host):
    started = time.monotonic()
    info = socket.getaddrinfo(host, None, proto=socket.IPPROTO_TCP)
    elapsed = (time.monotonic() - started) * 1000
    seen = []; lines = [f"Host: {host}", f"Resolved in {elapsed:.0f} ms", ""]
    for family, _, _, canon, sockaddr in info:
        address = sockaddr[0]
        if address in seen: continue
        seen.append(address); lines.append(f"{'IPv6' if family == socket.AF_INET6 else 'IPv4'}  {address}")
    try:
        name = socket.gethostbyaddr(seen[0])[0]; lines += ["", f"Reverse lookup of {seen[0]}: {name}"]
    except Exception:
        lines += ["", f"Reverse lookup of {seen[0]}: no name"]
    return lines


def net_port_lines(host, ports):
    lines = [f"Host: {host}", ""]
    for port in ports:
        started = time.monotonic()
        try:
            with socket.create_connection((host, port), timeout=3): state = f"OPEN        ({(time.monotonic() - started) * 1000:.0f} ms)"
        except ConnectionRefusedError: state = "CLOSED      (connection refused)"
        except (socket.timeout, TimeoutError): state = "FILTERED    (no answer in 3 s)"
        except socket.gaierror: state = "ERROR       (cannot resolve host)"
        except OSError as error: state = f"ERROR       ({error.strerror or error})"
        lines.append(f"Port {port:<6} {state}")
    return lines


def net_http_lines(url):
    url = normalize_url(url); started = time.monotonic()
    request = urllib.request.Request(url, headers={"User-Agent": FIND_UA})
    try:
        response = urllib.request.urlopen(request, timeout=8); status, reason = response.status, response.reason
    except urllib.error.HTTPError as error:
        response = error; status, reason = error.code, error.reason
    elapsed = (time.monotonic() - started) * 1000
    headers = response.headers
    lines = [f"URL        : {url}", f"Final URL  : {response.geturl()}", f"Status     : {status} {reason}", f"Time       : {elapsed:.0f} ms (until the answer)",
             f"Server     : {headers.get('Server', 'n/a')}", f"Content    : {headers.get('Content-Type', 'n/a')}",
             f"Length     : {headers.get('Content-Length', 'n/a')}", f"Encoding   : {headers.get('Content-Encoding', 'none')}"]
    try: response.close()
    except Exception: pass
    return lines


def net_public_ip_lines():
    problems = []
    for url in ("https://api.ipify.org", "https://ifconfig.me/ip", "https://icanhazip.com"):
        try:
            value = http_get(url, timeout=6, limit=200)["body"].decode("ascii", "ignore").strip()
            ipaddress.ip_address(value)
            return [f"Public IP address: {value}", f"(answered by {urllib.parse.urlsplit(url).hostname})"]
        except Exception as error:
            problems.append(f"{urllib.parse.urlsplit(url).hostname}: {explain_error(error)}")
    raise RuntimeError("Cannot detect the public address. " + "; ".join(problems))


def net_speedtest_lines(duration=6.0):
    request = urllib.request.Request("https://speed.cloudflare.com/__down?bytes=50000000", headers={"User-Agent": FIND_UA})
    started = time.monotonic(); first = None; total = 0
    with urllib.request.urlopen(request, timeout=8) as response:
        while True:
            chunk = response.read(65536); now = time.monotonic()
            if chunk and first is None: first = now - started
            if not chunk: break
            total += len(chunk)
            if now - started >= duration: break
    elapsed = max(1e-6, time.monotonic() - started)
    return ["DOWNLOAD SPEED TEST (speed.cloudflare.com)", "",
            f"Downloaded : {total / 1024 ** 2:.1f} MiB in {elapsed:.1f} s", f"Speed      : {total * 8 / elapsed / 1e6:.1f} Mbit/s  ({total / elapsed / 1024 ** 2:.2f} MiB/s)",
            f"First byte : {(first or 0) * 1000:.0f} ms"]


def net_connectivity_lines():
    lines = []; passed = 0
    def check(label, func):
        nonlocal passed
        started = time.monotonic()
        try:
            detail = func(); ok = True; passed += 1
        except Exception as error:
            detail = explain_error(error); ok = False
        lines.append(f"{'PASS' if ok else 'FAIL'}  {label:<34} {(time.monotonic() - started) * 1000:6.0f} ms   {detail}")
    gateway = default_gateway()
    lines.append(f"Default gateway: {gateway or 'none (no route out)'}")
    lines.append("")
    check("DNS lookup (example.com)", lambda: socket.getaddrinfo("example.com", 443)[0][4][0])
    def tcp(host, port):
        with socket.create_connection((host, port), timeout=4): return f"{host}:{port} reachable"
    check("TCP connection 1.1.1.1:443", lambda: tcp("1.1.1.1", 443))
    check("TCP connection 8.8.8.8:53", lambda: tcp("8.8.8.8", 53))
    def web():
        response = http_get("http://connectivitycheck.gstatic.com/generate_204", timeout=5, limit=100)
        if response["status"] not in (200, 204): raise RuntimeError(f"unexpected status {response['status']}")
        return f"HTTP {response['status']}"
    check("HTTP request (connectivitycheck)", web)
    lines += ["", f"Result: {passed}/4 checks passed — " + ("internet is working" if passed == 4 else "internet is working partly" if passed else "no internet access")]
    return lines


def wrap_report(lines, width):
    # Long report lines are wrapped (text_viewer would cut them at the screen edge).
    out = []
    for line in lines:
        if len(line) <= width: out.append(line)
        else: out += textwrap.wrap(line, width, subsequent_indent="    ", break_long_words=True) or [line[:width]]
    return out


def net_finish(win, title, status, value):
    if status == "cancel": return
    lines = [f"Error: {explain_error(value)}"] if status == "error" else value
    width = max(30, win.getmaxyx()[1] - 4)
    text_viewer(win, title, "\n".join(wrap_report(lines, width)))


def run_live(win, title, argv, confirm=True):
    # Runs a program and shows its output inside VTOS as it arrives (no switching to the raw terminal).
    if confirm and SETTINGS.get("confirm_external", True):
        if prompt(win, f"Run {argv[0]}? y/N: ").strip().lower() != "y": return
    if shutil.which(argv[0]) is None:
        message_screen(win, [f"'{argv[0]}' is not installed", "Install it with your package manager (for example: sudo apt install " + argv[0] + ")"], 6, title); return
    state = {"lines": [], "done": False, "rc": None, "proc": None}

    def reader():
        try:
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=child_env(), text=True, errors="replace", bufsize=1)
            state["proc"] = proc
            for line in proc.stdout: state["lines"].append(line.rstrip("\r\n"))
            proc.wait(); state["rc"] = proc.returncode
        except Exception as error:
            state["lines"].append(f"Error: {error}")
        finally:
            state["done"] = True

    threading.Thread(target=reader, daemon=True).start()
    offset = 0; follow = True; busy = IdleBusy(); busy.begin()      # no automatic sleep / lock while the program runs
    try:
        while True:
            win.erase(); h, w = win.getmaxyx()
            safe_add(win, 0, 2, f" {title} ", accent())
            safe_add(win, 1, 2, ("$ " + " ".join(argv))[:max(10, w - 4)], 5)
            lines = list(state["lines"]); visible = max(1, h - 6 + hg(1)); max_offset = max(0, len(lines) - visible)
            if follow: offset = max_offset
            offset = max(0, min(offset, max_offset))
            for i, line in enumerate(lines[offset:offset + visible]): safe_add(win, 3 + i, 2, line.expandtabs(4)[:max(10, w - 4)], 1)
            draw_scrollbar(win, 3, visible, offset, visible, len(lines))
            if state["done"]: busy.end()
            if state["done"]: safe_add(win, h - 3 + hg(1), 2, f"Finished (exit code {state['rc']})" if state["rc"] is not None else "Finished", 4 if state["rc"] == 0 else 6)
            else: safe_add(win, h - 3 + hg(1), 2, "Running…" + ("" if SETTINGS.get("hide_hints", False) else " q / ESC stops"), 5)
            hint_add(win, h - 2, 2, "↑↓ scroll │ PgUp/PgDn │ q / ESC close", 5)
            win.refresh(); win.timeout(150)
            try: key = win.getch()
            finally: win.timeout(-1)
            if key in (ord("q"), 27): return
            elif key in (curses.KEY_UP, ord("k")): follow = False; offset = max(0, offset - 1)
            elif key in (curses.KEY_DOWN, ord("j")):
                offset = min(max_offset, offset + 1); follow = offset >= max_offset
            elif key == curses.KEY_PPAGE: follow = False; offset = max(0, offset - visible)
            elif key == curses.KEY_NPAGE:
                offset = min(max_offset, offset + visible); follow = offset >= max_offset
    finally:
        busy.end()
        proc = state["proc"]
        if proc is not None and proc.poll() is None:
            try: proc.terminate()
            except Exception: pass


def net_do_overview(win):
    status, value = run_task(win, "Reading network state", net_overview_lines)
    net_finish(win, "NETWORK OVERVIEW", status, value)

def net_do_nmtui(win):
    if shutil.which("nmtui") is None:
        message_screen(win, ["'nmtui' is not installed", "Install NetworkManager (sudo apt install network-manager)"], 6, "NETWORK"); return
    run_external(win, "nmtui")            # interactive: needs the real terminal
    net_do_overview(win)                  # …and the result is shown inside VTOS right after it

def net_do_ping_google(win): run_live(win, "PING GOOGLE", ["ping", "-c", "4", "google.com"])

def net_do_ping(win):
    host = net_ask(win, "Host to ping", "google.com")
    if host: run_live(win, f"PING {host}", ["ping", "-c", "4", host])

def net_do_traceroute(win):
    host = net_ask(win, "Trace route to", "google.com")
    if not host: return
    if shutil.which("traceroute"): run_live(win, f"TRACEROUTE {host}", ["traceroute", "-m", "20", host])
    else: run_live(win, f"TRACEPATH {host}", ["tracepath", host])

def net_do_dns(win):
    host = net_ask(win, "Host to resolve", "example.com")
    if not host: return
    status, value = run_task(win, f"Resolving {host}", lambda: net_dns_lines(host))
    net_finish(win, "DNS LOOKUP", status, value)

def net_do_ports(win):
    host = net_ask(win, "Host to check", "localhost")
    if not host: return
    text = prompt(win, "Ports, e.g. 22,80,443 (blank = 22,53,80,443): ").strip()
    if PROMPT_CANCELLED: return
    try:
        ports = [int(p) for p in re.split(r"[,\s]+", text) if p] if text else [22, 53, 80, 443]
        if not ports or len(ports) > 30 or any(not 1 <= p <= 65535 for p in ports): raise ValueError
    except ValueError:
        message_screen(win, ["Ports must be numbers 1-65535 (up to 30)"], 6, "NETWORK"); return
    status, value = run_task(win, f"Checking {host}", lambda: net_port_lines(host, ports))
    net_finish(win, "PORT CHECK", status, value)

def net_do_http(win):
    text = prompt(win, "Address to check (blank = https://example.com): ").strip()
    if PROMPT_CANCELLED: return
    try: url = normalize_url(text or "https://example.com")
    except ValueError as error:
        message_screen(win, [str(error)], 6, "NETWORK"); return
    status, value = run_task(win, "Requesting " + url[:50], lambda: net_http_lines(url))
    net_finish(win, "HTTP CHECK", status, value)

def net_do_ip(win): run_live(win, "IP ADDRESSES", ["ip", "addr"])

def net_do_route(win): run_live(win, "ROUTING TABLE", ["ip", "route"])

def net_do_connections(win):
    if shutil.which("ss"): run_live(win, "ACTIVE CONNECTIONS", ["ss", "-tun"], confirm=False)
    else: message_screen(win, ["'ss' is not installed (package iproute2)"], 6, "NETWORK")

def net_do_traffic(win):
    status, value = run_task(win, "Reading traffic counters", net_traffic_lines)
    net_finish(win, "TRAFFIC STATISTICS", status, value)

def net_do_public_ip(win):
    status, value = run_task(win, "Asking an external service", net_public_ip_lines)
    net_finish(win, "PUBLIC IP", status, value)

def net_do_speedtest(win):
    status, value = run_task(win, "Measuring download speed (about 6 s)", net_speedtest_lines)
    net_finish(win, "SPEED TEST", status, value)

def net_do_connectivity(win):
    status, value = run_task(win, "Testing the internet connection", net_connectivity_lines)
    net_finish(win, "INTERNET CONNECTIVITY TEST", status, value)


class WifiProblem(RuntimeError):
    # Why no networks could be listed (2.3). fix: "service" / "radio" / "rfkill" / "unmanaged" = VTOS can try to repair it,
    # None = the user has to act (the details tell how).
    def __init__(self, message, fix=None, details=(), device=""):
        super().__init__(message); self.fix = fix; self.details = list(details); self.device = device


def nmcli_plain(args, timeout=6):
    # nmcli with English messages and plain ASCII output. Used for state checks only: network names keep the user's own language.
    env = child_env(); env["LC_ALL"] = "C"; env["LANG"] = "C"; env.pop("LANGUAGE", None)
    return subprocess.run(["nmcli"] + list(args), capture_output=True, text=True, timeout=timeout, env=env, errors="replace")


def nmcli_split(line):
    # One line of `nmcli -t` output: fields are separated by ":", a ":" or "\" inside a field is escaped with "\".
    fields = []; current = []; i = 0
    while i < len(line):
        ch = line[i]
        if ch == "\\" and i + 1 < len(line): current.append(line[i + 1]); i += 2; continue
        if ch == ":": fields.append("".join(current)); current = []
        else: current.append(ch)
        i += 1
    fields.append("".join(current))
    return fields


def rfkill_wifi_state(root="/sys/class/rfkill"):
    # (soft blocked, hard blocked, found) for the Wi-Fi radios, read from sysfs (works without the rfkill program).
    soft = hard = found = False
    try:
        for path in Path(root).glob("rfkill*"):
            try:
                if (path / "type").read_text().strip() != "wlan": continue
                found = True
                soft = soft or (path / "soft").read_text().strip() == "1"
                hard = hard or (path / "hard").read_text().strip() == "1"
            except OSError:
                continue
    except OSError:
        pass
    return soft, hard, found


def wifi_hardware_present(root="/sys/class/net"):
    # True if the kernel has a wireless interface at all.
    try:
        return any((p / "wireless").exists() or (p / "phy80211").exists() for p in Path(root).iterdir())
    except OSError:
        return False


def wifi_device_states():
    # [(device, state)] of the Wi-Fi adapters NetworkManager knows about (state: connected, disconnected, unavailable, unmanaged ...).
    rows = []
    for line in nmcli_plain(["-t", "-f", "DEVICE,TYPE,STATE", "dev"]).stdout.splitlines():
        parts = nmcli_split(line)
        if len(parts) >= 3 and parts[1] == "wifi": rows.append((parts[0], parts[2]))
    return rows


def wifi_state_unusable(state):
    return state.startswith(("unmanaged", "unavailable"))


def wifi_list_cached():
    # The networks NetworkManager currently knows (no new scan is requested here). Hidden networks have no name and are skipped.
    base = ["nmcli", "-t", "-f", "IN-USE,SSID,SIGNAL,SECURITY", "dev", "wifi", "list"]
    result = subprocess.run(base + ["--rescan", "no"], capture_output=True, text=True, timeout=15, env=child_env(), errors="replace")
    if result.returncode != 0 and "rescan" in (result.stderr + result.stdout).lower():      # an old nmcli without --rescan
        result = subprocess.run(base, capture_output=True, text=True, timeout=15, env=child_env(), errors="replace")
    if result.returncode != 0: raise RuntimeError(result.stderr.strip() or result.stdout.strip() or "nmcli could not list Wi-Fi networks")
    networks = {}
    for line in result.stdout.splitlines():
        parts = nmcli_split(line)
        if len(parts) < 4 or not parts[1].strip(): continue
        try: signal_value = int(parts[2])
        except ValueError: signal_value = 0
        entry = {"ssid": parts[1], "signal": signal_value, "security": parts[3].strip(), "in_use": parts[0].strip() == "*"}
        old = networks.get(entry["ssid"])
        if old is None or entry["in_use"] or (not old["in_use"] and entry["signal"] > old["signal"]): networks[entry["ssid"]] = entry
    return sorted(networks.values(), key=lambda n: (not n["in_use"], -n["signal"], n["ssid"].lower()))


def wifi_rescan_request():
    # Asks the adapter for a new scan. It may be refused when the last scan was just now: then the list is current anyway.
    try: nmcli_plain(["dev", "wifi", "rescan"], timeout=10)
    except Exception: pass


def wifi_scan(force=False):
    # Visible Wi-Fi networks through NetworkManager (nmcli): the connected one first, then by signal. (2.3) When nothing can be listed the
    # reason is found out and raised as WifiProblem (service stopped, Wi-Fi switched off, rfkill, adapter not managed or missing, nothing in
    # range), so the user sees what is wrong instead of an empty list. force=True always asks for a fresh scan and waits for it.
    if shutil.which("nmcli") is None:
        raise WifiProblem("'nmcli' is not installed", details=["Wi-Fi control needs NetworkManager.", "Install it: sudo apt install network-manager"])
    general = nmcli_plain(["-t", "-f", "RUNNING", "general"])
    if general.returncode != 0 or general.stdout.strip().lower() != "running":
        raise WifiProblem("NetworkManager is not running", fix="service", details=["Wi-Fi control needs the NetworkManager service.", "VTOS can start it for you (sudo systemctl restart NetworkManager)."])
    if nmcli_plain(["radio", "wifi"]).stdout.strip().lower() == "disabled":
        raise WifiProblem("Wi-Fi is switched off", fix="radio", details=["The Wi-Fi radio is turned off in NetworkManager.", "VTOS can turn it on (nmcli radio wifi on)."])
    soft, hard, _ = rfkill_wifi_state()
    if hard:
        raise WifiProblem("Wi-Fi is switched off by a hardware switch", details=["Use the Wi-Fi key or the slider on the side of the computer (often Fn + an antenna key).", "Then press r to scan again."])
    if soft:
        raise WifiProblem("Wi-Fi is blocked (rfkill)", fix="rfkill", details=["The wireless radio is blocked by software.", "VTOS can unblock it (rfkill unblock wifi)."])
    devices = wifi_device_states()
    if not devices:
        if wifi_hardware_present():
            raise WifiProblem("NetworkManager does not see the Wi-Fi adapter", fix="service", details=["The kernel has a wireless interface, but NetworkManager lists none.", "Restarting NetworkManager often helps (VTOS can do it)."])
        raise WifiProblem("No Wi-Fi adapter found", details=["The computer has no Wi-Fi adapter, or its driver / firmware is missing.",
                          "Check with:  lspci | grep -i network   or   lsusb   and   dmesg | grep -i firmware",
                          "On Debian install the firmware package of the chip (firmware-iwlwifi, firmware-realtek, firmware-atheros ...)."])
    if all(wifi_state_unusable(state) for _, state in devices):
        device, state = devices[0]
        if state.startswith("unmanaged"):
            raise WifiProblem(f"NetworkManager does not manage {device}", fix="unmanaged", device=device,
                              details=["The adapter is configured elsewhere (for example in /etc/network/interfaces), so NetworkManager ignores it.",
                                       "VTOS can hand it over (nmcli device set " + device + " managed yes)."])
        raise WifiProblem(f"The Wi-Fi adapter {device} is not ready", details=["It reports: " + state, "Wait a few seconds and scan again. If it stays like this, the driver or the firmware is the problem (dmesg | tail)."])
    if not force:
        cached = wifi_list_cached()
        if cached:
            threading.Thread(target=wifi_rescan_request, daemon=True).start()       # a fresh scan for the next time
            return cached
    wifi_rescan_request()
    time.sleep(2.5)                                                                  # a scan takes a few seconds
    deadline = time.monotonic() + 10.0
    while True:
        found = wifi_list_cached()
        if found: return found
        if time.monotonic() >= deadline: break
        time.sleep(1.5)
    raise WifiProblem("No Wi-Fi networks found", details=["The adapter is on and scanning, but no network was received.",
                      "Move closer to the router and check that it is on. Hidden networks are not listed.",
                      "Some adapters need a few more seconds after Wi-Fi is switched on: press r to scan again."])


def wifi_try(argv, timeout=15):
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=timeout, env=child_env(), errors="replace").returncode == 0
    except Exception:
        return False


def wifi_wait_ready(seconds=8.0):
    # After a repair NetworkManager needs a moment before the adapter is usable.
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        try:
            if any(not wifi_state_unusable(state) for _, state in wifi_device_states()): return True
        except Exception:
            pass
        time.sleep(0.7)
    return False


def wifi_fix(win, problem):
    # Tries the repair without sudo first, then (after the usual confirmation of external commands) with sudo.
    plain = {"radio": [["nmcli", "radio", "wifi", "on"]], "rfkill": [["rfkill", "unblock", "wifi"]],
             "unmanaged": [["nmcli", "device", "set", problem.device, "managed", "yes"]] if problem.device else [], "service": []}
    sudo = {"radio": "sudo nmcli radio wifi on", "rfkill": "sudo rfkill unblock wifi", "service": "sudo systemctl restart NetworkManager",
            "unmanaged": "sudo nmcli device set " + shlex_quote(problem.device) + " managed yes"}.get(problem.fix)
    done = False
    for argv in plain.get(problem.fix, []):
        if shutil.which(argv[0]) and wifi_try(argv): done = True
    if not done and sudo: run_external(win, sudo)
    run_task(win, "Waiting for the Wi-Fi adapter", wifi_wait_ready)


def wifi_problem_screen(win, problem):
    # Explains why no networks were found. Returns "retry" (scan again, also after a repair) or None (back).
    while True:
        win.erase(); h, w = win.getmaxyx(); safe_add(win, 0, 2, " WI-FI ", accent())
        row = 2
        for part in textwrap.wrap(str(problem), max(10, w - 6)): safe_add(win, row, 2, part, 6); row += 1
        row += 1
        for line in problem.details:
            for part in textwrap.wrap(line, max(10, w - 8)) or [""]:
                if row < h - 4: safe_add(win, row, 4, part, 1)
                row += 1
        options = ["f  fix it now"] if problem.fix else []
        options += ["r  scan again", "q  back"]
        for i, text in enumerate(options): safe_add(win, h - 2 - len(options) + i, 2, text, accent())      # the actions of this screen: always shown
        win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return None
        if key == ord("r"): return "retry"
        if key == ord("f") and problem.fix:
            wifi_fix(win, problem); return "retry"


WIFI_ARGV_NEEDED = "\x00argv"      # wifi_connect result text: nmcli cannot take the password from stdin

def wifi_connect(ssid, password, allow_argv=False):
    # Connects to a network. The password is passed through stdin (not on the command line, where other users could see it).
    # Only if this nmcli cannot read it from stdin AND the caller allowed it (the user said yes) is it put on the command line.
    # Blank password: nmcli uses the password it saved earlier (or none for an open network).
    if ssid.startswith("-"): return False, "A network name starting with '-' is not supported (nmcli could read it as an option)"
    command = ["nmcli", "dev", "wifi", "connect", ssid]
    if password:
        result = subprocess.run(["nmcli", "--ask", "dev", "wifi", "connect", ssid], input=password + "\n", capture_output=True,
                                text=True, timeout=60, env=child_env())
        if result.returncode != 0 and "ecret" in (result.stderr + result.stdout):
            if not allow_argv: return False, WIFI_ARGV_NEEDED
            result = subprocess.run(command + ["password", password], capture_output=True, text=True, timeout=60, env=child_env())
    else:
        result = subprocess.run(command, capture_output=True, text=True, timeout=60, env=child_env())
    message = " ".join((result.stdout + " " + result.stderr).split())
    return result.returncode == 0, message[:200]


def wifi_bars(signal_value):
    return "▂▄▆█"[:max(1, min(4, (signal_value + 24) // 25))].ljust(4)


def net_do_wifi(win):
    ethernet = ethernet_connected() or ethernet_connected_external()
    selected = 0; force = False
    while True:
        status, value = run_task(win, "Scanning Wi-Fi networks", lambda f=force: wifi_scan(f)); force = False
        if status == "cancel": return
        if status == "error":
            if isinstance(value, WifiProblem):                  # 2.3: the reason is shown, with a repair where VTOS can do one
                if wifi_problem_screen(win, value) == "retry": force = True; continue
                return
            message_screen(win, ["Cannot list Wi-Fi networks", explain_error(value)[:200]], 6, "WI-FI"); return
        if not value:
            if wifi_problem_screen(win, WifiProblem("No Wi-Fi networks found", details=["Press r to scan again."])) == "retry": force = True; continue
            return
        while True:
            labels = [f"{'●' if n['in_use'] else ' '} {n['ssid'][:30]:<30} {wifi_bars(n['signal'])} {n['signal']:>3}%  {n['security'] if n['security'] not in ('', '--') else 'open'}" for n in value]
            if ethernet:
                subtitle = "Ethernet is connected: connecting to Wi-Fi is disabled (the list is for viewing only)"; subtitle_color = 5
            else:
                subtitle = "● marks the network you are connected to"; subtitle_color = 1
            picked = pick_from_list(win, "WI-FI NETWORKS", labels, hint="↑↓ select │ ENTER connect │ r rescan │ q back",
                                    subtitle=subtitle, subtitle_color=subtitle_color, extra=(ord("r"),), selected=selected)
            if picked is None: return
            selected = picked[-1]
            if picked[0] == "key": force = True; break            # rescan: a fresh scan is requested and waited for
            network = value[selected]
            if ethernet:
                message_screen(win, ["Wi-Fi connection is disabled while Ethernet is connected", "Unplug the cable to connect to Wi-Fi."], 5, "WI-FI"); continue
            if network["in_use"]:
                message_screen(win, [f"Already connected to {network['ssid']}"], 4, "WI-FI"); continue
            password = ""
            if network["security"] not in ("", "--"):
                password = prompt_secret(win, f"Password for {network['ssid']} (blank = saved password, Esc cancels):")
                if password is None: continue
            allow_argv = False
            while True:
                status, result = run_task(win, f"Connecting to {network['ssid']}"[:60], lambda n=network, p=password, a=allow_argv: wifi_connect(n["ssid"], p, a))
                if status == "ok" and not allow_argv and not result[0] and result[1] == WIFI_ARGV_NEEDED:
                    if prompt(win, "Send the password on the command line (visible in ps)? y/N: ").strip().lower() == "y": allow_argv = True; continue
                    message_screen(win, ["Connection cancelled", "The password was not sent"], 5, "WI-FI"); status = "cancel"
                break
            if status == "cancel": continue
            if status == "error":
                message_screen(win, ["Connection failed", explain_error(result)[:200]], 6, "WI-FI"); continue
            ok, text = result
            message_screen(win, [("Connected to " + network["ssid"]) if ok else "Connection failed", text or ("Done" if ok else "Check the password and try again")],
                           4 if ok else 6, "WI-FI")
            if ok: break                                 # rescan: the list shows the new connection


NETWORK_OPTIONS = [
    ("Network overview (interfaces, gateway, DNS)", net_do_overview),
    ("Wi-Fi networks (choose and connect)", net_do_wifi),
    ("Network configuration (nmtui)", net_do_nmtui),
    ("Internet connectivity test", net_do_connectivity),
    ("Ping Google", net_do_ping_google),
    ("Ping host…", net_do_ping),
    ("Traceroute…", net_do_traceroute),
    ("DNS lookup…", net_do_dns),
    ("Port check…", net_do_ports),
    ("HTTP check…", net_do_http),
    ("Show IP addresses", net_do_ip),
    ("Routing table", net_do_route),
    ("Active connections", net_do_connections),
    ("Traffic statistics", net_do_traffic),
    ("Public IP address", net_do_public_ip),
    ("Download speed test", net_do_speedtest),
]


def network_app(win):
    try: win.keypad(True)
    except Exception: pass
    selected = 0; offset = 0; host, ip, checked = "Unknown", "Unavailable", None
    while True:
        win.erase(); h, w = win.getmaxyx(); safe_add(win, 0, 2, " NETWORK ", accent())
        if checked is None or time.monotonic() - checked > 10:   # not on every redraw
            try: host = socket.gethostname()
            except Exception: host = "Unknown"
            ip = local_ip(); checked = time.monotonic()
        link = {"ETHERNET": "Ethernet", "ONLINE": "Online (type unknown)"}.get(link_text(), "no link" if "✕" in link_text() else "Wi-Fi")
        safe_add(win, 2, 3, f"Hostname: {host}", 4); safe_add(win, 3, 3, f"Local IP: {ip}", 3)
        safe_add(win, 4, 3, f"Link:     {link}", 1)
        visible = max(1, h - 9 + hg(2))
        if selected < offset: offset = selected
        if selected >= offset + visible: offset = selected - visible + 1
        for i, (name, _) in enumerate(NETWORK_OPTIONS[offset:offset + visible]): pointer_line(win, 6 + i, 3, name, i + offset == selected)
        draw_scrollbar(win, 6, visible, offset, visible, len(NETWORK_OPTIONS))
        hint_add(win, h - 2, 2, "↑↓/←→ select │ ENTER run (results open inside VTOS) │ q return", 5)
        status_bar(win); win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return
        if key in (curses.KEY_UP, curses.KEY_LEFT, ord("k")): selected = (selected - 1) % len(NETWORK_OPTIONS)
        elif key in (curses.KEY_DOWN, curses.KEY_RIGHT, ord("j")): selected = (selected + 1) % len(NETWORK_OPTIONS)
        elif key in (10, 13, curses.KEY_ENTER):
            NETWORK_OPTIONS[selected][1](win); checked = None
            win.erase()


_ALLOWED_OPERATORS = {
    ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
    ast.Div: operator.truediv, ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod, ast.Pow: operator.pow,
    ast.USub: operator.neg, ast.UAdd: operator.pos,
}

def _nearly_equal(left, right):
    # Floats are compared with a tiny tolerance, so 0.1+0.2 = 0.3 is True.
    if isinstance(left, float) or isinstance(right, float):
        return math.isclose(left, right, rel_tol=1e-9, abs_tol=1e-12)
    return left == right


def safe_calculate(expression):
    import math
    # "=" means "the two sides are equal" (a single "=" is turned into "==" for the parser).
    expression = re.sub(r"(?<![=!<>])=(?!=)", "==", expression)
    tree = ast.parse(expression, mode="eval")

    def evaluate(node):
        if isinstance(node, ast.Expression):
            return evaluate(node.body)

        if isinstance(node, ast.Constant) and isinstance(
                node.value, (int, float)):
            return node.value

        if isinstance(node, ast.Compare):
            # = > <  ->  True / False (chains like 1 < 2 < 3 work too)
            left = evaluate(node.left); verdict = True
            for op_node, comparator in zip(node.ops, node.comparators):
                right = evaluate(comparator)
                if isinstance(op_node, ast.Eq): ok = _nearly_equal(left, right)
                elif isinstance(op_node, ast.Gt): ok = left > right and not _nearly_equal(left, right)
                elif isinstance(op_node, ast.Lt): ok = left < right and not _nearly_equal(left, right)
                else: raise ValueError("Operator not allowed")
                verdict = verdict and ok; left = right
            return verdict

        if isinstance(node, ast.BinOp):
            op = _ALLOWED_OPERATORS.get(type(node.op))
            if not op:
                raise ValueError("Operator not allowed")
            left = evaluate(node.left)
            right = evaluate(node.right)
            if isinstance(node.op, ast.Pow):
                if abs(right) > 100:
                    raise ValueError("Power too large")
                # Bound the size of the result, not only the exponent (nested powers froze the app).
                if isinstance(left, int) and isinstance(right, int) and right > 0 and abs(left).bit_length() * right > 14000:
                    raise ValueError("Result too large")
            result = op(left, right)
            if isinstance(result, complex): raise ValueError("The result is not a real number")
            return result

        if isinstance(node, ast.UnaryOp):
            op = _ALLOWED_OPERATORS.get(type(node.op))
            if not op:
                raise ValueError("Operator not allowed")
            return op(evaluate(node.operand))

        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            funcs={"sqrt":math.sqrt,"sin":math.sin,"cos":math.cos,"tan":math.tan,
                   "asin":math.asin,"acos":math.acos,"atan":math.atan,"log":math.log,
                   "log10":math.log10,"ln":math.log,"abs":abs,"round":round,
                   "ceil":math.ceil,"floor":math.floor,"factorial":math.factorial}
            fn=funcs.get(node.func.id)
            if fn is None or node.keywords: raise ValueError("Function not allowed")
            args=[evaluate(a) for a in node.args]
            if node.func.id=="factorial" and (not args or args[0]<0 or int(args[0])!=args[0] or args[0]>100): raise ValueError("factorial expects integer 0..100")
            try: return fn(*args)
            except TypeError: raise ValueError(f"{node.func.id}() was given the wrong number of arguments")
            except OverflowError: raise ValueError("The number is too large")
            except ValueError as error:
                raise ValueError("The function is not defined for this number" if "math domain" in str(error) else str(error))
        if isinstance(node, ast.Name) and node.id in ("pi","e"):
            return math.pi if node.id=="pi" else math.e
        raise ValueError("Invalid expression")

    result = evaluate(tree)
    if isinstance(result, float) and (math.isinf(result) or math.isnan(result)): raise ValueError("The result is too large or not a number")
    return result


def calculator(win):
    history = []

    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " CALCULATOR ", accent())
        # The help is wrapped over several lines, so nothing is cut off in a narrow terminal.
        help_lines = textwrap.wrap("+ | - | * | / | // | % | ** | = | > | <   ||   sqrt | sin | cos | tan | asin | acos | atan | log | ln | abs | round | ceil | floor | factorial   ||   pi | e", max(20, w - 4))[:4]
        for i, line in enumerate(help_lines):
            safe_add(win, 2 + i, 2, line, 5)
        first_row = 3 + len(help_lines)

        for i, (item, item_color) in enumerate(history[-max(1, min(8, h - first_row - 5)):]):
            safe_add(win, first_row + i, 2, item, item_color)

        expression = prompt(win, "Expression (q to exit): ")

        if expression.lower() == "q" or PROMPT_CANCELLED:
            return

        if not expression.strip():
            continue

        try:
            result = safe_calculate(expression)
            if isinstance(result, bool): history.append((f"{expression}  -> {result}", 4 if result else 6))
            else: history.append((f"{expression} = {result}", 1))
        except Exception as e:
            history.append((f"{expression} → Error: {e}", 1))


# ─────────────────────────────────────────────
# Notes
# ─────────────────────────────────────────────

def notes_app(win):
    try: win.keypad(True)
    except Exception: pass
    offset=0; cache={}
    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " VTOS NOTES ", accent())

        try: stamp = (NOTES.stat().st_mtime_ns, NOTES.stat().st_size)
        except OSError: stamp = None
        if cache.get("stamp") != stamp or cache.get("width") != w:             # the file is read and wrapped only when it changed
            try: content = NOTES.read_text(errors="replace")
            except Exception: content = ""
            wrapped = []
            for raw in content.splitlines():
                wrapped += textwrap.wrap(raw.expandtabs(4), max(10, w - 4), drop_whitespace=False, replace_whitespace=False) or [""]
            cache.update(stamp=stamp, width=w, lines=wrapped)
        lines = cache["lines"]
        visible = max(1, h - 5 + hg(1))
        max_offset = max(0, len(lines) - visible)
        offset = max(0, min(offset, max_offset))

        for i, line in enumerate(lines[offset:offset + visible]):
            safe_add(win, 2 + i, 2, line[:w - 4], 1)

        if len(lines) > visible:
            safe_add(win, h - 3 + hg(1), 2, f"lines {offset + 1}-{min(len(lines), offset + visible)} of {len(lines)}", 4)

        hint_add(win, h - 2, 2,
                 "↑↓ scroll │ a Add line │ c Clear │ q / ESC Exit", 5)

        status_bar(win)

        win.refresh()
        key = timed_key(win)

        if key in (ord("q"), 27):
            return

        elif key == curses.KEY_UP: offset = max(0, offset - 1)
        elif key == curses.KEY_DOWN: offset = min(max_offset, offset + 1)
        elif key == curses.KEY_PPAGE: offset = max(0, offset - visible)
        elif key == curses.KEY_NPAGE: offset = min(max_offset, offset + visible)

        elif key == ord("a"):
            new_line = prompt(win, "Write note: ")
            if new_line:
                try:
                    with NOTES.open("a", encoding="utf-8") as f:
                        f.write(new_line + "\n")
                    offset = len(lines) + 1   # jump to the new line (clamped on redraw)
                except OSError as error: message_screen(win, [f"Cannot save the note: {error.strerror or error}"], 6, "VTOS NOTES")

        elif key == ord("c"):
            safe_add(win, h - 3, 2, "Clear notes? y/N", 6)
            status_bar(win)
            win.refresh()

            if win.getch() in (ord("y"), ord("Y")):
                try: NOTES.write_text("", encoding="utf-8"); offset = 0
                except OSError as error: message_screen(win, [f"Cannot clear the notes: {error.strerror or error}"], 6, "VTOS NOTES")


# ─────────────────────────────────────────────
# Application launcher
# ─────────────────────────────────────────────

APP_CONFIG=CONFIG/"apps.json"
DEFAULT_APPS=[("Firefox","firefox"),("Chromium","chromium"),("File manager","xdg-open ~"),("Text editor","xed"),("LibreOffice","libreoffice"),("VLC","vlc"),("Steam","steam"),("Terminal","x-terminal-emulator")]
def apps_load():
    # apps.json is a list of [name, command]. A file with another structure (hand-edited or damaged) never breaks the app:
    # wrong entries are skipped, and if nothing usable is left the default list is used.
    defaults=[list(x) for x in DEFAULT_APPS]
    try: data=json.loads(APP_CONFIG.read_text(encoding="utf8"))
    except Exception: return defaults
    if not isinstance(data,list): return defaults
    options=[[" ".join(item[0].split()),item[1]] for item in data
             if isinstance(item,(list,tuple)) and len(item)>=2 and isinstance(item[0],str) and isinstance(item[1],str) and item[0].strip() and item[1].strip()]
    return options if options or not data else defaults


def apps_save(win,options):
    try: APP_CONFIG.write_text(json.dumps(options,indent=2),encoding="utf8"); return True
    except OSError as error:
        message_screen(win,[f"Cannot save the list: {error}"],6,"APPLICATIONS"); return False


def apps_app(win):
    options=apps_load()
    selected=0; offset=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," APPLICATIONS ",accent()); hint_add(win,2,2,"↑↓ select │ ENTER launch │ a add │ d delete │ q return",5)
        visible=max(1,h-8); offset=max(0,min(offset, max(0,len(options)-visible)))
        for i,(name,cmd) in enumerate(options[offset:offset+visible]):
            idx=i+offset; pointer_line(win,4+i,2,name,idx==selected)
        safe_add(win,h-3,2,f"{len(options)} apps │ {selected+1 if options else 0}/{len(options)}",4); status_bar(win); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        if key==curses.KEY_UP: selected=max(0,selected-1); offset=max(0,offset-1 if selected<offset else offset)
        elif key==curses.KEY_DOWN: selected=min(len(options)-1,selected+1) if options else 0; offset=selected if selected>=offset+visible else offset
        elif key in (10,13,curses.KEY_ENTER) and options: run_external(win,options[selected][1])
        elif key==ord('a'):
            name=prompt(win,"Application name: ").strip(); cmd="" if PROMPT_CANCELLED else prompt(win,"Command: ").strip()
            if name and cmd and not PROMPT_CANCELLED: options.append([name,cmd]); apps_save(win,options); selected=len(options)-1; offset=max(offset,selected-visible+1)
        elif key==ord('d') and options:
            if prompt(win,f"Delete {options[selected][0]}? y/N: ").lower()=='y': options.pop(selected); selected=min(selected,max(0,len(options)-1)); apps_save(win,options)

def stopwatch_app(win):
    try: win.keypad(True)
    except Exception: pass
    running=False; started=0.0; elapsed=0.0
    while True:
        win.erase(); h,w=win.getmaxyx(); now=time.monotonic()
        current=elapsed+(now-started if running else 0)
        hours=int(current//3600); mins=int((current%3600)//60); secs=int(current%60); millis=int((current-int(current))*1000)
        safe_add(win,0,2," STOPWATCH ",accent()); center(win,4,f"{hours:02d}:{mins:02d}:{secs:02d}.{millis:03d}",accent())
        hint_center(win,7,"space start/stop │ r reset │ q return",5); win.refresh()
        win.timeout(30 if running else max(250,int(1000*SETTINGS.get("refresh_rate",1))))
        try: k=win.getch()
        finally: win.timeout(-1)
        if k in (ord('q'),27): return
        now=time.monotonic()   # fresh time: the one taken before waiting for the key is stale
        if k==ord(' '):
            if running: elapsed+=now-started; running=False
            else: started=now; running=True
        elif k==ord('r'): elapsed=0; started=now if running else 0


def shell_app(win):
    run_external(win, os.environ.get("SHELL", "/bin/bash"))


# ─────────────────────────────────────────────
# Terminal (separate terminal inside VTOS)
# ─────────────────────────────────────────────

TERMINAL_PROMPT = "vt> "
TERMINAL_ANSI = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\)|[@-Z\\-_])")
TERMINAL_CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")
TERMINAL_ALWAYS_INTERACTIVE = {"sudo", "su", "passwd", "ssh", "telnet", "nano", "vim", "vi", "nvim", "emacs", "less", "more",
                               "man", "top", "htop", "btop", "mc", "ranger", "tmux", "screen", "watch"}
TERMINAL_INTERACTIVE_WITHOUT_ARGS = {"python", "python3", "ipython", "node", "irb", "bash", "sh", "zsh", "fish", "lua", "php"}
TERMINAL_HELP = [
    "VTOS Terminal: commands run in your system shell.",
    "  cd [dir]    change directory (cd - goes back; ~ and $VARIABLES work; cd keeps working inside  cd x && ls)",
    "  clear       clear the screen (Ctrl+L)",
    "  exit        close the tab (the last tab: return to VTOS; Ctrl+D, or Esc on an empty line, leaves too)",
    "  !command    run a command in the real terminal (for programs that need input)",
    "  Ctrl+C      stop a running command / cancel the current line",
    "  ↑ ↓         command history      PgUp / PgDn   scroll the output",
    "  Tab         complete file and folder names at any depth (lists the matches when several fit)",
    "  alias ll='ls -la'   a short name for a command (saved);  alias  lists them;  unalias ll  removes one",
    "  rc          edit the startup file: aliases and commands that run when a tab opens",
    "  command | less   show long output page by page (also:  pager  = the output of the last command,  pager file)",
    "              in the pager: SPACE / b page, ↑↓ line, g / G top / bottom, / search, n / N next / previous match, q quit",
    "  Ctrl+F      the whole terminal history in the pager, with search",
    "  ← →         at the start / end of the line (an empty line is both) switch to the previous / next tab; Shift+← → always do",
    "  Ctrl+T new tab │ Ctrl+W close tab │ Ctrl+N / Ctrl+B next / previous tab │ F1..F9 go to a tab   (or:  tab new | tab 2 | tab close)",
    "  ls, grep, diff, git output keeps its colors",
    "Programs like nano, vim, top, ssh, sudo, man and less are opened in the real terminal automatically.",
]
TERMINAL_RC = CONFIG / "terminal.rc"
TERMINAL_RC_TEMPLATE = """# VTOS Terminal startup file (open it with the command: rc)
# alias name='command'      a short name for a command, for example:
# alias ll='ls -la'
# Any other line is a command that runs when a terminal tab opens, for example:
# cd ~/projects
# echo Welcome back
"""
TERMINAL_MARK = "\x1f__VTOS_PWD__:"                     # printed after every command: tells which folder the command ended in
TERMINAL_HISTORY = []                                    # shared by all tabs
TERMINAL_SESSION = {"tabs": [], "active": 0}             # the tabs stay while VTOS runs, also when the Terminal app is closed


def terminal_is_interactive(parts):
    if not parts: return False
    name = Path(parts[0]).name
    if name in TERMINAL_ALWAYS_INTERACTIVE: return True
    return name in TERMINAL_INTERACTIVE_WITHOUT_ARGS and len(parts) == 1


def terminal_clean_line(raw):
    # One raw output line (bytes) -> printable text: no ANSI codes, carriage-return progress keeps the last state.
    text = raw.decode("utf-8", errors="replace").rstrip("\r\n")
    parts = [p for p in text.split("\r") if p]
    text = parts[-1] if parts else ""
    return TERMINAL_CONTROL.sub("", TERMINAL_ANSI.sub("", text)).expandtabs(8)


def terminal_chunks(text, size):
    size = max(1, size)
    return [text[i:i + size] for i in range(0, len(text), size)] or [""]


TERMINAL_SGR = re.compile(r"\x1b\[([0-9;]*)m")
TERMINAL_COLOR_PAIRS = {1: 6, 2: 4, 3: 5, 4: 8, 5: 7, 6: 3, 7: 1}   # ANSI 31..37 -> VTOS color pairs: red, green, yellow, blue, magenta, cyan, white


def terminal_rgb_color(r, g, b):
    # Nearest of the 8 basic colors for 256-color and true-color codes (grays stay default).
    top = max(r, g, b)
    if top < 60 or top - min(r, g, b) < 40: return 1
    index = (1 if r > top * 0.6 else 0) | (2 if g > top * 0.6 else 0) | (4 if b > top * 0.6 else 0)
    return TERMINAL_COLOR_PAIRS.get(index, 1)


def terminal_256_color(n):
    if n < 8: return TERMINAL_COLOR_PAIRS.get(n, 1)
    if n < 16: return TERMINAL_COLOR_PAIRS.get(n - 8, 1)
    if n > 231: return 1
    n -= 16; level = lambda v: 0 if v == 0 else 55 + 40 * v
    return terminal_rgb_color(level(n // 36), level((n // 6) % 6), level(n % 6))


def terminal_apply_sgr(codes, color):
    # codes: the numbers of one "ESC [ ... m" sequence. Returns the new text color (a VTOS color pair).
    values = []
    for part in codes.split(";"):
        try: values.append(int(part) if part else 0)
        except ValueError: values.append(0)
    i = 0
    while i < len(values):
        c = values[i]
        if c == 0 or c == 39: color = 1
        elif 30 <= c <= 37: color = TERMINAL_COLOR_PAIRS.get(c - 30, 1)
        elif 90 <= c <= 97: color = TERMINAL_COLOR_PAIRS.get(c - 90, 1)
        elif c in (38, 48):
            if i + 2 < len(values) and values[i + 1] == 5:
                if c == 38: color = terminal_256_color(values[i + 2])
                i += 2
            elif i + 4 < len(values) and values[i + 1] == 2:
                if c == 38: color = terminal_rgb_color(*values[i + 2:i + 5])
                i += 4
        i += 1
    return color


def terminal_parse_line(raw):
    # One raw output line (bytes) -> (text, colors): printable text and a color pair for every character.
    # Colors come from ANSI "ESC [ ... m" codes; other escape codes are dropped; carriage-return progress keeps the last state.
    text = raw.decode("utf-8", errors="replace").rstrip("\r\n")
    pieces = [p for p in text.split("\r") if p]
    text = pieces[-1] if pieces else ""
    out = []; colors = []; color = 1; pos = 0
    def add(segment):
        for ch in TERMINAL_ANSI.sub("", segment):
            if ch == "\t":
                spaces = 8 - len(out) % 8; out.extend(" " * spaces); colors.extend([color] * spaces)
            elif ch == " " or ch.isprintable(): out.append(ch); colors.append(color)
    for match in TERMINAL_SGR.finditer(text):
        add(text[pos:match.start()]); color = terminal_apply_sgr(match.group(1), color); pos = match.end()
    add(text[pos:])
    return "".join(out), colors


TERMINAL_COLOR_FLAGS = {"ls": "--color=always", "dir": "--color=always", "grep": "--color=always", "egrep": "--color=always",
                        "fgrep": "--color=always", "diff": "--color=always", "rg": "--color=always", "fd": "--color=always",
                        "eza": "--color=always", "exa": "--color=always", "bat": "--color=always", "tree": "-C"}


def terminal_split(command):
    # Splits a command line at the separators | || && ; & that are not inside quotes. Returns [(text, separator after it)].
    parts = []; buf = []; quote = None; i = 0
    while i < len(command):
        ch = command[i]
        if quote:
            buf.append(ch)
            if ch == "\\" and quote == '"' and i + 1 < len(command): i += 1; buf.append(command[i])
            elif ch == quote: quote = None
        elif ch == "\\" and i + 1 < len(command): buf.append(ch); i += 1; buf.append(command[i])
        elif ch in "'\"": quote = ch; buf.append(ch)
        elif command.startswith(("&&", "||"), i): parts.append(("".join(buf), command[i:i + 2])); buf = []; i += 1
        elif ch in "|;&": parts.append(("".join(buf), ch)); buf = []
        else: buf.append(ch)
        i += 1
    parts.append(("".join(buf), ""))
    return parts


def terminal_color_command(command):
    # ls, grep, diff, git... print colors only when they write to a real terminal. Every part of the command line whose output
    # goes to the screen (not into a pipe or a file) is asked to colour it anyway, so the colors reach the VTOS terminal.
    # Returns (command, changed).
    if os.name == "nt" or sys.platform == "darwin" or re.search(r"\$\(|`", command): return command, False
    out = []; changed = False
    for segment, separator in terminal_split(command):
        match = re.match(r"^(\s*)(ls|dir|grep|egrep|fgrep|diff|rg|fd|eza|exa|bat|tree|git)(?=\s|$)(.*)$", segment, re.S)
        if match and separator != "|" and not re.search(r"[<>]", segment) and "--color" not in segment and " -C" not in segment:
            lead, name, rest = match.groups()
            if name == "git": segment = f"{lead}git -c color.ui=always{rest}"
            else: segment = f"{lead}{name} {TERMINAL_COLOR_FLAGS[name]}{rest}"
            changed = True
        out.append(segment + separator)
    return "".join(out), changed


def terminal_complete(buffer, pos, cwd):
    # Tab completion of the path before the cursor: any depth (dir/sub/sub/fi…), ~ and absolute paths, names with spaces.
    # Returns (new buffer, new cursor position, list of candidates to show when the choice is not unique).
    head = buffer[:pos]
    word = re.search(r"(?:\\ |[^\s])*$", head).group(0)
    start = pos - len(word)
    raw = word.replace("\\ ", " ")
    if raw == "~": raw = "~/"
    folder, slash, prefix = raw.rpartition("/")
    base_text = folder + slash                                   # everything up to and including the last "/"
    base_dir = Path(os.path.expanduser(base_text)) if base_text else Path(".")
    if not base_dir.is_absolute(): base_dir = cwd / base_dir
    try: names = sorted(os.listdir(str(base_dir)), key=str.lower)
    except OSError: return buffer, pos, []
    matches = [n for n in names if n.startswith(prefix) and (prefix.startswith(".") or not n.startswith("."))]
    if not matches: return buffer, pos, []
    common = os.path.commonprefix(matches)
    escape = lambda s: s.replace(" ", "\\ ")
    suffix = ""
    if len(matches) == 1: suffix = "/" if (base_dir / matches[0]).is_dir() else " "
    new_word = base_text.replace(" ", "\\ ") + escape(common) + suffix
    candidates = []
    if len(matches) > 1 and common == prefix:
        candidates = [n + ("/" if (base_dir / n).is_dir() else "") for n in matches]
    return buffer[:start] + new_word + buffer[pos:], start + len(new_word), candidates


def terminal_env(cwd=None):
    env = dict(child_env()); env.update(CLICOLOR="1", CLICOLOR_FORCE="1", FORCE_COLOR="1", PYTHON_COLORS="1")
    env.setdefault("TERM", "xterm-256color")
    if cwd is not None: env["PWD"] = str(cwd)             # the logical folder (symbolic links stay as typed), like in a real shell
    return env


# ---------- startup file and aliases ----------

def terminal_parse_alias(rest):
    # "ll='ls -la'" -> ("ll", "ls -la"); (None, None) when it is not name=value.
    try: words = shlex.split(rest)
    except ValueError: words = rest.split()
    if not words or "=" not in words[0]: return None, None
    name, _, value = words[0].partition("=")
    if len(words) > 1: value = " ".join([value] + words[1:])            # alias ll=ls -la  (without quotes)
    if not re.fullmatch(r"[\w.@+-]+", name) or not value: return None, None
    return name, value


def terminal_rc_read():
    # -> (aliases {name: command}, startup commands [str])
    aliases = {}; startup = []
    try: lines = TERMINAL_RC.read_text(encoding="utf-8").splitlines()
    except OSError: return aliases, startup
    for line in lines:
        text = line.strip()
        if not text or text.startswith("#"): continue
        if text.startswith("alias "):
            name, value = terminal_parse_alias(text[6:])
            if name: aliases[name] = value
        else:
            startup.append(text)
    return aliases, startup


def terminal_rc_lines():
    try: return TERMINAL_RC.read_text(encoding="utf-8").splitlines()
    except OSError: return TERMINAL_RC_TEMPLATE.splitlines()


def terminal_rc_write(lines):
    private_dir(CONFIG)
    TERMINAL_RC.write_text("\n".join(lines).rstrip("\n") + "\n", encoding="utf-8")


def terminal_rc_drop_alias(lines, name):
    kept = []
    for line in lines:
        text = line.strip()
        if text.startswith("alias ") and terminal_parse_alias(text[6:])[0] == name: continue
        kept.append(line)
    return kept


def terminal_rc_set_alias(name, value):
    lines = terminal_rc_drop_alias(terminal_rc_lines(), name)
    lines.append(f"alias {name}={shlex.quote(value)}")
    terminal_rc_write(lines)


def terminal_rc_remove_alias(name):
    lines = terminal_rc_lines(); kept = terminal_rc_drop_alias(lines, name)
    if len(kept) == len(lines): return False
    terminal_rc_write(kept); return True


def terminal_expand_alias(command, aliases):
    # The first word of every part of the command line (parts are separated by | || && ; &) may be an alias.
    if not aliases: return command
    out = []
    for segment, separator in terminal_split(command):
        lead = segment[:len(segment) - len(segment.lstrip())]; body = segment.lstrip(); seen = set()
        for _ in range(6):
            match = re.match(r"([^\s;|&<>]+)(.*)$", body, re.S)
            if not match or match.group(1) not in aliases or match.group(1) in seen: break
            seen.add(match.group(1)); body = aliases[match.group(1)] + match.group(2)
        out.append(lead + body + separator)
    return "".join(out)


# ---------- cd ----------

def terminal_cd(tab, args):
    # Changes the folder of a tab. Returns an error text or None. The folder of VTOS itself changes too,
    # so File Manager, Shell and the other apps start where you are.
    args = list(args)
    while args and args[0] in ("-L", "-P"): args.pop(0)
    if args and args[0] == "--": args.pop(0)
    target = " ".join(args) if args else "~"              # a path with spaces typed without quotes: cd my folder
    if target == "-": new = tab["previous"]
    else:
        new = Path(os.path.expandvars(os.path.expanduser(target)))
        if not new.is_absolute(): new = tab["cwd"] / new
        new = Path(os.path.normpath(str(new)))            # the logical path: cd .. from a symbolic link goes where the shell goes
    if not new.exists(): return f"cd: {target}: no such file or directory"
    if not new.is_dir(): return f"cd: {target}: not a directory"
    if not os.access(str(new), os.X_OK): return f"cd: {target}: permission denied"
    try: os.chdir(str(new))
    except OSError as error: return f"cd: {target}: {error.strerror or error}"
    tab["previous"] = tab["cwd"]; tab["cwd"] = new
    return None


def terminal_short_path(path):
    text = str(path); home = str(HOME)
    if text == home: return "~"
    return "~" + text[len(home):] if text.startswith(home + os.sep) else text


def terminal_new_tab(cwd):
    return {"cwd": cwd, "previous": cwd, "log": [("info", "VTOS Terminal. Type help for commands, exit to return. Tab completes paths.", None)],
            "state": {"buffer": "", "pos": 0, "scroll": 0, "blink": time.monotonic()}, "hist_pos": [None], "last_out": [], "pending_rc": True}


# ---------- pager (less mode) with search ----------

def terminal_pager(win, title, rows, search=False, at_end=False):
    # Page-by-page view of long text. rows: [(text, colors)], colors = None, a color pair, or one pair per character.
    # SPACE / b page, ↑↓ line, g / G top / bottom, / search, ? search backwards, n / N next / previous match, q leave.
    try: win.keypad(True)
    except Exception: pass
    memo = {"query": "", "found": [], "at": -1, "top": 0, "message": "", "width": None}

    def layout(width):
        if memo["width"] != width:
            disp = []; first = {}
            for index, (text, _) in enumerate(rows):
                first[index] = len(disp)
                if not text: disp.append((index, 0, ""))
                for off in range(0, len(text), width): disp.append((index, off, text[off:off + width]))
            memo.update(width=width, disp=disp, first=first)
        return memo["disp"], memo["first"]

    def find_all(query):
        smart = query == query.lower()                      # no capital letters: the case does not matter
        needle = query.lower() if smart else query; found = []
        for index, (text, _) in enumerate(rows):
            hay = text.lower() if smart else text; pos = hay.find(needle)
            while pos >= 0:
                found.append((index, pos)); pos = hay.find(needle, pos + max(1, len(needle)))
        return found

    def match_row(k, width):
        index, col = memo["found"][k]
        return memo["first"].get(index, 0) + col // width

    def ask(forward):
        text = prompt(win, "Search: " if forward else "Search backwards: ", memo["query"])
        if PROMPT_CANCELLED or not text: return
        width = max(10, win.getmaxyx()[1] - 4); layout(width)
        memo["query"] = text; memo["found"] = find_all(text); memo["message"] = ""
        if not memo["found"]: memo["at"] = -1; memo["message"] = f"Not found: {text}"; return
        rows_of = [match_row(k, width) for k in range(len(memo["found"]))]
        if forward: pick = next((k for k, r in enumerate(rows_of) if r >= memo["top"]), 0)
        else: pick = max([k for k, r in enumerate(rows_of) if r <= memo["top"]] or [len(rows_of) - 1])
        memo["at"] = pick; memo["top"] = max(0, rows_of[pick] - 1)

    def step(direction):
        if not memo["found"]: memo["message"] = "Nothing to look for: press / first"; return
        width = max(10, win.getmaxyx()[1] - 4); layout(width)
        wrapped = not (0 <= memo["at"] + direction < len(memo["found"]))
        memo["at"] = (memo["at"] + direction) % len(memo["found"])
        memo["top"] = max(0, match_row(memo["at"], width) - 1)
        memo["message"] = "search wrapped around" if wrapped else ""

    pending_search = search
    while True:
        h, w = win.getmaxyx(); width = max(10, w - 4); visible = max(1, h - 4 + hg(1))
        disp, first = layout(width); total = len(disp); max_top = max(0, total - visible)
        if at_end: memo["top"] = max_top; at_end = False
        if pending_search:
            pending_search = False; ask(True); h, w = win.getmaxyx(); width = max(10, w - 4); visible = max(1, h - 4 + hg(1))
            disp, first = layout(width); total = len(disp); max_top = max(0, total - visible)
        memo["top"] = max(0, min(memo["top"], max_top)); top = memo["top"]
        by_row = {}
        for k, (index, col) in enumerate(memo["found"]): by_row.setdefault(index, []).append((k, col))
        win.erase(); safe_add(win, 0, 2, f" {title} "[:max(10, w - 4)], accent())
        for i, (index, off, chunk) in enumerate(disp[top:top + visible]):
            y = 1 + i; colors = rows[index][1]
            if isinstance(colors, list):
                a = 0; part = colors[off:off + len(chunk)]
                while a < len(chunk):
                    b = a
                    while b < len(chunk) and b < len(part) and part[b] == part[a]: b += 1
                    if b == a: b = len(chunk)
                    safe_add(win, y, 2 + a, chunk[a:b], part[a] if a < len(part) else 1); a = b
            else: safe_add(win, y, 2, chunk, colors if colors else 1)
            for k, col in by_row.get(index, []):
                s = max(col, off) - off; e = min(col + len(memo["query"]), off + len(chunk)) - off
                if s < e: safe_add(win, y, 2 + s, chunk[s:e], 14 if k == memo["at"] else 2)
        draw_scrollbar(win, 1, visible, top, visible, total)
        status = f"lines {min(total, top + 1)}-{min(total, top + visible)} of {total}"
        if memo["found"]: status += f" │ /{memo['query']}: {memo['at'] + 1}/{len(memo['found'])}"
        if memo["message"]: status += f" │ {memo['message']}"
        safe_add(win, h - 3 + hg(1), 2, status[:max(10, w - 4)], 4)
        hint_add(win, h - 2, 2, "SPACE / b page │ ↑↓ line │ g / G top / bottom │ / search │ n / N next / previous │ q back"[:max(10, w - 4)], 5)
        win.refresh(); win.timeout(-1)
        key = normalize_key(win, win.getch())
        memo["message"] = ""
        if key in (ord("q"), 27): return
        elif key in (ord(" "), ord("f")) or key in PAGE_DOWN_KEYS: memo["top"] = top + visible - 1
        elif key in (ord("b"),) or key in PAGE_UP_KEYS: memo["top"] = top - visible + 1
        elif key in (curses.KEY_DOWN, ord("j"), 10, 13, curses.KEY_ENTER): memo["top"] = top + 1
        elif key in (curses.KEY_UP, ord("k")): memo["top"] = top - 1
        elif key in (ord("g"), curses.KEY_HOME): memo["top"] = 0
        elif key in (ord("G"), curses.KEY_END): memo["top"] = max_top
        elif key == ord("/"): ask(True)
        elif key == ord("?"): ask(False)
        elif key == ord("n"): step(1)
        elif key == ord("N"): step(-1)


def terminal_app(win, start=None):
    try: win.keypad(True)
    except Exception: pass
    session = TERMINAL_SESSION; tabs = session["tabs"]
    try: base = Path(start) if start else Path.cwd()
    except OSError: base = HOME
    if not base.is_dir(): base = HOME
    if not tabs: tabs.append(terminal_new_tab(base)); session["active"] = 0
    elif start is not None: tabs.append(terminal_new_tab(base)); session["active"] = len(tabs) - 1
    aliases, startup = terminal_rc_read()
    history = TERMINAL_HISTORY
    session["active"] = max(0, min(session["active"], len(tabs) - 1))
    tab = tabs[session["active"]]; log = tab["log"]; state = tab["state"]; hist_pos = tab["hist_pos"]

    def add(text, kind="out", colors=None):
        log.append((kind, text, colors))
        if len(log) > 5000: del log[:len(log) - 5000]

    def cursor(visible):
        try: curses.curs_set(1 if visible else 0)
        except curses.error: pass

    def tab_strip(width):
        # "1:~  2:projects  3:/tmp" - the open tab is highlighted. Returns [(text, color)].
        parts = []
        for number, item in enumerate(tabs, 1):
            name = item["cwd"].name or "/"
            parts.append((f" {number}:{name[:14]} ", 2 if item is tab else 1))
        return parts

    def draw(show_input=True, running=False):
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, " TERMINAL ", accent())
        if len(tabs) > 1:
            x = 2
            for text, color in tab_strip(w):
                safe_add(win, 1, x, text, color); x += len(text) + 1
            safe_add(win, 1, x + 1, terminal_short_path(tab["cwd"])[:max(0, w - x - 4)], 5)
        else:
            safe_add(win, 1, 2, terminal_short_path(tab["cwd"]), 5)
        avail = max(8, w - 4); text_w = max(4, avail - len(TERMINAL_PROMPT)); visible = max(1, h - 5 + hg(2))
        rows = []                                    # (prefix, text, prefix color, text color)
        for kind, text, colors in log:
            if kind == "cmd":
                for i, chunk in enumerate(terminal_chunks(text, text_w)):
                    rows.append((TERMINAL_PROMPT if i == 0 else " " * len(TERMINAL_PROMPT), chunk, accent(), 1))
            else:
                color = accent() if kind == "info" else 1
                for i in range(0, max(1, len(text)), avail):
                    rows.append(("", text[i:i + avail], color, colors[i:i + avail] if colors else color))
        input_start = len(rows)
        if show_input:
            buf = state["buffer"]
            for i in range(len(buf) // text_w + 1):
                rows.append((TERMINAL_PROMPT if i == 0 else " " * len(TERMINAL_PROMPT), buf[i * text_w:(i + 1) * text_w], accent(), 1))
        total = len(rows)
        state["scroll"] = max(0, min(state["scroll"], max(0, total - visible)))
        start_row = max(0, total - visible - state["scroll"])
        for i, (prefix, text, pcolor, tcolor) in enumerate(rows[start_row:start_row + visible]):
            safe_add(win, 2 + i, 2, prefix, pcolor)
            if isinstance(tcolor, list):                 # colored output: one run per color
                a = 0
                while a < len(text):
                    b = a
                    while b < len(text) and tcolor[b] == tcolor[a]: b += 1
                    safe_add(win, 2 + i, 2 + len(prefix) + a, text[a:b], tcolor[a]); a = b
            else: safe_add(win, 2 + i, 2 + len(prefix), text, tcolor)
        draw_scrollbar(win, 2, visible, start_row, visible, total)
        shown_cursor = False
        if show_input and state["scroll"] == 0:
            cy = 2 + (input_start + state["pos"] // text_w) - start_row
            cx = 2 + len(TERMINAL_PROMPT) + state["pos"] % text_w
            if 2 <= cy < 2 + visible:
                if state["pos"] >= len(state["buffer"]):      # typing at the end of the line: a white "_" that blinks
                    if (time.monotonic() - state["blink"]) % 1.0 < 0.6: safe_add(win, cy, cx, "_", 1)
                else:
                    try: win.move(cy, min(cx, w - 1)); shown_cursor = True
                    except curses.error: pass
        cursor(shown_cursor)
        hint = "Ctrl+C stop │ PgUp/PgDn scroll" if running else "Tab │ ↑↓ history │ ←→ tabs │ Ctrl+T new tab │ Ctrl+F search │ help"
        hint_add(win, h - 2, 2, hint[:max(10, w - 4)], 5)
        win.refresh()

    def run_interactive(command):
        if not command:
            add("usage: !command"); return
        try:
            curses.def_prog_mode(); curses.endwin()
            try: subprocess.run(command, shell=True, cwd=str(tab["cwd"]), env=child_env())  # nosec B602 - the command is the one the person typed in the Terminal
            except KeyboardInterrupt: pass
            try: input("\nPress Enter to return to VTOS...")
            except (EOFError, KeyboardInterrupt): pass
        except Exception as error:
            add(f"vt: cannot run: {error}")
        finally:
            curses.reset_prog_mode()
            win.clear(); win.refresh()

    def run_capture(command, color=True, sink=None):
        busy = IdleBusy(); busy.begin()                # no automatic sleep / lock while a command is running
        try: capture_command(command, color, sink)
        finally: busy.end()

    def capture_command(command, color, sink=None):
        run_this, changed = terminal_color_command(command) if color else (command, False)
        # After the command the shell reports the folder it ended in: so  cd x && ls  keeps the new folder.
        wrapped = f"{run_this}\n__vt_rc=$?; printf '%s%s\\n' '{TERMINAL_MARK}' \"$PWD\"; exit $__vt_rc"
        started_at = len(log); mark = TERMINAL_MARK.encode(); final_dir = None
        try:
            proc = subprocess.Popen(wrapped, shell=True, cwd=str(tab["cwd"]), env=terminal_env(tab["cwd"]), stdin=subprocess.DEVNULL,  # nosec B602 - typed in the Terminal
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
        except Exception as error:
            add(f"vt: cannot run: {error}"); return
        lines = queue.Queue()
        def reader():
            try:
                for raw in iter(proc.stdout.readline, b""): lines.put(raw)
            except Exception: pass
            finally: lines.put(None)
        threading.Thread(target=reader, daemon=True).start()

        def emit(raw):
            nonlocal final_dir
            if mark in raw:
                before, _, after = raw.partition(mark)
                final_dir = after.decode("utf-8", errors="replace").strip()
                if not before.strip(): return
                raw = before
            line_text, line_colors = terminal_parse_line(raw)
            if sink is not None: sink.append((line_text, line_colors))
            else: add(line_text, "out", line_colors)

        done = False; interrupts = 0
        while not done:
            try:
                try:
                    while True:
                        item = lines.get_nowait()
                        if item is None: done = True; break
                        emit(item)
                except queue.Empty: pass
                if sink is None: draw(show_input=False, running=True)
                else:
                    win.erase(); safe_add(win, 0, 2, " TERMINAL ", accent()); center(win, win.getmaxyx()[0] // 2, f"Running... {len(sink)} lines   (Ctrl+C stops)", 5); win.refresh()
                if done: break
                win.timeout(60)
                try: ch = win.get_wch()
                except curses.error: ch = None
                finally: win.timeout(-1)
            except KeyboardInterrupt:
                ch = "\x03"
            if ch == "\x03":
                interrupts += 1
                try:
                    if hasattr(os, "killpg"): os.killpg(os.getpgid(proc.pid), signal.SIGINT if interrupts == 1 else signal.SIGKILL)
                    else: proc.terminate() if interrupts == 1 else proc.kill()
                except Exception: pass
                if interrupts == 1 and sink is None: add("^C", "info")
            elif ch == curses.KEY_PPAGE: state["scroll"] += max(1, win.getmaxyx()[0] - 6)
            elif ch == curses.KEY_NPAGE: state["scroll"] = max(0, state["scroll"] - max(1, win.getmaxyx()[0] - 6))
        try: code = proc.wait(timeout=2)
        except Exception: code = None
        if changed and code not in (0, None) and not interrupts and sink is None and any(re.search(r"option|usage", item[1], re.I) for item in log[started_at:]):
            del log[started_at:]; capture_command(command, False, sink); return      # this tool does not know the color flag: run it as typed
        if final_dir and not interrupts:
            new = Path(final_dir)
            if new.is_dir() and new != tab["cwd"]:
                tab["previous"] = tab["cwd"]; tab["cwd"] = new
                try: os.chdir(str(new))
                except OSError: pass
        if sink is None:
            tab["last_out"] = [(item[1], item[2]) for item in log[started_at:] if item[0] == "out"]
            if len(tab["last_out"]) > max(1, win.getmaxyx()[0] - 6):
                add(f"({len(tab['last_out'])} lines │ type  pager  to read them page by page, Ctrl+F searches the whole terminal)", "info")
        if code not in (0, None) and not interrupts: add(f"[exit {code}]", "info")

    def open_tab(directory):
        tabs.append(terminal_new_tab(directory)); session["active"] = len(tabs) - 1

    def close_tab():
        del tabs[session["active"]]; session["active"] = max(0, min(session["active"], len(tabs) - 1))

    def run_command(command):
        command = command.strip()
        if command.startswith("!"): run_interactive(command[1:].strip()); return None
        head = command.split(None, 1)[0] if command else ""
        if head not in ("alias", "unalias"): command = terminal_expand_alias(command, aliases)
        try: parts = shlex.split(command)
        except ValueError: parts = command.split()
        name = parts[0] if parts else ""
        if name in ("exit", "quit"): return "exit"
        if name in ("clear", "cls"): log.clear(); return None
        if name == "help":
            for line in TERMINAL_HELP: add(line, "info")
            return None
        if name == "cd" and len(terminal_split(command)) == 1:          # a plain cd; "cd x && ls" goes to the shell (the folder is picked up afterwards)
            error = terminal_cd(tab, parts[1:])
            if error: add(error)
            elif parts[1:2] == ["-"]: add(terminal_short_path(tab["cwd"]))
            return None
        if name == "alias":
            rest = command.split(None, 1)[1] if len(parts) > 1 else ""
            if not rest:
                if not aliases: add("No aliases yet. Example:  alias ll='ls -la'", "info")
                for key in sorted(aliases): add(f"alias {key}={shlex.quote(aliases[key])}")
            else:
                key, value = terminal_parse_alias(rest)
                if key is None: add("usage: alias name='command'   (the name may contain letters, digits and . _ - + @)")
                else:
                    try: terminal_rc_set_alias(key, value); aliases[key] = value; add(f"alias {key}={shlex.quote(value)}   (saved in the startup file)", "info")
                    except OSError as error: aliases[key] = value; add(f"alias set, but it could not be saved: {error}", "info")
            return None
        if name == "unalias":
            if len(parts) < 2: add("usage: unalias name")
            elif parts[1] not in aliases: add(f"unalias: no such alias: {parts[1]}")
            else:
                aliases.pop(parts[1])
                try: terminal_rc_remove_alias(parts[1])
                except OSError as error: add(f"removed, but the startup file could not be changed: {error}", "info")
            return None
        if name == "rc":
            try:
                if not TERMINAL_RC.exists(): terminal_rc_write(TERMINAL_RC_TEMPLATE.splitlines())
            except OSError as error:
                add(f"rc: cannot create {TERMINAL_RC}: {error}"); return None
            text_editor_app(win, TERMINAL_RC)
            fresh_aliases, fresh_startup = terminal_rc_read()
            aliases.clear(); aliases.update(fresh_aliases); startup[:] = fresh_startup
            add("Startup file reloaded (aliases are active; the commands run when a tab opens).", "info")
            return None
        if name == "pager":
            if len(parts) > 1:
                target = Path(os.path.expanduser(" ".join(parts[1:])))
                if not target.is_absolute(): target = tab["cwd"] / target
                try: content = target.read_text(errors="replace")[:5_000_000]
                except OSError as error: add(f"pager: {error.strerror or error}"); return None
                terminal_pager(win, target.name, [(terminal_clean_line(l.encode("utf-8")), None) for l in content.splitlines()] or [("", None)])
            elif tab["last_out"]: terminal_pager(win, "LAST OUTPUT", tab["last_out"])
            else: add("pager: no output yet (run a command first, or: pager file)")
            return None
        if name in ("tab", "tabs"):
            arg = parts[1] if len(parts) > 1 else ""
            if arg == "new":
                directory = tab["cwd"]
                if len(parts) > 2:
                    guess = Path(os.path.expanduser(" ".join(parts[2:])))
                    guess = guess if guess.is_absolute() else tab["cwd"] / guess
                    if guess.is_dir(): directory = Path(os.path.normpath(str(guess)))
                    else: add(f"tab: not a folder: {guess}"); return None
                open_tab(directory); return "switched"
            if arg == "close":
                if len(tabs) == 1: return "exit"
                close_tab(); return "switched"
            if arg in ("next", "prev"):
                session["active"] = (session["active"] + (1 if arg == "next" else -1)) % len(tabs); return "switched"
            if arg.isdigit() and 1 <= int(arg) <= len(tabs): session["active"] = int(arg) - 1; return "switched"
            for number, item in enumerate(tabs, 1): add(f"{'*' if item is tab else ' '} {number}  {terminal_short_path(item['cwd'])}")
            add("tab new [folder] │ tab close │ tab 2 │ tab next / prev   (Ctrl+T, Ctrl+W, ← →, F1..F9)", "info")
            return None
        piped = re.match(r"^(.*\S)\s*\|\s*(?:less|more|pager)(?:\s+-\S+)*\s*$", command)
        if piped and not terminal_is_interactive(parts):                 # command | less: the output goes to the pager
            sink = []; run_capture(piped.group(1), True, sink)
            if sink: tab["last_out"] = sink; terminal_pager(win, piped.group(1)[:60], sink); add(f"({len(sink)} lines were shown in the pager)", "info")
            else: add("(no output)", "info")
            return None
        if terminal_is_interactive(parts): run_interactive(command); return None
        run_capture(command)
        return None

    try:
        while True:
            session["active"] = max(0, min(session["active"], len(tabs) - 1))
            tab = tabs[session["active"]]; log = tab["log"]; state = tab["state"]; hist_pos = tab["hist_pos"]
            if not tab["cwd"].is_dir():                                   # the folder was removed meanwhile: go to the nearest one that exists
                near = tab["cwd"]
                while not near.is_dir() and near != near.parent: near = near.parent
                tab["cwd"] = near if near.is_dir() else HOME; add(f"The folder was removed: now in {terminal_short_path(tab['cwd'])}", "info")
                try: os.chdir(str(tab["cwd"]))
                except OSError: pass
            if tab["pending_rc"]:
                tab["pending_rc"] = False
                for line in list(startup):
                    add(line, "cmd"); run_command(line)
            draw()
            win.timeout(400)                       # wakes up now and then so that the "_" cursor can blink
            try: ch = win.get_wch()
            except KeyboardInterrupt: ch = "\x03"
            except curses.error: continue
            state["blink"] = time.monotonic()      # the cursor is solid right after a key press
            buf = state["buffer"]; pos = state["pos"]
            h = win.getmaxyx()[0]
            if ch == curses.KEY_RESIZE: continue
            elif ch in ("\n", "\r") or ch == curses.KEY_ENTER:
                command = buf.strip()
                add(buf, "cmd")
                state.update(buffer="", pos=0, scroll=0); hist_pos[0] = None
                if command:
                    if not history or history[-1] != command: history.append(command)
                    result = run_command(command)
                    if result == "exit":
                        if len(tabs) > 1: close_tab(); continue
                        return None
            elif ch == "\x1b":
                if buf: state.update(buffer="", pos=0)
                else: return None
            elif ch == "\t":
                new_buf, new_pos, candidates = terminal_complete(buf, pos, tab["cwd"])
                if candidates:
                    add(buf, "cmd"); add("  ".join(candidates[:300]))
                state.update(buffer=new_buf, pos=new_pos, scroll=0)
            elif ch == "\x03":
                if buf: add(buf + "^C", "cmd")
                state.update(buffer="", pos=0, scroll=0); hist_pos[0] = None
            elif ch == "\x04":
                if not buf:
                    if len(tabs) > 1: close_tab(); continue
                    return None
                state["buffer"] = buf[:pos] + buf[pos + 1:]
            elif ch == "\x14": open_tab(tab["cwd"])                          # Ctrl+T new tab
            elif ch == "\x17":                                               # Ctrl+W close tab
                if len(tabs) > 1: close_tab()
                else: return None
            elif ch == "\x0e": session["active"] = (session["active"] + 1) % len(tabs)          # Ctrl+N next tab
            elif ch == "\x02": session["active"] = (session["active"] - 1) % len(tabs)          # Ctrl+B previous tab
            elif isinstance(ch, int) and curses.KEY_F1 <= ch <= curses.KEY_F1 + 8 and ch - curses.KEY_F1 < len(tabs): session["active"] = ch - curses.KEY_F1
            elif ch == "\x06":                                               # Ctrl+F: the whole terminal in the pager, with search
                everything = []
                for kind, text, colors in log:
                    if kind == "cmd": everything.append((TERMINAL_PROMPT + text, [accent()] * len(TERMINAL_PROMPT) + [1] * len(text)))
                    else: everything.append((text, colors if colors else (accent() if kind == "info" else None)))
                terminal_pager(win, "TERMINAL HISTORY", everything or [("", None)], search=True, at_end=True)
            elif ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE:
                if pos > 0: state.update(buffer=buf[:pos - 1] + buf[pos:], pos=pos - 1)
            elif ch == curses.KEY_DC:
                state["buffer"] = buf[:pos] + buf[pos + 1:]
            elif ch == curses.KEY_LEFT:
                if pos == 0 and len(tabs) > 1: session["active"] = (session["active"] - 1) % len(tabs)       # ← at the start of the line: previous tab
                else: state["pos"] = max(0, pos - 1)
            elif ch == curses.KEY_RIGHT:
                if pos >= len(buf) and len(tabs) > 1: session["active"] = (session["active"] + 1) % len(tabs)  # → at the end of the line: next tab
                else: state["pos"] = min(len(buf), pos + 1)
            elif ch in (curses.KEY_SLEFT, curses.KEY_SRIGHT) and len(tabs) > 1:                              # Shift+← / Shift+→ always switch
                session["active"] = (session["active"] + (1 if ch == curses.KEY_SRIGHT else -1)) % len(tabs)
            elif ch in (curses.KEY_HOME, "\x01"): state["pos"] = 0
            elif ch in (curses.KEY_END, "\x05"): state["pos"] = len(buf)
            elif ch == "\x15": state.update(buffer=buf[pos:], pos=0)
            elif ch == "\x0b": state["buffer"] = buf[:pos]
            elif ch == "\x0c": log.clear(); state["scroll"] = 0
            elif ch == curses.KEY_UP:
                if history:
                    hist_pos[0] = len(history) - 1 if hist_pos[0] is None else max(0, hist_pos[0] - 1)
                    state.update(buffer=history[hist_pos[0]], pos=len(history[hist_pos[0]]), scroll=0)
            elif ch == curses.KEY_DOWN:
                if hist_pos[0] is not None:
                    hist_pos[0] += 1
                    if hist_pos[0] >= len(history): hist_pos[0] = None; state.update(buffer="", pos=0)
                    else: state.update(buffer=history[hist_pos[0]], pos=len(history[hist_pos[0]]))
            elif ch == curses.KEY_PPAGE: state["scroll"] += max(1, h - 6)
            elif ch == curses.KEY_NPAGE: state["scroll"] = max(0, state["scroll"] - max(1, h - 6))
            elif isinstance(ch, str) and ch.isprintable():
                state.update(buffer=buf[:pos] + ch + buf[pos:], pos=pos + 1, scroll=0)
    finally:
        cursor(False)


# ─────────────────────────────────────────────
# Settings
# ─────────────────────────────────────────────

SETTING_CATEGORIES=[
    ("CUSTOMISATION",[("Theme","theme"),("Unicode / ASCII","graphics"),("Clock face style","clock_style"),("Clock format","time_format"),("Show seconds","show_seconds"),("Date format","date_format"),("Calendar week starts","week_start"),("Desktop system details","dashboard_extra"),("File manager icons","file_icons"),("Bottom hints","hide_hints")]),
    ("TIME & DATE",[("Timezone","timezone"),("System time","system_time")]),
    ("PERFORMANCE",[("Refresh interval","refresh_rate"),("Process sort","process_sort"),("Package list size","package_list")]),
    ("BROWSER",[("Search results per page","find_results")]),
    ("FILES",[("Show hidden files","show_hidden")]),
    ("AUDIO",[("Volume","volume"),("Music folder","music_dir")]),
    ("PRIVACY",[("Find: keep cookies","find_save_cookies")]),
    ("SLEEP & LOCK",[("Sleep after","sleep_after"),("Lock after","lock_after"),("Clock on lock screen","lock_clock")]),
    ("NOTIFICATIONS",[("Notification time","notify_time")]),
    ("SAFETY",[("Lock password","lock_password"),("Confirm external commands","confirm_external"),("Confirm process kill","confirm_kill")]),
    ("MAINTENANCE",[("Reset settings","reset")]),
]

SETTING_HELP={
    "theme":"Accent color for highlights, borders, bars and the clock.",
    "graphics":"Frames, bars, arrows: Unicode or ASCII. Auto: ASCII on console.",
    "clock_style":"Big clock face: Blocks, Slashes, Digits (made of its own digits) or Dots.",
    "dashboard_extra":"On: full About System on Desktop. Off: only user, host, Python, CPU, RAM, disk.",
    "file_icons":"On: 📁/📄 icons in File Manager. Off: plain names, folders end with /.",
    "time_format":"24h (14:30) or 12h (02:30 PM) clock in the top bar and apps.",
    "show_seconds":"Show or hide seconds in the clock.",
    "date_format":"Date style in the top bar (e.g. 27.11.2026, 2026-11-27, full weekday).",
    "timezone":"Timezone used for VTOS clocks only; the Linux system time stays the same.",
    "system_time":"Set the Linux system clock manually (runs sudo timedatectl).",
    "week_start":"First day of the week in Calendar: Monday or Sunday.",
    "refresh_rate":"How often screens refresh, in seconds. Lower = smoother, more CPU.",
    "process_sort":"Order of processes in System Monitor and Process Manager.",
    "package_list":"How many of the largest installed packages Disk shows.",
    "show_hidden":"Show files and folders starting with a dot in File Manager.",
    "find_results":"How many search results vt> Find shows on one page (← → switch pages; more are loaded on demand).",
    "sleep_after":"Blank screen after this much inactivity; any key wakes it. Never = off. Cannot be longer than Lock after.",
    "lock_after":"Lock the system after this much inactivity (a sleeping screen stays off until a key). Never = off. Not shorter than Sleep after.",
    "lock_clock":"Show the big clock on the lock screen after waking the screen (any key).",
    "notify_time":"How long a note stays in the top bar. Alerts (timer, critical battery) stay at least 15 s.",
    "lock_password":"Password for the lock screen (4+ characters, no spaces). ENTER creates one (typed twice) or removes it (asks for the current password).",
    "confirm_external":"Ask y/N before running external commands (apps, ping, shell).",
    "confirm_kill":"Ask y/N before terminating a process in Process Manager.",
    "hide_hints":"Shown: yellow key hints at the bottom of the apps. Hidden: no hints in any app.",
    "volume":"Sound volume of video and music (also changed with ↑↓ while a video or a track plays).",
    "music_dir":"The music folder of Player: every folder inside it is a playlist. ENTER chooses another folder.",
    "find_save_cookies":"Session only (default): logins in vt> Find are forgotten when VTOS closes. Kept on disk: cookies with an expiry date stay between runs (private file, mode 600).",
    "reset":"Restore every setting to its default value (asks for confirmation).",
}


def settings_app(win):
    global theme_name
    choices=[]; rows=[]
    for category,items in SETTING_CATEGORIES:
        rows.append(("header",category)); rows.append(("blank",None))
        for label,keyname in items:
            choices.append((label,keyname)); rows.append(("setting",len(choices)-1)); rows.append(("help",len(choices)-1)); rows.append(("blank",None))
    scroll=0
    selected=0
    notice=None
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," SETTINGS ",accent())
        values={"theme":theme_name,"time_format":SETTINGS["time_format"],"date_format":SETTINGS["date_format"],"timezone":SETTINGS["timezone"],"refresh_rate":f'{SETTINGS["refresh_rate"]} sec',"show_seconds":"On" if SETTINGS.get("show_seconds",True) else "Off","system_time":"Set manually (sudo)","confirm_external":"On" if SETTINGS.get("confirm_external",True) else "Off","dashboard_extra":"On" if SETTINGS.get("dashboard_extra",True) else "Off",
                "show_hidden":"On" if SETTINGS.get("show_hidden",False) else "Off","file_icons":"On" if SETTINGS.get("file_icons",True) else "Off",
                "process_sort":{"memory":"RAM","cpu":"CPU","pid":"PID"}.get(SETTINGS.get("process_sort","memory"),"RAM"),"confirm_kill":"On" if SETTINGS.get("confirm_kill",True) else "Off",
                "week_start":"Sunday" if SETTINGS.get("week_start","monday")=="sunday" else "Monday","package_list":f'{SETTINGS.get("package_list",100)} packages',"reset":"ENTER to reset","find_results":f'{SETTINGS.get("find_results",10)} results',"sleep_after":idle_text(SETTINGS.get("sleep_after",5)),"lock_after":idle_text(SETTINGS.get("lock_after",10)),"lock_password":"Set" if lock_password_exists() else "Not set","clock_style":CLOCK_STYLE_NAMES.get(SETTINGS.get("clock_style","blocks"),"Blocks"),"graphics":graphics_label(),"lock_clock":"On" if SETTINGS.get("lock_clock",True) else "Off","notify_time":f'{SETTINGS.get("notify_time",8)} s',"hide_hints":"Hidden" if SETTINGS.get("hide_hints",False) else "Shown","volume":f'{volume_get()}%',"music_dir":music_dir_text(),"find_save_cookies":"Kept on disk" if SETTINGS.get("find_save_cookies",False) else "Session only"}
        visible=max(3,h-7+hg(2))
        sel_row=next(r for r,(kind,val) in enumerate(rows) if kind=="setting" and val==selected)
        top_row=sel_row-2 if sel_row>=2 and rows[sel_row-2][0]=="header" else sel_row
        if top_row<scroll: scroll=top_row
        if sel_row+2>scroll+visible: scroll=sel_row+2-visible
        scroll=max(0,min(scroll,max(0,len(rows)-visible)))
        for r in range(scroll,min(len(rows),scroll+visible)):
            y=3+r-scroll; kind,val=rows[r]
            if kind=="header": safe_add(win,y,2,f"─ {val} ─",accent())
            elif kind=="setting":
                label,keyname=choices[val]; safe_add(win,y,4,f"{label:<26}: {values[keyname]}",2 if val==selected else 1)
            elif kind=="help": safe_add(win,y,6,SETTING_HELP.get(choices[val][1],""),accent())
        draw_scrollbar(win,3,visible,scroll,visible,len(rows))
        hint_add(win,h-3,2,"↑↓ select │ ←→ / Enter change │ q return",5)
        if notice: safe_add(win,h-4+hg(2),2,notice[0][:max(0,w-8)],notice[1])
        win.refresh(); key=timed_key(win)
        if key!=-1: notice=None
        if key in (ord("q"),27): return
        if key==curses.KEY_UP: selected=max(0,selected-1); continue
        if key==curses.KEY_DOWN: selected=min(len(choices)-1,selected+1); continue
        if key not in (curses.KEY_LEFT,curses.KEY_RIGHT,10,13,curses.KEY_ENTER): continue
        name=choices[selected][1]
        direction=-1 if key==curses.KEY_LEFT else 1
        if name=="theme":
            vals=list(THEMES); idx=vals.index(theme_name); theme_name=vals[(idx+direction)%len(vals)]; SETTINGS["theme"]=theme_name; refresh_theme_pairs()
        elif name=="time_format": SETTINGS["time_format"]="12h" if SETTINGS["time_format"]=="24h" else "24h"
        elif name=="date_format":
            vals=["%d.%m.%Y","%Y-%m-%d","%m/%d/%Y","%A, %d %B %Y"]; idx=vals.index(SETTINGS["date_format"]) if SETTINGS["date_format"] in vals else 0; SETTINGS["date_format"]=vals[(idx+direction)%len(vals)]
        elif name=="timezone":
            vals=["local","Europe/Kyiv","Europe/London","Europe/Paris","America/New_York","Asia/Tokyo","UTC"]; idx=vals.index(SETTINGS["timezone"]) if SETTINGS["timezone"] in vals else 0; SETTINGS["timezone"]=vals[(idx+direction)%len(vals)]; apply_timezone()
        elif name=="refresh_rate":
            vals=[0.5,1.0,1.5,2.0]; current=float(SETTINGS["refresh_rate"]); idx=min(range(len(vals)),key=lambda i:abs(vals[i]-current)); SETTINGS["refresh_rate"]=vals[(idx+direction)%len(vals)]
        elif name=="show_seconds": SETTINGS["show_seconds"]=not SETTINGS.get("show_seconds",True)
        elif name=="confirm_external": SETTINGS["confirm_external"]=not SETTINGS.get("confirm_external",True)
        elif name=="dashboard_extra": SETTINGS["dashboard_extra"]=not SETTINGS.get("dashboard_extra",True)
        elif name=="clock_style":
            vals=list(CLOCK_STYLES); idx=vals.index(SETTINGS["clock_style"]) if SETTINGS.get("clock_style") in vals else 0; SETTINGS["clock_style"]=vals[(idx+direction)%len(vals)]
        elif name=="graphics":
            vals=list(GRAPHICS_CHOICES); idx=vals.index(SETTINGS["graphics"]) if SETTINGS.get("graphics") in vals else 0; SETTINGS["graphics"]=vals[(idx+direction)%len(vals)]; apply_graphics()
        elif name=="lock_clock": SETTINGS["lock_clock"]=not SETTINGS.get("lock_clock",True)
        elif name=="notify_time":
            vals=list(NOTIFY_TIME_CHOICES); idx=vals.index(SETTINGS["notify_time"]) if SETTINGS.get("notify_time") in vals else 2; SETTINGS["notify_time"]=vals[(idx+direction)%len(vals)]
            notify("This is how long a note stays here","info")
        elif name=="hide_hints": SETTINGS["hide_hints"]=not SETTINGS.get("hide_hints",False)
        elif name=="volume":
            level=volume_get()+VOLUME_STEP*direction; SETTINGS["volume"]=0 if level>100 else 100 if level<0 else level; music_apply_volume()
        elif name=="music_dir":
            if key in (10,13,curses.KEY_ENTER):
                chosen=music_choose_location(win,SETTINGS.get("music_dir",""))
                if chosen: SETTINGS["music_dir"]=chosen
        elif name=="find_save_cookies":
            SETTINGS["find_save_cookies"]=not SETTINGS.get("find_save_cookies",False)
            if not SETTINGS["find_save_cookies"]:
                try: FIND_COOKIE_FILE.unlink()                   # session only: the saved cookies are removed at once
                except OSError: pass
        elif name=="show_hidden": SETTINGS["show_hidden"]=not SETTINGS.get("show_hidden",False)
        elif name=="file_icons": SETTINGS["file_icons"]=not SETTINGS.get("file_icons",True)
        elif name=="process_sort":
            vals=["memory","cpu","pid"]; idx=vals.index(SETTINGS["process_sort"]) if SETTINGS.get("process_sort") in vals else 0; SETTINGS["process_sort"]=vals[(idx+direction)%len(vals)]
        elif name=="confirm_kill": SETTINGS["confirm_kill"]=not SETTINGS.get("confirm_kill",True)
        elif name=="week_start": SETTINGS["week_start"]="sunday" if SETTINGS.get("week_start","monday")=="monday" else "monday"
        elif name=="package_list":
            vals=[50,100,200,500]; idx=vals.index(SETTINGS["package_list"]) if SETTINGS.get("package_list") in vals else 1; SETTINGS["package_list"]=vals[(idx+direction)%len(vals)]
        elif name in ("sleep_after","lock_after"):
            idle_cycle(name,direction)
        elif name=="find_results":
            vals=[5,10,15,20,30,50]; idx=vals.index(SETTINGS["find_results"]) if SETTINGS.get("find_results") in vals else 1; SETTINGS["find_results"]=vals[(idx+direction)%len(vals)]
        elif name=="reset":
            if key in (10,13,curses.KEY_ENTER):
                safe_add(win,h-3,2," "*max(0,w-4),1); safe_add(win,h-2,2," "*max(0,w-4),1)
                if prompt(win,"Reset all settings to default? y/N: ").strip().lower()=="y":
                    SETTINGS.update(DEFAULT_SETTINGS); theme_name=SETTINGS["theme"]; refresh_theme_pairs(); apply_timezone(); apply_graphics()
        elif name=="lock_password":
            if key in (10,13,curses.KEY_ENTER): notice=manage_lock_password(win)
        elif name=="system_time":
            value=prompt(win,"System time YYYY-MM-DD HH:MM:SS (blank cancels): ").strip()
            if value: run_external(win,"sudo timedatectl set-time "+shlex.quote(value))
        save_settings()


def save_settings():
    SETTINGS["theme"]=theme_name; curses.init_pair(2,curses.COLOR_BLACK,THEMES[theme_name]["accent"])
    try: (CONFIG/"settings.json").write_text(json.dumps(SETTINGS,indent=2),encoding="utf-8")
    except OSError as error: notify(f"Settings could not be saved: {error.strerror or error}", "alert")      # the change still works until VTOS is closed


def load_settings():
    global theme_name
    try:
        data=json.loads((CONFIG/"settings.json").read_text(encoding="utf-8"))
        if isinstance(data,dict): SETTINGS.update({k:v for k,v in data.items() if k in SETTINGS})
    except Exception:
        try:
            old=(CONFIG/"settings.txt").read_text().strip()
            if old in THEMES: SETTINGS["theme"]=old
        except Exception: pass
    for key,default in DEFAULT_SETTINGS.items():   # wrong types in a hand-edited file would crash later
        value=SETTINGS.get(key)
        if isinstance(default,bool): ok=isinstance(value,bool)
        elif isinstance(default,(int,float)): ok=isinstance(value,(int,float)) and not isinstance(value,bool)
        else: ok=isinstance(value,str)
        if not ok: SETTINGS[key]=default
    if not 0.25<=float(SETTINGS["refresh_rate"])<=10: SETTINGS["refresh_rate"]=1
    try: time.strftime(SETTINGS["date_format"])
    except Exception: SETTINGS["date_format"]="%d.%m.%Y"
    if SETTINGS["theme"] not in THEMES: SETTINGS["theme"]="cyan"
    if SETTINGS["time_format"] not in ("12h","24h"): SETTINGS["time_format"]="24h"
    if SETTINGS.get("process_sort") not in ("memory","cpu","pid"): SETTINGS["process_sort"]="memory"
    if SETTINGS.get("week_start") not in ("monday","sunday"): SETTINGS["week_start"]="monday"
    if SETTINGS.get("clock_style") not in CLOCK_STYLES: SETTINGS["clock_style"]="blocks"
    if SETTINGS.get("graphics") not in GRAPHICS_CHOICES: SETTINGS["graphics"]="auto"
    if SETTINGS.get("image_style") not in [k for k, _ in IMAGE_STYLES]: SETTINGS["image_style"]="unicode_color"
    if SETTINGS.get("video_fps") not in VIDEO_FPS_CHOICES: SETTINGS["video_fps"]=12
    if SETTINGS.get("notify_time") not in NOTIFY_TIME_CHOICES: SETTINGS["notify_time"]=8
    try: SETTINGS["volume"]=max(0,min(100,int(SETTINGS.get("volume",80))))
    except (TypeError,ValueError): SETTINGS["volume"]=80
    if SETTINGS.get("package_list") not in (50,100,200,500): SETTINGS["package_list"]=100
    if SETTINGS.get("find_color") not in FIND_COLORS: SETTINGS["find_color"]="theme"
    if SETTINGS.get("find_results") not in (5,10,15,20,30,50): SETTINGS["find_results"]=10
    for idle_key,idle_default in (("sleep_after",5),("lock_after",10)):
        if SETTINGS.get(idle_key) not in IDLE_CHOICES: SETTINGS[idle_key]=idle_default
    if idle_rank(SETTINGS["sleep_after"])>idle_rank(SETTINGS["lock_after"]): SETTINGS["sleep_after"]=SETTINGS["lock_after"]   # sleep time <= lock time
    theme_name=SETTINGS["theme"]; refresh_theme_pairs(); apply_timezone(); apply_graphics()


# ─────────────────────────────────────────────
# Power menu
# ─────────────────────────────────────────────

def reboot_vtos(win):
    # Full restart of VTOS: the program is started again from the beginning (boot screen, lock screen, fresh state).
    try: curses.endwin()
    except Exception: pass
    try:
        sys.stdout.flush()
        os.execv(sys.executable, [sys.executable] + sys.argv)
    except Exception:
        try:
            subprocess.Popen([sys.executable] + sys.argv)
        except Exception: pass
        sys.exit(0)


def power_app(win):
    options=[("Return to menu",None),("Lock screen","lock"),("Reboot VTOS","reboot_vtos"),("Shutdown VTOS","exit")]
    selected=0
    while True:
        win.erase(); h,w=win.getmaxyx(); center(win,3,"POWER OPTIONS",accent())
        for i,(label,_) in enumerate(options): center(win,6+i,label,2 if i==selected else 1)
        hint_center(win,h-3,"↑↓ select │ Enter confirm │ q return",5); win.refresh(); key=timed_key(win)
        if key in (ord("q"),27): return None
        elif key==curses.KEY_UP: selected=(selected-1)%len(options)
        elif key==curses.KEY_DOWN: selected=(selected+1)%len(options)
        elif key in (10,13,curses.KEY_ENTER):
            action=options[selected][1]
            if action is None: return None
            return action


# ─────────────────────────────────────────────
# Additional applications (2.2)
# ─────────────────────────────────────────────

def timer_app(win):
    # The timer state lives in TIMER: closing the app does not stop it. When it ends, a note appears in the top bar
    # (home screen and every app) and the screen wakes up if it was asleep.
    try: win.keypad(True)
    except Exception: pass
    presets=[("1 minute",60),("5 minutes",300),("10 minutes",600),("15 minutes",900),("25 minutes (focus)",1500),("Custom (minutes)",None)]
    selected=0
    while True:
        timer_poll()
        state=TIMER["state"]
        if state=="running": TIMER["left"]=max(0.0,TIMER["end_at"]-time.monotonic())
        left=TIMER["left"]; total=TIMER["total"]
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," TIMER ",accent())
        if state=="idle":
            hint_add(win,2,2,"↑↓ select │ ENTER start │ q return",5)
            for i,(label,_) in enumerate(presets): pointer_line(win,4+i,3,label,i==selected)
        else:
            rem=int(left)+(1 if left>int(left) else 0)
            hh,rem=divmod(rem,3600); mm,ss=divmod(rem,60)
            center(win,4,f"{hh:02d}:{mm:02d}:{ss:02d}",accent())
            center(win,6,bar(total-left,total,30),accent())
            label,col={"running":("RUNNING",4),"paused":("PAUSED",5),"finished":("TIME IS UP!",6)}[state]
            center(win,8,label,col)
            hint="SPACE pause │ r reset │ q return (the timer keeps running)" if state=="running" else ("SPACE resume │ r reset │ q return" if state=="paused" else "r / ENTER new timer │ q return")
            hint_center(win,11,hint,5)
        win.refresh()
        win.timeout(100 if state=="running" else max(250,int(1000*SETTINGS.get("refresh_rate",1))))
        try: k=win.getch()
        finally: win.timeout(-1)
        if k in (ord('q'),27):
            if TIMER["state"]=="finished": TIMER.update(state="idle",left=0.0)
            return
        if state=="idle":
            if k==curses.KEY_UP: selected=max(0,selected-1)
            elif k==curses.KEY_DOWN: selected=min(len(presets)-1,selected+1)
            elif k in (10,13,curses.KEY_ENTER):
                secs=presets[selected][1]
                if secs is None:
                    try: minutes=float(prompt(win,"Minutes (e.g. 7 or 2.5): ").strip().replace(",","."))
                    except ValueError: continue
                    if not (0<minutes<=1440): continue
                    secs=int(minutes*60)
                if secs<=0: continue
                TIMER.update(state="running",total=secs,left=float(secs),end_at=time.monotonic()+secs)
        elif state=="running":
            if k==ord(' '): TIMER.update(state="paused",left=max(0.0,TIMER["end_at"]-time.monotonic()))
            elif k==ord('r'): TIMER.update(state="idle",left=0.0)
        elif state=="paused":
            if k==ord(' '): TIMER.update(state="running",end_at=time.monotonic()+TIMER["left"])
            elif k==ord('r'): TIMER.update(state="idle",left=0.0)
        elif state=="finished":
            if k in (ord('r'),10,13,curses.KEY_ENTER): TIMER.update(state="idle",left=0.0)


WORLD_ZONES=["UTC","Europe/Kyiv","Europe/London","Europe/Berlin","America/New_York","America/Chicago","America/Los_Angeles","Asia/Dubai","Asia/Kolkata","Asia/Shanghai","Asia/Tokyo","Australia/Sydney"]

def world_clock_app(win):
    try: win.keypad(True)
    except Exception: pass
    try: from zoneinfo import ZoneInfo
    except Exception: ZoneInfo=None
    offset=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," WORLD CLOCK ",accent())
        fmt=clock_format(); rows=[]
        try:
            local=datetime_module.datetime.now().astimezone()
            rows.append((f"{'Local (VTOS)':<22} {local.strftime(fmt):<12} UTC{local.strftime('%z')[:3]}:{local.strftime('%z')[3:]}  {local.strftime('%a %d.%m')}",accent()))
        except Exception: rows.append(("Local (VTOS)        unavailable",6))
        for zone in WORLD_ZONES:
            try:
                if ZoneInfo is None: raise RuntimeError
                now=datetime_module.datetime.now(ZoneInfo(zone)); z=now.strftime('%z')
                rows.append((f"{zone:<22} {now.strftime(fmt):<12} UTC{z[:3]}:{z[3:]}  {now.strftime('%a %d.%m')}",1))
            except Exception: rows.append((f"{zone:<22} n/a (tz data not found)",6))
        visible=max(1,h-6+hg(2)); offset=max(0,min(offset,max(0,len(rows)-visible)))
        for i,(line,col) in enumerate(rows[offset:offset+visible]): safe_add(win,2+i,2,line[:w-4],col)
        hint_add(win,h-2,2,"↑↓ scroll │ q return",5); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max(0,len(rows)-visible),offset+1)


TODO_FILE=DATA/"todo.json"

def todo_app(win):
    try: win.keypad(True)
    except Exception: pass
    try:
        data=json.loads(TODO_FILE.read_text(encoding="utf-8"))
        tasks=[{"text":str(t.get("text","")),"done":bool(t.get("done",False))} for t in data if isinstance(t,dict)] if isinstance(data,list) else []
    except Exception: tasks=[]
    def save():
        try: TODO_FILE.write_text(json.dumps(tasks,indent=2,ensure_ascii=False),encoding="utf-8")
        except Exception: pass
    selected=0; offset=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," TO-DO ",accent())
        hint_add(win,1,2,"↑↓ select │ a add │ SPACE/ENTER done │ d delete │ c clear done │ q return",5)
        visible=max(1,h-6); selected=max(0,min(selected,len(tasks)-1)) if tasks else 0
        if selected<offset: offset=selected
        if selected>=offset+visible: offset=selected-visible+1
        if not tasks: safe_add(win,3,3,"No tasks yet. Press a to add one.",1)
        for i,t in enumerate(tasks[offset:offset+visible]):
            idx=i+offset; mark="[x]" if t["done"] else "[ ]"
            pointer_line(win,3+i,2,f"{mark} {t['text']}"[:w-8],idx==selected,4 if t["done"] else 1)
        done=sum(1 for t in tasks if t["done"])
        safe_add(win,h-2,2,f"{done}/{len(tasks)} done",4); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: selected=max(0,selected-1)
        elif key==curses.KEY_DOWN: selected=min(max(0,len(tasks)-1),selected+1)
        elif key==ord('a'):
            text=prompt(win,"New task: ").strip()
            if text: tasks.append({"text":text,"done":False}); selected=len(tasks)-1; save()
        elif key in (ord(' '),10,13,curses.KEY_ENTER) and tasks:
            tasks[selected]["done"]=not tasks[selected]["done"]; save()
        elif key==ord('d') and tasks:
            if prompt(win,f"Delete '{tasks[selected]['text'][:30]}'? y/N: ").strip().lower()=="y":
                tasks.pop(selected); save()
        elif key==ord('c') and any(t["done"] for t in tasks):
            if prompt(win,"Remove all completed tasks? y/N: ").strip().lower()=="y":
                tasks[:]=[t for t in tasks if not t["done"]]; save()


UNIT_CATEGORIES={
    "Length":{"mm":0.001,"cm":0.01,"m":1.0,"km":1000.0,"in":0.0254,"ft":0.3048,"yd":0.9144,"mi":1609.344},
    "Mass":{"mg":1e-6,"g":0.001,"kg":1.0,"t":1000.0,"oz":0.028349523125,"lb":0.45359237},
    "Data":{"B":1.0,"KiB":1024.0,"MiB":1024.0**2,"GiB":1024.0**3,"TiB":1024.0**4},
    "Speed":{"m/s":1.0,"km/h":1/3.6,"mph":0.44704,"kn":1852/3600},
    "Time":{"s":1.0,"min":60.0,"h":3600.0,"day":86400.0,"week":604800.0},
    "Temperature":{"C":None,"F":None,"K":None},
}

def convert_units(category,value,unit,units):
    if category=="Temperature":
        celsius={"C":value,"F":(value-32)*5/9,"K":value-273.15}[unit]
        return {"C":celsius,"F":celsius*9/5+32,"K":celsius+273.15}
    base=value*units[unit]
    return {name:base/factor for name,factor in units.items()}

def converter_app(win):
    try: win.keypad(True)
    except Exception: pass
    cats=list(UNIT_CATEGORIES); selected=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," UNIT CONVERTER ",accent())
        hint_add(win,2,2,"↑↓ select category │ ENTER open │ q return",5)
        for i,c in enumerate(cats): pointer_line(win,4+i,3,c,i==selected)
        win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: selected=(selected-1)%len(cats)
        elif key==curses.KEY_DOWN: selected=(selected+1)%len(cats)
        elif key in (10,13,curses.KEY_ENTER):
            cat=cats[selected]; units=UNIT_CATEGORIES[cat]; lookup={u.lower():u for u in units}; results=[]; message=""
            while True:
                win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2,f" UNIT CONVERTER — {cat} ",accent())
                safe_add(win,2,2,"Units: "+", ".join(units),5); hint_add(win,3,2,"Enter a value and unit, e.g. 10 "+next(iter(units)),5)
                for i,line in enumerate(results[:max(0,h-9)]): safe_add(win,5+i,3,line,1)
                if message: safe_add(win,h-4,2,message,6)
                text=prompt(win,"Value and unit (q = back): ").strip()
                if text.lower()=="q" or PROMPT_CANCELLED: break
                if not text: continue
                parts=text.replace(",",".").split()
                try:
                    if len(parts)==2: raw,unit_text=parts
                    elif len(parts)==1:
                        raw=parts[0].rstrip("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ/"); unit_text=parts[0][len(raw):]
                    else: raise ValueError("Use: <value> <unit>")
                    value=float(raw)
                    if unit_text.lower() not in lookup: raise ValueError(f"Unknown unit '{unit_text}'")
                    unit=lookup[unit_text.lower()]
                    if cat=="Temperature" and unit=="K" and value<0: raise ValueError("Kelvin cannot be negative")
                    converted=convert_units(cat,value,unit,units)
                    results=[f"{value:g} {unit} ="]+[f"   {v:.8g} {name}" for name,v in converted.items() if name!=unit]; message=""
                except ValueError as e: message=str(e)[:w-4]

PASSWORD_SYMBOLS="!@#$%^&*()-_=+[]{};:,.?/"

def password_app(win):
    import secrets, string
    try: win.keypad(True)
    except Exception: pass
    length=16; opts={"lower":True,"upper":True,"digits":True,"symbols":True,"similar":False}
    labels=[("Length","length"),("Lowercase a-z","lower"),("Uppercase A-Z","upper"),("Digits 0-9","digits"),("Symbols","symbols"),("Exclude similar (0 O 1 l I)","similar")]
    selected=0; passwords=[]
    def generate():
        pools=[]
        for key,chars in (("lower",string.ascii_lowercase),("upper",string.ascii_uppercase),("digits",string.digits),("symbols",PASSWORD_SYMBOLS)):
            if opts[key]:
                if opts["similar"]: chars="".join(c for c in chars if c not in "0O1lI")
                pools.append(chars)
        rng=secrets.SystemRandom(); out=[]
        for _ in range(6):
            chars=[rng.choice(p) for p in pools]; allchars="".join(pools)
            chars+=[rng.choice(allchars) for _ in range(length-len(chars))]
            rng.shuffle(chars); out.append("".join(chars))
        return out
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," PASSWORD GENERATOR ",accent())
        hint_add(win,2,2,"↑↓ select │ ←→ change │ g / ENTER generate │ q return",5)
        for i,(label,key) in enumerate(labels):
            value=length if key=="length" else ("On" if opts[key] else "Off")
            safe_add(win,4+i,3,f"{label:<30}: {value}",2 if i==selected else 1)
        for i,p in enumerate(passwords): safe_add(win,12+i,3,p,accent())
        win.refresh(); k=timed_key(win)
        if k in (ord('q'),27): return
        elif k==curses.KEY_UP: selected=max(0,selected-1)
        elif k==curses.KEY_DOWN: selected=min(len(labels)-1,selected+1)
        elif k in (curses.KEY_LEFT,curses.KEY_RIGHT,ord(' ')):
            key=labels[selected][1]; direction=-1 if k==curses.KEY_LEFT else 1
            if key=="length": length=max(8,min(64,length+direction))
            else:
                opts[key]=not opts[key]
                if not any(opts[x] for x in ("lower","upper","digits","symbols")): opts["lower"]=True
        elif k in (ord('g'),10,13,curses.KEY_ENTER): passwords=generate()


def hex_viewer_app(win, preset=None):
    try: win.keypad(True)
    except Exception: pass
    raw=str(preset) if preset is not None else prompt(win,"File path: ").strip()
    if not raw: return
    path=Path(raw).expanduser()
    if not path.is_absolute(): path=Path.cwd()/path
    limit=1024*1024
    try:
        with path.open("rb") as f: data=f.read(limit)
        size=path.stat().st_size
    except Exception as e:
        win.erase(); center(win,4,f"Cannot open: {e}",6); wait_key(win); return
    offset=0
    while True:
        win.erase(); h,w=win.getmaxyx(); per=16 if w>=82 else 8
        safe_add(win,0,2,f" HEX VIEWER — {path.name} ",accent())
        note=f"{size} bytes" + (f" (showing first {limit})" if size>limit else "")
        safe_add(win,1,2,note,5)
        total_rows=max(1,(len(data)+per-1)//per); visible=max(1,h-5+hg(1)); offset=max(0,min(offset,max(0,total_rows-visible)))
        for i in range(visible):
            r=offset+i
            if r>=total_rows: break
            chunk=data[r*per:(r+1)*per]
            hexpart=" ".join(f"{b:02x}" for b in chunk)
            ascii_part="".join(chr(b) if 32<=b<127 else "." for b in chunk)
            safe_add(win,3+i,2,f"{r*per:08x}  {hexpart:<{per*3-1}}  |{ascii_part}|",1)
        draw_scrollbar(win,3,visible,offset,visible,total_rows)
        hint_add(win,h-1,2,"↑↓ scroll │ PgUp/PgDn │ Home/End │ q return",5); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max(0,total_rows-visible),offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max(0,total_rows-visible),offset+visible)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-visible)
        elif key==curses.KEY_HOME: offset=0
        elif key==curses.KEY_END: offset=max(0,total_rows-visible)


# ─────────────────────────────────────────────
# Pictures (2.2): PNG / JPEG shown as ASCII art or as Unicode blocks
# ─────────────────────────────────────────────
# Decoding order: Pillow (if installed) -> the built-in PNG / JPEG decoders (no extra programs needed) -> ffmpeg / ImageMagick.
# The picture is reduced to the terminal grid: one picture pixel = one character cell. Styles (chosen when a picture is opened):
#   ASCII art colored / one color: letters of a brightness ramp  ( .,:;-=+*oO#%@ )
#   Unicode blocks colored: every pixel is a whole block █ in the color of the pixel (photos become strongly compressed)
#   Unicode shades one color: ░ ▒ ▓ █ by brightness

IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".jpe", ".jfif"}
IMAGE_OTHER_EXTS = {".gif", ".bmp", ".webp", ".tif", ".tiff", ".ppm", ".pgm", ".pbm"}      # need Pillow, ffmpeg or ImageMagick
IMAGE_MAX_BYTES = 80_000_000
IMAGE_MAX_SIDE = 480            # decoded pictures are reduced to this size (the terminal grid is much smaller)
IMAGE_CELL_ASPECT = 2.0         # a terminal cell is about twice as high as wide
IMAGE_STYLES = [("ascii_color", "ASCII art, colored letters"),
                ("ascii_mono", "ASCII art, one color"),
                ("unicode_color", "Unicode blocks █, colored"),
                ("unicode_shades", "Unicode shades ░▒▓█, one color")]
IMAGE_RAMP = " .,:;-=+*oO#%@"
IMAGE_SHADES = " ░▒▓█"
IMAGE_BACKENDS = ("pillow", "pure", "external")
IMAGE_STATE = {"pairs": {}, "next": 40, "basic": False, "full": False}      # "full": full-screen mode of pictures and videos


def image_sniff(data):
    if data[:8] == b"\x89PNG\r\n\x1a\n": return "png"
    if data[:3] == b"\xff\xd8\xff": return "jpeg"
    return None


def is_image_path(path):
    # By content (PNG / JPEG signature) or, for other formats, by extension.
    try:
        with path.open("rb") as handle: head = handle.read(8)
    except OSError:
        return False
    return image_sniff(head) is not None or path.suffix.lower() in IMAGE_OTHER_EXTS


# ---------- PNG ----------

def _png_unfilter(raw, start, rowbytes, rows, bpp):
    prev = bytearray(rowbytes); pos = start
    for _ in range(rows):
        kind = raw[pos]; line = bytearray(raw[pos + 1:pos + 1 + rowbytes]); pos += 1 + rowbytes
        if len(line) < rowbytes: line += bytes(rowbytes - len(line))
        if kind == 1:
            for i in range(bpp, rowbytes): line[i] = (line[i] + line[i - bpp]) & 255
        elif kind == 2:
            line = bytearray((a + b) & 255 for a, b in zip(line, prev))
        elif kind == 3:
            for i in range(rowbytes):
                left = line[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + ((left + prev[i]) >> 1)) & 255
        elif kind == 4:
            for i in range(rowbytes):
                a = line[i - bpp] if i >= bpp else 0; b = prev[i]; c = prev[i - bpp] if i >= bpp else 0
                p = a + b - c; pa = abs(p - a); pb = abs(p - b); pc = abs(p - c)
                line[i] = (line[i] + (a if pa <= pb and pa <= pc else b if pb <= pc else c)) & 255
        elif kind != 0:
            raise ValueError("damaged PNG data (bad filter)")
        prev = line
        yield line


def png_decode(data):
    # Returns (width, height, RGB bytes). Handles every color type / bit depth, interlacing; transparency is shown over black.
    if data[:8] != b"\x89PNG\r\n\x1a\n": raise ValueError("this is not a PNG file")
    pos = 8; header = None; palette = []; trans = b""; idat = []
    while pos + 8 <= len(data):
        length, kind = struct.unpack(">I4s", data[pos:pos + 8]); body = data[pos + 8:pos + 8 + length]; pos += 12 + length
        if kind == b"IHDR": header = struct.unpack(">IIBBBBB", body[:13])
        elif kind == b"PLTE": palette = [bytes(body[i:i + 3]) for i in range(0, len(body) - 2, 3)]
        elif kind == b"tRNS": trans = body
        elif kind == b"IDAT": idat.append(body)
        elif kind == b"IEND": break
    if not header or not idat: raise ValueError("damaged PNG file")
    width, height, depth, ctype, _, _, interlace = header
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(ctype)
    if not channels or depth not in (1, 2, 4, 8, 16) or width < 1 or height < 1: raise ValueError("unsupported PNG variant")
    if width * height > 150_000_000: raise ValueError("the picture is too large")
    bits = channels * depth; bpp = max(1, bits // 8)
    limit = ((width * bits + 7) // 8 + 2) * height * 2 + 4096          # the unpacked data cannot be bigger than the picture (a "bomb" is stopped)
    unpacker = zlib.decompressobj(); raw = unpacker.decompress(b"".join(idat), limit)
    if unpacker.unconsumed_tail: raise ValueError("damaged PNG data (more data than the picture needs)")
    key_rgb = key_gray = None
    if ctype == 2 and len(trans) >= 6: key_rgb = tuple((v >> 8) if depth == 16 else (v & 255) for v in struct.unpack(">3H", trans[:6]))
    elif ctype == 0 and len(trans) >= 2:
        value = struct.unpack(">H", trans[:2])[0]; key_gray = (value >> 8) if depth == 16 else value
    pal = []
    for i in range(256):
        color = palette[i] if i < len(palette) else b"\x00\x00\x00"
        alpha = trans[i] if ctype == 3 and i < len(trans) else 255
        pal.append(color if alpha == 255 else bytes(c * alpha // 255 for c in color))

    def to_rgb(row, count):
        if depth == 16: row = row[0::2]
        if depth < 8:
            per = 8 // depth; mask = (1 << depth) - 1; samples = []
            for byte in row:
                for k in range(per): samples.append((byte >> (8 - depth * (k + 1))) & mask)
            samples = samples[:count]
            if ctype == 0:
                scale = 255 // mask; out = bytearray(count * 3); gray = bytes(0 if s == key_gray else s * scale for s in samples)
                out[0::3] = gray; out[1::3] = gray; out[2::3] = gray
                return out
            out = bytearray()
            for s in samples: out += pal[s]
            return out
        if ctype == 2:
            out = bytearray(row[:count * 3])
            if key_rgb:                                            # the "transparent color": shown as black, like other transparency
                for i in range(count):
                    if out[3 * i] == key_rgb[0] and out[3 * i + 1] == key_rgb[1] and out[3 * i + 2] == key_rgb[2]: out[3 * i:3 * i + 3] = b"\x00\x00\x00"
            return out
        if ctype == 0:
            out = bytearray(count * 3); gray = row[:count]
            if key_gray is not None and depth >= 8: gray = bytes(0 if v == key_gray else v for v in gray)
            out[0::3] = gray; out[1::3] = gray; out[2::3] = gray
            return out
        if ctype == 3:
            out = bytearray()
            for s in row[:count]: out += pal[s]
            return out
        out = bytearray(count * 3)
        if ctype == 4:
            gray = row[0::2]; alpha = row[1::2]
            value = gray if alpha.count(255) == len(alpha) else bytes(g * a // 255 for g, a in zip(gray, alpha))
            out[0::3] = value; out[1::3] = value; out[2::3] = value
            return out
        red, green, blue, alpha = row[0::4], row[1::4], row[2::4], row[3::4]
        if alpha.count(255) != len(alpha):
            red = bytes(c * a // 255 for c, a in zip(red, alpha)); green = bytes(c * a // 255 for c, a in zip(green, alpha))
            blue = bytes(c * a // 255 for c, a in zip(blue, alpha))
        out[0::3] = red; out[1::3] = green; out[2::3] = blue
        return out

    if not interlace:
        rowbytes = (width * bits + 7) // 8
        rgb = bytearray()
        for line in _png_unfilter(raw, 0, rowbytes, height, bpp): rgb += to_rgb(line, width)
        return width, height, bytes(rgb)
    rgb = bytearray(width * height * 3); start = 0
    for x0, y0, dx, dy in ((0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)):
        pw = (width - x0 + dx - 1) // dx; ph = (height - y0 + dy - 1) // dy
        if pw <= 0 or ph <= 0: continue
        rowbytes = (pw * bits + 7) // 8
        for r, line in enumerate(_png_unfilter(raw, start, rowbytes, ph, bpp)):
            pixels = to_rgb(line, pw); base = (y0 + r * dy) * width
            for i in range(pw):
                index = (base + x0 + i * dx) * 3; rgb[index:index + 3] = pixels[i * 3:i * 3 + 3]
        start += (rowbytes + 1) * ph
    return width, height, bytes(rgb)


# ---------- JPEG (baseline, extended sequential and progressive Huffman) ----------

JPEG_ZIGZAG = [0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
               35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63]


class _JpegHuff:
    def __init__(self, counts, symbols):
        lut = [0] * 65536; code = 0; k = 0
        for length in range(1, 17):
            for _ in range(counts[length - 1]):
                if k >= len(symbols) or code >= (1 << length): raise ValueError("damaged JPEG (Huffman table)")
                low = code << (16 - length); high = (code + 1) << (16 - length)
                lut[low:high] = [(length << 8) | symbols[k]] * (high - low)
                code += 1; k += 1
            code <<= 1
        self.lut = lut


class _JpegBits:
    __slots__ = ("d", "p", "buf", "n")

    def __init__(self, data): self.d = data; self.p = 0; self.buf = 0; self.n = 0

    def fill(self):
        d = self.d; p = self.p; n = self.n; buf = self.buf & ((1 << n) - 1); size = len(d)
        while n < 32:
            buf = (buf << 8) | (d[p] if p < size else 0); p += 1; n += 8
        self.buf = buf; self.n = n; self.p = p

    def bits(self, k):
        if k == 0: return 0
        if self.n < k: self.fill()
        self.n -= k
        return (self.buf >> self.n) & ((1 << k) - 1)


def _jpeg_symbol(br, huff):
    if br.n < 16: br.fill()
    entry = huff.lut[(br.buf >> (br.n - 16)) & 0xFFFF]
    if not entry: raise ValueError("damaged JPEG (bad code)")
    br.n -= entry >> 8
    return entry & 255


def _jpeg_extend(br, size):
    value = br.bits(size)
    return value if value >= (1 << (size - 1)) else value - (1 << size) + 1


def _jpeg_scan(frame, scan, ss, se, ah, al, segments, restart):
    # scan: list of (component, dc table, ac table). Decodes one scan into the coefficient arrays of the components.
    progressive = frame["progressive"]
    br = _JpegBits(segments[0] if segments else b""); seg_index = 0
    preds = [0] * len(scan); state = {"eob": 0}
    p1 = 1 << al; m1 = -1 << al

    def unit(si, offset):
        comp, dc, ac = scan[si]; coefs = comp["coefs"]
        if not progressive:
            size = _jpeg_symbol(br, dc)
            preds[si] += _jpeg_extend(br, size) if size else 0
            coefs[offset] = preds[si]
            k = 1
            while k < 64:
                rs = _jpeg_symbol(br, ac); s = rs & 15; r = rs >> 4
                if s == 0:
                    if r == 15: k += 16; continue
                    break
                k += r
                if k > 63: break
                coefs[offset + k] = _jpeg_extend(br, s); k += 1
            return
        if ss == 0:                                           # DC scan
            if ah == 0:
                size = _jpeg_symbol(br, dc)
                preds[si] += _jpeg_extend(br, size) if size else 0
                coefs[offset] = preds[si] * p1
            elif br.bits(1): coefs[offset] |= p1
            return
        if ah == 0:                                           # AC, first pass
            if state["eob"] > 0: state["eob"] -= 1; return
            k = ss
            while k <= se:
                rs = _jpeg_symbol(br, ac); s = rs & 15; r = rs >> 4
                if s == 0:
                    if r < 15:
                        state["eob"] = (1 << r) - 1
                        if r: state["eob"] += br.bits(r)
                        break
                    k += 16; continue
                k += r
                if k > 63: break
                coefs[offset + k] = _jpeg_extend(br, s) * p1; k += 1
            return
        k = ss                                                # AC, refinement pass
        if state["eob"] <= 0:
            while k <= se:
                rs = _jpeg_symbol(br, ac); s = rs & 15; r = rs >> 4; value = 0
                if s:
                    value = p1 if br.bits(1) else m1
                elif r != 15:
                    state["eob"] = 1 << r
                    if r: state["eob"] += br.bits(r)
                    break
                while k <= se:
                    c = coefs[offset + k]
                    if c != 0:
                        if br.bits(1) and (c & p1) == 0: coefs[offset + k] = c + p1 if c >= 0 else c + m1
                    else:
                        r -= 1
                        if r < 0: break
                    k += 1
                if value and k <= se: coefs[offset + k] = value
                k += 1
        if state["eob"] > 0:
            while k <= se:
                c = coefs[offset + k]
                if c != 0 and br.bits(1) and (c & p1) == 0: coefs[offset + k] = c + p1 if c >= 0 else c + m1
                k += 1
            state["eob"] -= 1

    def restart_now():
        nonlocal br, seg_index
        seg_index += 1
        br = _JpegBits(segments[seg_index] if seg_index < len(segments) else b"")
        for i in range(len(preds)): preds[i] = 0
        state["eob"] = 0

    counter = 0
    if len(scan) == 1:
        comp = scan[0][0]
        across = -(-(-(-frame["width"] * comp["h"] // frame["hmax"])) // 8); down = -(-(-(-frame["height"] * comp["v"] // frame["vmax"])) // 8)
        for by in range(down):
            for bx in range(across):
                if restart and counter and counter % restart == 0: restart_now()
                unit(0, (by * comp["bw"] + bx) * 64); counter += 1
    else:
        for my in range(frame["mcuy"]):
            for mx in range(frame["mcux"]):
                if restart and counter and counter % restart == 0: restart_now()
                for si, (comp, _, _) in enumerate(scan):
                    for vy in range(comp["v"]):
                        for vx in range(comp["h"]):
                            unit(si, ((my * comp["v"] + vy) * comp["bw"] + mx * comp["h"] + vx) * 64)
                counter += 1


def _jpeg_basis(n):
    return [[(math.sqrt(0.5) if u == 0 else 1.0) / 2 * math.cos((2 * x + 1) * u * math.pi / (2 * n)) for u in range(n)] for x in range(n)]


def _jpeg_plane(comp, quant, n):
    # Inverse DCT of every block at 1/1, 1/2, 1/4 or 1/8 size (n = 8, 4, 2, 1 output pixels per block side).
    bw, bh, coefs = comp["bw"], comp["bh"], comp["coefs"]
    plane = [bytearray(bw * n) for _ in range(bh * n)]
    basis = _jpeg_basis(n) if n > 1 else None
    entries = [(k, JPEG_ZIGZAG[k] >> 3, JPEG_ZIGZAG[k] & 7) for k in range(64) if (JPEG_ZIGZAG[k] >> 3) < n and (JPEG_ZIGZAG[k] & 7) < n]
    for by in range(bh):
        rows = plane[by * n:(by + 1) * n]
        for bx in range(bw):
            offset = (by * bw + bx) * 64
            dc = coefs[offset] * quant[0] / 8 + 128
            if n == 1 or not any(coefs[offset + 1:offset + 64]):
                value = 0 if dc < 0 else 255 if dc > 255 else int(dc + 0.5)
                for row in rows: row[bx * n:(bx + 1) * n] = bytes([value]) * n
                continue
            grid = [[0.0] * n for _ in range(n)]
            for k, v, u in entries: grid[v][u] = coefs[offset + k] * quant[k]
            temp = [[sum(grid[v][u] * bx_row[u] for u in range(n)) for bx_row in basis] for v in range(n)]
            for y in range(n):
                by_row = basis[y]; out = bytearray(n)
                for x in range(n):
                    t = int(sum(by_row[v] * temp[v][x] for v in range(n)) + 128.5)
                    out[x] = 0 if t < 0 else 255 if t > 255 else t
                rows[y][bx * n:(bx + 1) * n] = out
    return plane


def jpeg_decode(data, want=IMAGE_MAX_SIDE):
    # Returns (width, height, RGB bytes), reduced by 1/2, 1/4 or 1/8 when the picture is much bigger than `want`.
    if data[:2] != b"\xff\xd8": raise ValueError("this is not a JPEG file")
    pos = 2; quant = {}; dc_tabs = {}; ac_tabs = {}; restart = 0; frame = None; adobe = None; size = len(data)
    while pos + 4 <= size:
        if data[pos] != 0xFF: pos += 1; continue
        marker = data[pos + 1]
        if marker == 0xFF: pos += 1; continue
        if marker in (0xD8, 0x01) or 0xD0 <= marker <= 0xD7: pos += 2; continue
        if marker == 0xD9: break
        length = struct.unpack(">H", data[pos + 2:pos + 4])[0]; seg = data[pos + 4:pos + 2 + length]; pos += 2 + length
        if marker == 0xDB:
            while seg:
                precision = seg[0] >> 4; table = seg[0] & 15; count = 128 if precision else 64
                quant[table] = list(struct.unpack(">64H" if precision else "64B", seg[1:1 + count])); seg = seg[1 + count:]
        elif marker in (0xC0, 0xC1, 0xC2):
            precision, height, width, count = struct.unpack(">BHHB", seg[:6])
            if precision != 8 or width < 1 or height < 1: raise ValueError("unsupported JPEG (not 8 bit or no height)")
            comps = [{"id": seg[6 + 3 * i], "h": seg[7 + 3 * i] >> 4, "v": seg[7 + 3 * i] & 15, "tq": seg[8 + 3 * i]} for i in range(count)]
            hmax = max(c["h"] for c in comps); vmax = max(c["v"] for c in comps)
            mcux = -(-width // (8 * hmax)); mcuy = -(-height // (8 * vmax))
            if width * height > 150_000_000: raise ValueError("the picture is too large")
            for c in comps:
                c["bw"] = mcux * c["h"]; c["bh"] = mcuy * c["v"]; c["coefs"] = array("h", [0]) * (c["bw"] * c["bh"] * 64)
            frame = {"width": width, "height": height, "comps": comps, "hmax": hmax, "vmax": vmax, "mcux": mcux, "mcuy": mcuy,
                     "progressive": marker == 0xC2}
        elif marker in (0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
            raise ValueError("this kind of JPEG (arithmetic or lossless coding) is not supported")
        elif marker == 0xC4:
            while len(seg) >= 17:
                kind = seg[0]; counts = list(seg[1:17]); total = sum(counts); symbols = list(seg[17:17 + total]); seg = seg[17 + total:]
                (ac_tabs if kind >> 4 else dc_tabs)[kind & 15] = _JpegHuff(counts, symbols)
        elif marker == 0xDD: restart = struct.unpack(">H", seg[:2])[0]
        elif marker == 0xEE and seg[:5] == b"Adobe" and len(seg) > 11: adobe = seg[11]
        elif marker == 0xDA:
            if not frame: raise ValueError("damaged JPEG (scan before frame)")
            count = seg[0]; scan = []
            for i in range(count):
                cid = seg[1 + 2 * i]; tables = seg[2 + 2 * i]
                comp = next((c for c in frame["comps"] if c["id"] == cid), None)
                if comp is None: raise ValueError("damaged JPEG (unknown component)")
                scan.append((comp, dc_tabs.get(tables >> 4), ac_tabs.get(tables & 15)))
            ss, se, ahal = seg[1 + 2 * count], seg[2 + 2 * count], seg[3 + 2 * count]
            if not frame["progressive"]: ss, se, ahal = 0, 63, 0
            segments = []; current = bytearray()
            while True:
                i = data.find(b"\xff", pos)
                if i < 0 or i + 1 >= size: current += data[pos:]; pos = size; break
                current += data[pos:i]; follow = data[i + 1]
                if follow == 0: current.append(0xFF); pos = i + 2
                elif 0xD0 <= follow <= 0xD7: segments.append(current); current = bytearray(); pos = i + 2
                elif follow == 0xFF: pos = i + 1
                else: pos = i; break
            segments.append(current)
            _jpeg_scan(frame, scan, ss, se, ahal >> 4, ahal & 15, segments, restart)
    if not frame: raise ValueError("damaged JPEG (no picture)")
    width, height, comps, hmax, vmax = frame["width"], frame["height"], frame["comps"], frame["hmax"], frame["vmax"]
    n = 8
    for candidate in (1, 2, 4, 8):
        if max(width, height) * candidate >= want * 8: n = candidate; break
    out_w = (width * n + 7) // 8; out_h = (height * n + 7) // 8
    planes = [_jpeg_plane(c, quant.get(c["tq"]) or [1] * 64, n) for c in comps]
    xmaps = [None if c["h"] == hmax else [x * c["h"] // hmax for x in range(out_w)] for c in comps]

    def row_of(index, y):
        c = comps[index]; row = planes[index][y * c["v"] // vmax]
        return bytes(row[:out_w]) if xmaps[index] is None else bytes(row[x] for x in xmaps[index])

    rgb = bytearray(out_w * out_h * 3)
    if len(comps) == 1:
        for y in range(out_h):
            gray = row_of(0, y); base = y * out_w * 3
            rgb[base:base + out_w * 3:3] = gray; rgb[base + 1:base + out_w * 3:3] = gray; rgb[base + 2:base + out_w * 3:3] = gray
    elif len(comps) == 3:
        raw_rgb = adobe == 0
        crr = [round(1.402 * (i - 128)) for i in range(256)]; cbb = [round(1.772 * (i - 128)) for i in range(256)]
        cbg = [0.344136 * (i - 128) for i in range(256)]; crg = [0.714136 * (i - 128) for i in range(256)]
        for y in range(out_h):
            a = row_of(0, y); b = row_of(1, y); c = row_of(2, y); base = y * out_w * 3
            if raw_rgb: rgb[base:base + out_w * 3:3] = a; rgb[base + 1:base + out_w * 3:3] = b; rgb[base + 2:base + out_w * 3:3] = c; continue
            red = bytearray(out_w); green = bytearray(out_w); blue = bytearray(out_w)
            for x in range(out_w):
                luma = a[x]; cb = b[x]; cr = c[x]
                t = luma + crr[cr]; red[x] = 0 if t < 0 else 255 if t > 255 else t
                t = int(luma - cbg[cb] - crg[cr] + 0.5); green[x] = 0 if t < 0 else 255 if t > 255 else t
                t = luma + cbb[cb]; blue[x] = 0 if t < 0 else 255 if t > 255 else t
            rgb[base:base + out_w * 3:3] = red; rgb[base + 1:base + out_w * 3:3] = green; rgb[base + 2:base + out_w * 3:3] = blue
    else:
        raise ValueError("this kind of JPEG (CMYK) is not supported")
    return out_w, out_h, bytes(rgb)


# ---------- other decoders and the entry point ----------

def image_decode_pillow(data):
    from PIL import Image, ImageOps
    img = Image.open(io.BytesIO(data))
    try: img.draft("RGB", (IMAGE_MAX_SIDE * 2, IMAGE_MAX_SIDE * 2))
    except Exception: pass
    try: img = ImageOps.exif_transpose(img)
    except Exception: pass
    if img.mode in ("RGBA", "LA", "PA") or "transparency" in img.info:
        img = img.convert("RGBA"); background = Image.new("RGBA", img.size, (0, 0, 0, 255)); img = Image.alpha_composite(background, img)
    img = img.convert("RGB")
    img.thumbnail((IMAGE_MAX_SIDE, IMAGE_MAX_SIDE), getattr(Image, "Resampling", Image).LANCZOS)
    return img.width, img.height, img.tobytes()


def image_parse_ppm(data):
    match = re.match(rb"P6\s+(\d+)\s+(\d+)\s+(\d+)\s", data)
    if not match: raise ValueError("unexpected converter output")
    width, height = int(match.group(1)), int(match.group(2))
    pixels = data[match.end():match.end() + width * height * 3]
    if len(pixels) < width * height * 3: raise ValueError("incomplete converter output")
    return width, height, bytes(pixels)


def image_decode_external(data):
    size = IMAGE_MAX_SIDE
    commands = [["ffmpeg", "-v", "error", "-i", "pipe:0", "-frames:v", "1", "-vf",
                 f"scale=w='min({size},iw)':h='min({size},ih)':force_original_aspect_ratio=decrease", "-f", "image2pipe", "-vcodec", "ppm", "pipe:1"],
                ["magick", "-", "-resize", f"{size}x{size}>", "ppm:-"],
                ["convert", "-", "-resize", f"{size}x{size}>", "ppm:-"]]
    for argv in commands:
        if not shutil.which(argv[0]): continue
        try:
            result = subprocess.run(argv, input=data, capture_output=True, timeout=60)
            if result.returncode == 0 and result.stdout[:2] == b"P6": return image_parse_ppm(result.stdout)
        except Exception:
            continue
    raise RuntimeError("no converter found")


def image_decode_pure(data):
    kind = image_sniff(data)
    if kind == "png": return png_decode(data)
    if kind == "jpeg": return jpeg_decode(data)
    raise ValueError("this format needs Pillow (python3-pil), ffmpeg or ImageMagick")


def image_decode(source):
    # source: Path or bytes. Returns (width, height, RGB bytes).
    if isinstance(source, Path):
        if source.stat().st_size > IMAGE_MAX_BYTES: raise ValueError("the file is too large for a picture")
        data = source.read_bytes()
    else:
        data = bytes(source)
    if not data: raise ValueError("the file is empty")
    loaders = {"pillow": image_decode_pillow, "pure": image_decode_pure, "external": image_decode_external}
    problems = []
    for name in IMAGE_BACKENDS:
        try: return loaders[name](data)
        except ImportError: continue
        except Exception as error:
            if str(error) != "no converter found": problems.append(str(error) or error.__class__.__name__)
    if problems: raise ValueError(problems[0])
    raise ValueError("this format needs Pillow (python3-pil), ffmpeg or ImageMagick")


# ---------- scaling and drawing ----------

def image_fit(width, height, cols, rows):
    scale = min(cols / width, rows * IMAGE_CELL_ASPECT / height)
    return max(1, min(cols, round(width * scale))), max(1, min(rows, round(height * scale / IMAGE_CELL_ASPECT)))


def image_resize(rgb, width, height, new_w, new_h):
    # Box filter (average of the covered pixels). Returns rows of (r, g, b) tuples.
    xr = [(i * width // new_w, max(i * width // new_w + 1, -(-(i + 1) * width // new_w))) for i in range(new_w)]
    yr = [(j * height // new_h, max(j * height // new_h + 1, -(-(j + 1) * height // new_h))) for j in range(new_h)]
    needed = set()
    for a, b in yr: needed.update(range(a, b))
    horizontal = {}
    for y in needed:
        row = rgb[y * width * 3:(y + 1) * width * 3]
        horizontal[y] = [[sum(chan[a:b]) // (b - a) for a, b in xr] for chan in (row[0::3], row[1::3], row[2::3])]
    out = []
    for a, b in yr:
        if b - a == 1: channels = horizontal[a]
        else: channels = [[sum(col) // (b - a) for col in zip(*[horizontal[y][c] for y in range(a, b)])] for c in range(3)]
        out.append(list(zip(channels[0], channels[1], channels[2])))
    return out


IMAGE_CUBE_LEVELS = (0, 95, 135, 175, 215, 255)                      # the real values of the 6 steps of the xterm 6x6x6 cube
IMAGE_CUBE_STEP = [min(range(6), key=lambda i: abs(IMAGE_CUBE_LEVELS[i] - c)) for c in range(256)]


def image_xterm_index(r, g, b):
    if abs(r - g) < 12 and abs(g - b) < 12 and abs(r - b) < 12:
        v = (r + g + b) // 3
        if v < 4: return 16                                            # black
        if v >= 247: return 231                                        # white
        return 232 + max(0, min(23, (v - 3) // 10))                    # gray ramp #080808 ... #eeeeee
    return 16 + 36 * IMAGE_CUBE_STEP[r] + 6 * IMAGE_CUBE_STEP[g] + IMAGE_CUBE_STEP[b]


def image_basic_pair(r, g, b):
    # 8-color terminals (Linux console): the nearest of the 8 colors, plus bold for bright ones.
    if not IMAGE_STATE["basic"]:
        for i in range(8):
            try: curses.init_pair(20 + i, i, -1)
            except curses.error: pass
        IMAGE_STATE["basic"] = True
    top = max(r, g, b)
    if top < 70: return 20, 0                                          # dark = black, never a dim white
    code = (1 if r * 255 // top > 150 else 0) | (2 if g * 255 // top > 150 else 0) | (4 if b * 255 // top > 150 else 0)
    if max(r, g, b) - min(r, g, b) < 40: code = 7
    return 20 + code, (curses.A_BOLD if top > 170 else 0)


def image_pair(r, g, b):
    # Returns (color pair, attribute) for a pixel.
    try: colors = curses.COLORS
    except Exception: colors = 8
    if colors >= 256:
        index = image_xterm_index(r, g, b); pair = IMAGE_STATE["pairs"].get(index)
        if pair is None:
            number = IMAGE_STATE["next"]
            try:
                if number >= curses.COLOR_PAIRS: raise curses.error("no free color pairs")
                curses.init_pair(number, index, -1); IMAGE_STATE["pairs"][index] = pair = number; IMAGE_STATE["next"] = number + 1
            except curses.error:
                return image_basic_pair(r, g, b)
        return pair, 0
    return image_basic_pair(r, g, b)


def image_cells(grid, style, invert=False, stretch=None):
    # Turns the scaled pixels into rows of runs (x, text, color pair, attribute).
    lums = [[(299 * r + 587 * g + 114 * b) // 1000 for r, g, b in row] for row in grid]
    flat = sorted(v for row in lums for v in row)
    lo = flat[len(flat) // 100]; hi = flat[len(flat) - 1 - len(flat) // 100]
    if hi - lo < 16: lo, hi = flat[0], max(flat[-1], flat[0] + 1)
    if stretch is not None:                                  # video: the contrast follows the picture slowly
        if stretch: lo = stretch[0] * 0.85 + lo * 0.15; hi = stretch[1] * 0.85 + hi * 0.15
        stretch[:] = [lo, hi]
    colored = style in ("ascii_color", "unicode_color")
    try: full_color = curses.COLORS >= 256
    except Exception: full_color = False
    rows = []
    for y, row in enumerate(grid):
        cells = []
        for x, (r, g, b) in enumerate(row):
            level = max(0.0, min(1.0, (lums[y][x] - lo) / (hi - lo)))
            if invert: level = 1.0 - level
            if style in ("ascii_color", "ascii_mono"): char = IMAGE_RAMP[min(len(IMAGE_RAMP) - 1, int(level * len(IMAGE_RAMP)))]
            elif style == "unicode_shades": char = IMAGE_SHADES[min(len(IMAGE_SHADES) - 1, int(level * len(IMAGE_SHADES)))]
            else: char = "█" if full_color else IMAGE_SHADES[min(len(IMAGE_SHADES) - 1, int(level * len(IMAGE_SHADES)))]
            if invert and colored: r, g, b = 255 - r, 255 - g, 255 - b
            pair, attr = image_pair(r, g, b) if colored else (1, 0)
            if colored and pair == 20 and not full_color and style == "unicode_color": char = " "      # black pixel on an 8-color terminal
            cells.append((char, pair, attr))
        runs = []; start = 0
        while start < len(cells):
            stop = start + 1
            while stop < len(cells) and cells[stop][1:] == cells[start][1:]: stop += 1
            runs.append((start, "".join(c[0] for c in cells[start:stop]), cells[start][1], cells[start][2])); start = stop
        rows.append(runs)
    return rows


def image_draw(win, rows, top, left):
    for y, runs in enumerate(rows):
        for x, text, pair, attr in runs:
            try: win.addstr(top + y, left + x, gfx(text), curses.color_pair(pair) | attr)
            except curses.error: pass


def image_pick_style(win, title="PICTURE STYLE"):
    # Style choice shown whenever a picture is opened; the last used style is preselected.
    current = SETTINGS.get("image_style", "unicode_color")
    keys = [k for k, _ in IMAGE_STYLES]
    subtitle = "" if GFX["unicode"] else "Unicode graphics is off (Settings): blocks are drawn as # . :"
    chosen = pick_from_list(win, title, [label for _, label in IMAGE_STYLES], hint="↑↓ select │ ENTER show │ q cancel",
                            subtitle=subtitle, selected=keys.index(current) if current in keys else 2)
    if not chosen: return None
    SETTINGS["image_style"] = keys[chosen[1]]
    try: save_settings()
    except Exception: pass
    return keys[chosen[1]]


def image_open(win, source, title="", siblings=None, index=0):
    # Asks for the style, then shows the picture. source: Path or bytes. siblings: files of the folder (← → switch).
    # f = full screen (only the picture is left on the screen). While a picture is open the screen does not sleep or lock.
    style = image_pick_style(win)
    if style is None: return
    try: win.keypad(True)
    except Exception: pass
    invert = False; image = None; cache = {}; notice = None
    while True:
        item = siblings[index] if siblings else source
        label = item.name if isinstance(item, Path) else (title or "picture")
        if image is None:
            status, value = run_task(win, "Decoding " + label[:50], lambda s=item: image_decode(s), hint="Esc / q cancel")
            if status == "cancel": return
            if status == "error":
                message_screen(win, [f"Cannot show the picture: {explain_error(value)}", label[:70]], 6, "PICTURE")
                return
            image = value; cache = {}
        width, height, rgb = image
        full = IMAGE_STATE["full"]
        win.erase(); h, w = win.getmaxyx()
        cols, rows = (w, h) if full else (max(10, w - 4), max(5, h - 6 + hg(1)))
        if cache.get("size") != (cols, rows):
            new_w, new_h = image_fit(width, height, cols, rows)
            cache = {"size": (cols, rows), "grid": image_resize(rgb, width, height, new_w, new_h)}
        if cache.get("look") != (style, invert):
            cache["look"] = (style, invert); cache["cells"] = image_cells(cache["grid"], style, invert)
        grid = cache["grid"]
        if full:
            image_draw(win, cache["cells"], max(0, (rows - len(grid)) // 2), max(0, (cols - len(grid[0])) // 2))
            if notice and notice[1] > time.monotonic(): safe_add(win, h - 1, 0, f" {notice[0]} ", 2)
        else:
            image_draw(win, cache["cells"], 2 + max(0, (rows - len(grid)) // 2), 2 + max(0, (cols - len(grid[0])) // 2))
            safe_add(win, 0, 2, f" PICTURE — {label} "[:max(10, w - 4)], accent())
            position = f" │ {index + 1}/{len(siblings)}" if siblings and len(siblings) > 1 else ""
            names = dict(IMAGE_STYLES)
            safe_add(win, 1, 2, f"{width}×{height} px (reduced) │ {names.get(style, style)}{' │ inverted' if invert else ''}{position}"[:max(10, w - 4)], 5)
            hint = "s style │ i invert │ f fullscreen │ " + ("←→ previous / next │ " if siblings and len(siblings) > 1 else "") + "q back"
            hint_add(win, h - 2, 2, hint[:max(10, w - 4)], 5)
        win.refresh()
        while True:                                                  # wait for a key; waiting counts as activity (no sleep / lock)
            win.timeout(1000)
            try: pressed = normalize_key(win, win.getch())
            finally: win.timeout(-1)
            idle_touch()
            if pressed != -1 or win.getmaxyx() != (h, w) or (notice and notice[1] <= time.monotonic() and full): break
        if pressed == -1 or pressed == curses.KEY_RESIZE: continue
        if pressed == ord("q"): return
        elif pressed == 27:
            if full: IMAGE_STATE["full"] = False
            else: return
        elif pressed == ord("f"):
            IMAGE_STATE["full"] = not full
            if not full: notice = ("full screen: f or Esc back, s style, i invert", time.monotonic() + 2.5)
        elif pressed == ord("s"):
            new_style = image_pick_style(win)
            if new_style: style = new_style
        elif pressed == ord("i"): invert = not invert
        elif pressed in (curses.KEY_RIGHT, curses.KEY_LEFT, ord("n"), ord("p")) and siblings and len(siblings) > 1:
            index = (index + (1 if pressed in (curses.KEY_RIGHT, ord("n")) else -1)) % len(siblings); image = None


def fm_open_image(win, target):
    # File Manager: ENTER on a picture. The other pictures of the folder can be reached with ← →.
    siblings = []
    try:
        siblings = [p for p in sorted(target.parent.iterdir(), key=lambda p: p.name.lower())
                    if p.is_file() and (p.suffix.lower() in IMAGE_EXTS or p.suffix.lower() in IMAGE_OTHER_EXTS)]
    except OSError:
        pass
    if target not in siblings: siblings = [target]
    image_open(win, target, target.name, siblings, siblings.index(target))


def find_fetch_image(url):
    if url.startswith("data:"):
        head, _, payload = url.partition(",")
        return base64.b64decode(payload) if ";base64" in head else urllib.parse.unquote_to_bytes(payload)
    return http_get(url, timeout=15, limit=IMAGE_MAX_BYTES)["body"]


def find_image_picker(win, doc):
    labels = []
    for number, entry in enumerate(doc["images"], 1):
        name = entry["alt"] or entry["src"].rsplit("/", 1)[-1][:40] or "picture"
        labels.append(f"{number:>3}. {'[video] ' if entry.get('video') else ''}{name[:50]}  {entry['src'][:60]}")
    chosen = pick_from_list(win, "PICTURES AND VIDEOS ON THE PAGE", labels, hint="↑↓ select │ ENTER show │ q back")
    if not chosen: return
    entry = doc["images"][chosen[1]]
    if entry.get("video"):
        video_open(win, entry["src"], entry["alt"]); return
    status, value = run_task(win, "Loading the picture", lambda: find_fetch_image(entry["src"]))
    if status == "ok": image_open(win, value, entry["alt"] or "picture")
    elif status == "error": message_screen(win, [f"Cannot load the picture: {explain_error(value)}", entry["src"][:70]], 6, "vt> Find")



# ─────────────────────────────────────────────
# Video (2.2): played through ffmpeg as ASCII art or Unicode blocks, same styles as pictures
# ─────────────────────────────────────────────
# ffmpeg decodes the video, scales every frame to the terminal grid and hands over raw RGB pixels; each frame is drawn exactly
# like a picture (one pixel = one character cell). Sound (if the file has it and ffplay exists) plays through ffplay.
# Keys: space pause │ ←→ -/+ 5 s │ ↑↓ +/- 30 s │ s style │ i invert │ m sound │ f full screen │ [ ] frames per second │ n / p next / previous │ q back

VIDEO_EXTS = {".mp4", ".m4v", ".mkv", ".webm", ".avi", ".mov", ".flv", ".wmv", ".mpg", ".mpeg", ".3gp", ".ogv", ".mts", ".m2ts"}
VIDEO_FPS_CHOICES = (6, 10, 12, 15, 24)


def video_sniff(head):
    if head[4:8] == b"ftyp": return head[8:12] not in (b"M4A ", b"M4B ", b"M4P ")      # MP4 / MOV (not audio-only)
    if head[:4] == b"\x1aE\xdf\xa3": return True                                      # Matroska / WebM
    if head[:4] == b"RIFF" and head[8:12] == b"AVI ": return True
    return head[:3] == b"FLV"


def is_video_path(path):
    if path.suffix.lower() in VIDEO_EXTS: return True
    try:
        with path.open("rb") as handle: return video_sniff(handle.read(16))
    except OSError:
        return False


def video_clock(seconds):
    seconds = max(0, int(seconds))
    return f"{seconds // 3600}:{seconds // 60 % 60:02d}:{seconds % 60:02d}" if seconds >= 3600 else f"{seconds // 60:02d}:{seconds % 60:02d}"


def media_arg(source):
    # A local file goes to ffmpeg / ffprobe / ffplay as an absolute path: a name that starts with "-" cannot be taken for an option. Addresses stay.
    text = str(source)
    return text if "://" in text else os.path.abspath(text)


def video_probe(source):
    # {"width", "height", "fps", "duration" (0 = unknown), "audio"} of a file or an address.
    src = media_arg(source); info = {"width": 0, "height": 0, "fps": 25.0, "duration": 0.0, "audio": False}

    def number(value):
        try: return float(value)
        except (TypeError, ValueError): return 0.0

    def rate(text):
        try:
            top, _, bottom = str(text).partition("/")
            return float(top) / float(bottom or 1) if float(bottom or 1) else 0.0
        except (TypeError, ValueError): return 0.0

    if shutil.which("ffprobe"):
        try:
            out = subprocess.run(["ffprobe", "-v", "error", "-show_entries",
                                  "stream=codec_type,width,height,avg_frame_rate,r_frame_rate,duration:stream_tags=rotate:stream_side_data=rotation"
                                  ":stream_disposition=attached_pic:format=duration", "-of", "json", src],
                                 capture_output=True, timeout=40).stdout
            data = json.loads(out or b"{}"); streams = data.get("streams", []); rotation = 0
            video = next((s for s in streams if s.get("codec_type") == "video" and s.get("width") and not s.get("disposition", {}).get("attached_pic")), None)
            if video:
                info["width"], info["height"] = int(video["width"]), int(video["height"])
                info["fps"] = rate(video.get("avg_frame_rate")) or rate(video.get("r_frame_rate")) or 25.0
                info["duration"] = number(video.get("duration")) or number(data.get("format", {}).get("duration"))
                rotation = number(video.get("tags", {}).get("rotate")) or next((number(d.get("rotation")) for d in video.get("side_data_list", []) if "rotation" in d), 0)
                if abs(int(rotation)) % 180 == 90: info["width"], info["height"] = info["height"], info["width"]
            info["audio"] = any(s.get("codec_type") == "audio" for s in streams)
            if info["width"]: return info
        except Exception:
            pass
    if shutil.which("ffmpeg"):                                # no ffprobe: read what `ffmpeg -i` prints
        try:
            text = subprocess.run(["ffmpeg", "-hide_banner", "-nostdin", "-i", src], capture_output=True, timeout=40).stderr.decode("utf-8", "replace")
            size = re.search(r"Video:.*?[ ,](\d{2,5})x(\d{2,5})[ ,\[]", text)
            if size: info["width"], info["height"] = int(size.group(1)), int(size.group(2))
            speed = re.search(r"([\d.]+) fps", text)
            if speed: info["fps"] = float(speed.group(1))
            length = re.search(r"Duration: (\d+):(\d+):([\d.]+)", text)
            if length: info["duration"] = int(length.group(1)) * 3600 + int(length.group(2)) * 60 + float(length.group(3))
            info["audio"] = "Audio:" in text
        except Exception:
            pass
    if not info["width"]: raise ValueError("no video stream found (is it a video file?)")
    return info


class VideoStream:
    # ffmpeg decoding in the background: raw RGB frames of width x height at `fps`, starting at `start` seconds.
    def __init__(self, source, start, width, height, fps):
        self.size = (width, height); self.frame_bytes = width * height * 3; self.closing = False
        self.queue = queue.Queue(maxsize=24)
        command = ["ffmpeg", "-v", "error", "-nostdin"] + (["-ss", f"{start:.3f}"] if start > 0 else []) + [
            "-i", str(source), "-an", "-sn", "-vf", f"fps={fps},scale={width}:{height}:flags=area",
            "-f", "rawvideo", "-pix_fmt", "rgb24", "pipe:1"]
        self.proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
        self.thread = threading.Thread(target=self._pump, daemon=True); self.thread.start()

    def _put(self, item):
        while not self.closing:
            try: self.queue.put(item, timeout=0.2); return
            except queue.Full: pass

    def _pump(self):
        try:
            while not self.closing:
                data = self.proc.stdout.read(self.frame_bytes)
                if len(data) < self.frame_bytes: break
                self._put(data)
        except Exception:
            pass
        self._put(None)                                         # end of the video

    def pop(self):
        # ("frame", bytes) / ("end", None) / ("wait", None): the decoder has not delivered the next frame yet
        try: item = self.queue.get_nowait()
        except queue.Empty: return ("wait", None)
        return ("end", None) if item is None else ("frame", item)

    def close(self):
        self.closing = True
        try: self.proc.kill()
        except Exception: pass
        try:
            while True: self.queue.get_nowait()
        except queue.Empty: pass
        try: self.proc.wait(timeout=2)
        except Exception: pass
        self.thread.join(timeout=1)


class VideoAudio:
    # Sound through ffplay (no window). Started / stopped together with the picture.
    def __init__(self): self.proc = None
    def available(self): return shutil.which("ffplay") is not None
    def start(self, source, position):
        self.stop()
        if not self.available(): return
        try:
            self.proc = subprocess.Popen(["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet", "-vn", "-ss", f"{max(0.0, position):.2f}", "-volume", str(volume_get()), media_arg(source)],
                                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except OSError:
            self.proc = None
    def stop(self):
        if self.proc is not None:
            try: self.proc.kill(); self.proc.wait(timeout=2)
            except Exception: pass
            self.proc = None


def video_grid(data, width, height):
    rows = []
    for y in range(height):
        row = data[y * width * 3:(y + 1) * width * 3]
        rows.append(list(zip(row[0::3], row[1::3], row[2::3])))
    return rows


def _video_play(win, item, label, info, opts, number_text, has_siblings):
    # Plays one video. Returns "quit", "next" or "previous". opts keeps style / invert / sound / fps between videos.
    # f = full screen (only the picture), [ ] = frames per second. While a video is open (also paused) the screen does not sleep or lock.
    names = dict(IMAGE_STYLES); vw, vh = info["width"], info["height"]; duration = info["duration"]
    audio = VideoAudio() if info["audio"] else None
    vp = {"stream": None, "size": None, "pos": 0.0, "shown": 0, "t0": 0.0, "fps": 12, "paused": False, "ended": False,
          "grid": None, "cells": None, "stretch": [], "notice": None, "failed": False, "sound_at": None}

    def position():
        return vp["pos"] + max(0, vp["shown"] - 1) / vp["fps"]

    def flash(text, seconds=2.0):
        vp["notice"] = (text, time.monotonic() + seconds)

    def sound():
        if audio is None: return
        audio.stop()
        if not opts["muted"] and not vp["paused"] and not vp["ended"]: audio.start(item, position())

    def begin(at, size):
        if vp["stream"] is not None: vp["stream"].close()
        at = max(0.0, at)
        if duration: at = min(at, max(0.0, duration - 1))
        vp.update(pos=at, shown=0, ended=False, failed=False, size=size,
                  fps=max(1, min(opts["fps"], int(round(info["fps"])) or opts["fps"])))
        vp["stream"] = VideoStream(item, at, size[0], size[1], vp["fps"]); vp["t0"] = time.monotonic()
        sound()

    def render():
        if vp["grid"]: vp["cells"] = image_cells(vp["grid"], opts["style"], opts["invert"], vp["stretch"])

    try: win.keypad(True)
    except Exception: pass
    try:
        while True:
            h, w = win.getmaxyx(); full = IMAGE_STATE["full"]
            cols, rows = (w, h) if full else (max(10, w - 4), max(5, h - 9 + hg(3)))
            wanted = image_fit(vw, vh, cols, rows)
            if vp["stream"] is None or wanted != vp["size"]:
                begin(position() if vp["stream"] is not None else 0.0, wanted)       # first start, or the window changed size
            now = time.monotonic()
            idle_touch()                                                             # watching a video (also paused) is activity: no sleep / lock
            if vp["sound_at"] is not None and now >= vp["sound_at"]: vp["sound_at"] = None; sound()      # a new volume: the sound restarts once
            if not vp["paused"] and not vp["ended"]:
                due = int((now - vp["t0"]) * vp["fps"]); newest = None
                while vp["shown"] <= due:
                    kind, data = vp["stream"].pop()
                    if kind == "frame": newest = data; vp["shown"] += 1
                    elif kind == "end":
                        vp["ended"] = True
                        if vp["shown"] == 0: vp["failed"] = True
                        break
                    else:
                        vp["t0"] = now - vp["shown"] / vp["fps"]; break          # the decoder is behind: the clock waits
                if newest:
                    vp["grid"] = video_grid(newest, *vp["size"]); render()
                if vp["ended"] and audio: audio.stop()
            win.erase()
            if vp["cells"]:
                gh = len(vp["grid"]); gw = len(vp["grid"][0])
                if full: image_draw(win, vp["cells"], max(0, (rows - gh) // 2), max(0, (cols - gw) // 2))
                else: image_draw(win, vp["cells"], 2 + max(0, (rows - gh) // 2), 2 + max(0, (cols - gw) // 2))
            if vp["failed"]: center(win, h // 2, "Cannot decode this video (see ffmpeg support for the format)", 6)
            shown_notice = vp["notice"] if vp["notice"] and vp["notice"][1] > now else None
            if full:
                if shown_notice: safe_add(win, h - 1, 0, f" {shown_notice[0]} ", 2)         # only a short note after a key press
            else:
                safe_add(win, 0, 2, f" VIDEO — {label} "[:max(10, w - 4)], accent())
                state = "ended" if vp["ended"] else "paused" if vp["paused"] else "playing"
                sound_text = "" if audio is None else " │ sound off" if opts["muted"] else f" │ sound {volume_get()}%" if audio.available() else " │ no ffplay: silent"
                safe_add(win, 1, 2, (f"{vw}×{vh} │ {vp['fps']} fps │ {names.get(opts['style'], '')}{' │ inverted' if opts['invert'] else ''}"
                                     f"{sound_text}{number_text} │ {state}")[:max(10, w - 4)], 5)
                now_s = position(); total = f" / {video_clock(duration)}" if duration else ""
                vol_on = audio is not None and audio.available() and not opts["muted"]                   # 2.3: the volume bar is shown while the sound is on
                vol_text = f"  VOL {bar(volume_get(), 100, 8)} {volume_get():>3}%" if vol_on else ""
                clock_text = f"{video_clock(now_s)}{total} "
                width_bar = max(10, w - 4 - len(clock_text) - len(vol_text))
                safe_add(win, h - 6 + hg(3), 2, clock_text, 1)
                safe_add(win, h - 6 + hg(3), 2 + len(clock_text), bar(now_s, duration, width_bar), accent())       # follows the theme color
                if vol_text: safe_add(win, h - 6 + hg(3), 2 + len(clock_text) + width_bar, vol_text, accent())
                if shown_notice: safe_add(win, h - 5 + hg(3), 2, shown_notice[0][:max(10, w - 4)], 6)
                hint_add(win, h - 4, 2, "space pause │ ←→ -/+ 5 s │ PgUp/PgDn +/- 30 s │ ↑↓ volume"[:max(10, w - 4)], 5)
                hint_add(win, h - 3, 2, "s style │ i invert │ m sound │ f fullscreen │ [ ] frames per second"[:max(10, w - 4)], 5)
                hint_add(win, h - 2, 2, ("n / p next / previous │ " if has_siblings else "") + "r from the start │ q back", 5)
            win.refresh()
            if vp["paused"] or vp["ended"]: wait = 200
            else: wait = max(5, min(80, int((vp["t0"] + vp["shown"] / vp["fps"] - time.monotonic()) * 1000)))
            win.timeout(wait)
            try: pressed = normalize_key(win, win.getch())
            finally: win.timeout(-1)
            if pressed in (-1, curses.KEY_RESIZE): continue
            idle_touch()
            if pressed == ord("q"): return "quit"
            elif pressed == 27:
                if full: IMAGE_STATE["full"] = False
                else: return "quit"
            elif pressed == ord("f"):
                IMAGE_STATE["full"] = not full
                if not full: flash("full screen: f or Esc back, space pause, s style", 2.5)
            elif pressed == ord(" "):
                if vp["ended"]: begin(0.0, vp["size"])
                elif vp["paused"]:
                    vp["paused"] = False; vp["t0"] = time.monotonic() - vp["shown"] / vp["fps"]; sound(); flash("playing", 1.2)
                else:
                    vp["paused"] = True; sound(); flash("paused", 1.2)
            elif pressed in (ord("r"), curses.KEY_HOME): vp["paused"] = False; begin(0.0, vp["size"])
            elif pressed in (curses.KEY_LEFT, curses.KEY_RIGHT) or pressed in PAGE_UP_KEYS or pressed in PAGE_DOWN_KEYS:
                step = -5 if pressed == curses.KEY_LEFT else 5 if pressed == curses.KEY_RIGHT else 30 if pressed in PAGE_UP_KEYS else -30
                vp["paused"] = False; begin(position() + step, vp["size"]); flash(f"{step:+d} s", 1.2)
            elif pressed in (curses.KEY_UP, curses.KEY_DOWN, ord("+"), ord("="), ord("-"), ord("_")):          # 2.3: volume
                if audio is None: flash("This video has no sound", 2.0)
                else:
                    level = volume_change(VOLUME_STEP if pressed in (curses.KEY_UP, ord("+"), ord("=")) else -VOLUME_STEP)
                    if opts["muted"] and level > 0: opts["muted"] = False
                    vp["sound_at"] = time.monotonic() + 0.25; flash(f"volume {level}%", 1.2)
            elif pressed == ord("s"):
                was_paused = vp["paused"]; vp["paused"] = True; sound()
                chosen = image_pick_style(win, "VIDEO STYLE")
                if chosen: opts["style"] = chosen; vp["stretch"] = []; render()
                vp["paused"] = was_paused
                if not was_paused: vp["t0"] = time.monotonic() - vp["shown"] / vp["fps"]
                sound()
            elif pressed == ord("i"): opts["invert"] = not opts["invert"]; render()
            elif pressed == ord("m"):
                if audio is None: flash("This video has no sound", 3)
                else:
                    opts["muted"] = not opts["muted"]; sound()
                    if not audio.available() and not opts["muted"]: flash("Sound needs ffplay (package ffmpeg)", 3)
                    else: flash("sound off" if opts["muted"] else "sound on", 1.2)
            elif pressed in (ord("["), ord("]")):
                choices = VIDEO_FPS_CHOICES
                at = choices.index(opts["fps"]) if opts["fps"] in choices else 2
                opts["fps"] = choices[max(0, min(len(choices) - 1, at + (1 if pressed == ord("]") else -1)))]
                SETTINGS["video_fps"] = opts["fps"]
                try: save_settings()
                except Exception: pass
                begin(position(), vp["size"]); flash(f"{opts['fps']} frames per second", 1.5)
            elif pressed in (ord("n"), ord("p")) and has_siblings: return "next" if pressed == ord("n") else "previous"
    finally:
        if vp["stream"] is not None: vp["stream"].close()
        if audio is not None: audio.stop()
        volume_save()
        try: win.timeout(-1)
        except Exception: pass


def video_open(win, source, title="", siblings=None, index=0):
    # Asks for the style, then plays. source: Path or address. siblings: videos of the folder (n / p switch).
    if not shutil.which("ffmpeg"):
        message_screen(win, ["Video needs ffmpeg.", "Install the package \"ffmpeg\" (it also gives the sound through ffplay)."], 6, "VIDEO")
        return
    style = image_pick_style(win, "VIDEO STYLE")
    if style is None: return
    music_pause_for_video()                      # 2.3: one sound at a time
    opts = {"style": style, "invert": False, "muted": False, "fps": SETTINGS.get("video_fps", 12)}
    while True:
        item = siblings[index] if siblings else source
        label = item.name if isinstance(item, Path) else (title or str(item)[-50:])
        status, info = run_task(win, "Opening " + label[:50], lambda s=item: video_probe(s))
        if status == "cancel": return
        if status == "error":
            message_screen(win, [f"Cannot play the video: {explain_error(info)}", label[:70]], 6, "VIDEO")
            return
        many = bool(siblings) and len(siblings) > 1
        result = _video_play(win, item, label, info, opts, f" │ {index + 1}/{len(siblings)}" if many else "", many)
        if result == "next": index = (index + 1) % len(siblings)
        elif result == "previous": index = (index - 1) % len(siblings)
        else: return


def fm_open_video(win, target):
    siblings = []
    try:
        siblings = [p for p in sorted(target.parent.iterdir(), key=lambda p: p.name.lower()) if p.is_file() and p.suffix.lower() in VIDEO_EXTS]
    except OSError:
        pass
    if target not in siblings: siblings = [target]
    video_open(win, target, target.name, siblings, siblings.index(target))


# ─────────────────────────────────────────────
# Audio (2.3): volume, the audio player of an opened file, the Player application
# ─────────────────────────────────────────────
# Sound goes through ffplay (package ffmpeg) or mpv. ↑↓ change the volume while a video or a track plays (the value is kept in Settings).
# An audio file opened in File Manager opens the player (1) with the other tracks of its folder. The Player application (menu: Player)
# is the same player for a music folder: every folder inside it is a playlist.

AUDIO_EXTS = {".mp3", ".flac", ".wav", ".ogg", ".oga", ".opus", ".m4a", ".m4b", ".aac", ".wma", ".mka", ".aif", ".aiff", ".ape", ".wv", ".mp2", ".amr", ".ac3", ".mpc"}
VOLUME_STEP = 5
REPEAT_MODES = ("off", "all", "one")


def audio_sniff(head):
    # Audio container recognised by its first bytes (files without a telling name).
    if head[:3] == b"ID3" or head[:4] in (b"fLaC", b"OggS", b"wvpk", b"MAC "): return True
    if head[:4] == b"RIFF" and head[8:12] == b"WAVE": return True
    if head[:4] == b"FORM" and head[8:12] in (b"AIFF", b"AIFC"): return True
    if head[4:8] == b"ftyp" and head[8:12] in (b"M4A ", b"M4B ", b"M4P "): return True
    return head[:8] == b"\x30\x26\xb2\x75\x8e\x66\xcf\x11"                      # WMA (ASF)


def is_audio_path(path):
    if path.suffix.lower() in AUDIO_EXTS: return True
    try:
        with path.open("rb") as handle: return audio_sniff(handle.read(16))
    except OSError:
        return False


def volume_get():
    try: return max(0, min(100, int(SETTINGS.get("volume", 80))))
    except (TypeError, ValueError): return 80


def volume_change(delta):
    SETTINGS["volume"] = max(0, min(100, volume_get() + delta))
    return SETTINGS["volume"]


def volume_save():
    try: save_settings()
    except Exception: pass


def music_dir_text():
    value = SETTINGS.get("music_dir", "")
    return value.replace(str(HOME), "~", 1) if value else "Not set"


AUDIO_META = {}
AUDIO_META_BUSY = set()


def audio_clean(value):
    return " ".join(str(value or "").split())[:120]


def audio_blank(path):
    return {"duration": 0.0, "title": "", "artist": "", "album": "", "codec": Path(str(path)).suffix.lstrip(".").upper()}


def audio_probe(path):
    # {"duration" (0 = unknown), "title", "artist", "album", "codec"} from ffprobe, ffmpeg or a WAV header; the file name is the fallback.
    key = str(path)
    if key in AUDIO_META: return AUDIO_META[key]
    info = audio_blank(key); done = False

    def number(value):
        try: return float(value)
        except (TypeError, ValueError): return 0.0

    if shutil.which("ffprobe"):
        try:
            out = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration:format_tags=title,artist,album,album_artist:stream=codec_name,codec_type",
                                  "-of", "json", "-i", os.path.abspath(key)], capture_output=True, timeout=20).stdout
            data = json.loads(out or b"{}"); fmt = data.get("format", {}) or {}
            tags = {str(k).lower(): v for k, v in (fmt.get("tags") or {}).items()}
            info["duration"] = number(fmt.get("duration"))
            info["title"] = audio_clean(tags.get("title")); info["artist"] = audio_clean(tags.get("artist") or tags.get("album_artist")); info["album"] = audio_clean(tags.get("album"))
            codec = next((s.get("codec_name") for s in data.get("streams", []) if s.get("codec_type") == "audio"), None)
            if codec: info["codec"] = str(codec).upper()
            done = True
        except Exception:
            pass
    if not done and shutil.which("ffmpeg"):
        try:
            text = subprocess.run(["ffmpeg", "-hide_banner", "-nostdin", "-i", os.path.abspath(key)], capture_output=True, timeout=20).stderr.decode("utf-8", "replace")
            length = re.search(r"Duration: (\d+):(\d+):([\d.]+)", text)
            if length: info["duration"] = int(length.group(1)) * 3600 + int(length.group(2)) * 60 + float(length.group(3))
            for field in ("title", "artist", "album"):
                match = re.search(r"^\s+" + field + r"\s*:\s*(.+)$", text, re.M | re.I)
                if match: info[field] = audio_clean(match.group(1))
        except Exception:
            pass
    if not info["duration"] and key.lower().endswith(".wav"):
        try:
            import wave
            with wave.open(key, "rb") as handle: info["duration"] = handle.getnframes() / float(handle.getframerate() or 1)
        except Exception:
            pass
    if len(AUDIO_META) > 4000: AUDIO_META.clear()
    AUDIO_META[key] = info
    return info


def audio_info(path):
    # What is known about a track right now: tags and length once they are read (in the background, a slow disk must not stop the screen).
    key = str(path)
    if key in AUDIO_META: return AUDIO_META[key]
    if key not in AUDIO_META_BUSY:
        AUDIO_META_BUSY.add(key)

        def work():
            try: audio_probe(path)
            except Exception: AUDIO_META.setdefault(key, audio_blank(key))
            finally: AUDIO_META_BUSY.discard(key)

        threading.Thread(target=work, daemon=True).start()
    return audio_blank(key)


AUDIO_PROCS = []


def audio_kill_all():
    for proc in list(AUDIO_PROCS):
        try: proc.kill()
        except Exception: pass

atexit.register(audio_kill_all)          # a sound never keeps playing after VTOS is closed


class AudioEngine:
    # One sound process plays one file from a given second. Pause, seek and a new volume start a new process at the right place.
    def __init__(self): self.proc = None

    @staticmethod
    def backend():
        return "ffplay" if shutil.which("ffplay") else "mpv" if shutil.which("mpv") else None

    def start(self, source, position, volume):
        self.stop(); name = self.backend()
        if name is None: return False
        path = os.path.abspath(str(source)); position = max(0.0, float(position)); volume = max(0, min(100, int(volume)))
        if name == "ffplay": command = ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet", "-vn", "-ss", f"{position:.2f}", "-volume", str(volume), path]
        else: command = ["mpv", "--no-video", "--no-terminal", "--really-quiet", f"--start={position:.2f}", f"--volume={volume}", "--", path]
        try:
            self.proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except OSError:
            self.proc = None; return False
        AUDIO_PROCS.append(self.proc)
        return True

    def alive(self):
        return self.proc is not None and self.proc.poll() is None

    def stop(self):
        proc = self.proc; self.proc = None
        if proc is not None:
            try: proc.kill(); proc.wait(timeout=2)
            except Exception: pass
            if proc in AUDIO_PROCS: AUDIO_PROCS.remove(proc)


class MusicPlayer:
    # The playback state of the audio player: playlist, position, shuffle / repeat, volume. The screen only draws it and passes the keys.
    def __init__(self, tracks, index=0):
        self.tracks = list(tracks); count = len(self.tracks)
        self.index = max(0, min(index, count - 1)); self.engine = AudioEngine()
        self.state = "paused"                       # playing / paused / stopped (end of the list) / error
        self.offset = 0.0; self.t0 = time.monotonic()
        self.shuffle = False; self.repeat = "off"; self.muted = False
        self.order = list(range(count)); self.order_at = self.index
        self.restart_at = None; self.fails = 0; self.error = ""; self.notice = None

    def info(self): return audio_info(self.tracks[self.index])
    def duration(self): return float(self.info().get("duration") or 0)
    def level(self): return 0 if self.muted else volume_get()

    def flash(self, text, seconds=2.5, color=5): self.notice = (text, time.monotonic() + seconds, color)

    def position(self):
        pos = self.offset + (time.monotonic() - self.t0) if self.state == "playing" else self.offset
        length = self.duration()
        return min(pos, length) if length else pos

    def _launch(self, at):
        self.offset = max(0.0, at); self.t0 = time.monotonic(); self.restart_at = None
        if self.engine.start(self.tracks[self.index], self.offset, self.level()): self.state = "playing"; self.error = ""
        else: self.state = "error"; self.error = "Sound needs ffplay (package ffmpeg) or mpv"

    def play_at(self, index, at=0.0):
        self.index = index % len(self.tracks)
        if self.shuffle and self.index in self.order: self.order_at = self.order.index(self.index)
        self._launch(at)

    def toggle(self):
        if self.state == "playing": self.offset = self.position(); self.engine.stop(); self.state = "paused"
        elif self.state == "paused": self._launch(self.offset)
        else: self._launch(0.0 if self.state == "stopped" else self.offset)

    def seek(self, delta):
        length = self.duration(); target = self.position() + delta
        target = max(0.0, min(target, max(0.0, length - 1.0))) if length else max(0.0, target)
        if self.state == "playing": self._launch(target)
        else:
            self.offset = target
            if self.state == "stopped": self.state = "paused"

    def level_changed(self, now=False):
        if self.state == "playing": self.restart_at = time.monotonic() + (0.0 if now else 0.25)      # several key presses make one restart

    def set_shuffle(self, on):
        self.shuffle = on
        if on:
            rest = [i for i in range(len(self.tracks)) if i != self.index]; random.shuffle(rest)
            self.order = [self.index] + rest; self.order_at = 0

    def _new_round(self):
        order = list(range(len(self.tracks))); random.shuffle(order)
        if len(order) > 1 and order[0] == self.index: order[0], order[1] = order[1], order[0]      # not the same track twice in a row
        self.order = order; self.order_at = 0

    def next_index(self, auto):
        count = len(self.tracks)
        if auto and self.repeat == "one": return self.index
        if self.shuffle:
            if self.order_at + 1 < count: return self.order[self.order_at + 1]
            if self.repeat == "all" or not auto: self._new_round(); return self.order[0]
            return None
        if self.index + 1 < count: return self.index + 1
        return 0 if (self.repeat == "all" or not auto) else None

    def advance(self, auto=False):
        # auto = the track ended by itself (stops at the end of the list unless repeat is on); a key press always goes on, round and round
        nxt = self.next_index(auto)
        if nxt is None: self.engine.stop(); self.state = "stopped"; self.offset = 0.0; return
        self.play_at(nxt)

    def previous(self):
        if self.position() > 3.0: self._launch(0.0); return
        count = len(self.tracks)
        if self.shuffle: self.play_at(self.order[(self.order_at - 1) % count])
        else: self.play_at((self.index - 1) % count)

    def tick(self):
        now = time.monotonic()
        if self.restart_at is not None and now >= self.restart_at:
            self.restart_at = None
            if self.state == "playing": self._launch(self.position())
        if self.state != "playing": return
        if self.engine.alive():
            if now - self.t0 > 1.2: self.fails = 0
            return
        length = self.duration(); played = now - self.t0
        if played < 1.2 and (not length or self.offset + played < length - 2):          # died at once: unreadable file or no sound device
            self.fails += 1
            if len(self.tracks) > 1 and self.fails < len(self.tracks):
                self.flash("Cannot play: " + self.tracks[self.index].name[:40] + " (skipped)", 3.0, 6); self.advance(True)
            else:
                self.engine.stop(); self.state = "error"; self.error = "Cannot play this file (no sound device or an unsupported format)"
        else:
            self.advance(True)

    def close(self): self.engine.stop()


MUSIC = {"player": None, "attached": False, "last": None}      # the music that plays; it goes on in the background when the player screen is closed


def music_title(player):
    info = player.info(); name = info.get("title") or player.tracks[player.index].stem
    return f"{info['artist']} - {name}" if info.get("artist") else name


def music_name(player):
    return player.info().get("title") or player.tracks[player.index].stem


def music_state_text(player):
    return video_clock(player.position()) if player.state == "playing" else "paused"


def music_note(player):
    # The short note about the music: ♪ name | time (or paused). The state has a fixed width, so the note does not jump.
    return f"♪ {music_name(player)[:40]} | {music_state_text(player):<6}"


def music_notify(player):
    # The note runs like the top bar: the time keeps counting while it is shown. When the music is closed it stays as it was.
    last = {"text": music_note(player)}

    def live():
        if MUSIC["player"] is player: last["text"] = music_note(player)
        return last["text"]

    notify(last["text"], "info", live=live)


def music_apply_volume():
    # The volume was changed in Settings: the music in the background gets it at once.
    player = MUSIC["player"]
    if player is not None: player.level_changed()


def music_close():
    player = MUSIC["player"]; MUSIC["player"] = None; MUSIC["attached"] = False
    if player is not None: player.close()


def music_pause_for_video():
    player = MUSIC["player"]
    if player is not None and player.state == "playing":
        player.toggle(); music_notify(player)


def music_top_text():
    # Home screen top bar: the music in the background.
    player = MUSIC["player"]
    if player is None or player.state not in ("playing", "paused"): return ""
    return "♪ " + music_state_text(player)


def music_background_poll():
    # Called from the notification poll: the music in the background goes to the next track, tells which one, and ends cleanly.
    player = MUSIC["player"]
    if player is None or MUSIC["attached"]: return
    player.tick()
    if player.state in ("stopped", "error"):
        if player.state == "stopped": notify("Music finished", "info")
        else: notify(player.error or "Music stopped", "warning")
        music_close(); return
    if player.state == "playing" and player.index != MUSIC["last"]:
        MUSIC["last"] = player.index; music_notify(player)


def music_pick(win, title, labels, hint="↑↓ select │ ENTER choose │ q back", subtitle="", extra=(), selected=0):
    # The list of the Player application, in the middle of the screen. Returns like pick_from_list: ("choose", i) / ("key", key, i) / None.
    try: win.keypad(True)
    except Exception: pass
    selected = max(0, min(selected, max(0, len(labels) - 1))); offset = 0
    while True:
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, f" {title} ", accent())
        if subtitle: safe_add(win, 1, 2, subtitle[:max(10, w - 4)], 1)                      # the top line and the hints at the bottom stay where they were
        width = max(30, min(w - 8, 76, max([len(x) for x in labels] + [30]) + 6)); x0 = (w - width) // 2
        visible = max(1, h - 6 + hg(1)); list_h = max(1, min(len(labels), visible)); y0 = 3 + (visible - list_h) // 2       # the list is centered between them
        if selected < offset: offset = selected
        if selected >= offset + list_h: offset = selected - list_h + 1
        for i, label in enumerate(labels[offset:offset + list_h]): pointer_line(win, y0 + i, x0, label[:width - 2], i + offset == selected)
        if offset > 0: safe_add(win, y0, x0 + width, "▲", accent())
        if offset + list_h < len(labels): safe_add(win, y0 + list_h - 1, x0 + width, "▼", accent())
        if labels: safe_add(win, h - 3 + hg(1), 2, f"{selected + 1}/{len(labels)}", 4)
        hint_add(win, h - 2, 2, hint[:max(10, w - 4)], 5)
        win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(max(0, len(labels) - 1), selected + 1)
        elif key in PAGE_UP_KEYS: selected = max(0, selected - list_h)
        elif key in PAGE_DOWN_KEYS: selected = min(max(0, len(labels) - 1), selected + list_h)
        elif key == curses.KEY_HOME: selected = 0
        elif key == curses.KEY_END: selected = max(0, len(labels) - 1)
        elif key in (10, 13, curses.KEY_ENTER) and labels: return ("choose", selected)
        elif key in extra: return ("key", key, selected)


def audio_player_screen(win, tracks, index=0, title="AUDIO PLAYER", resume=False):
    # The audio player (1): opens for a file in File Manager (the folder's tracks form the list) and is the screen of the Player application.
    # The layout is centered. q closes the screen but the music goes on in the background (a note says so, the home screen top bar shows ♪);
    # x stops the music. resume=True opens the screen of the music that already plays.
    player = MUSIC["player"]
    if not (resume and player is not None):
        tracks = list(tracks or [])
        if not tracks: return
        if AudioEngine.backend() is None:
            message_screen(win, ["Sound needs ffplay (package \"ffmpeg\") or mpv.", "Install one of them and open the file again."], 6, "AUDIO PLAYER"); return
        index = max(0, min(index, len(tracks) - 1))
        if player is None or player.tracks != tracks or player.index != index:         # the same track that already plays is only shown again
            music_close(); player = MusicPlayer(tracks, index); player.play_at(player.index, 0.0)
    MUSIC["player"] = player; MUSIC["attached"] = True; MUSIC["last"] = player.index
    keep = False; list_top = 0
    try: win.keypad(True)
    except Exception: pass
    try:
        while True:
            if player.state == "playing": idle_touch()                 # while music plays on this screen it does not sleep or lock
            player.tick()
            h, w = win.getmaxyx(); win.erase(); now = time.monotonic()
            count = len(player.tracks); info = player.info(); length = player.duration(); pos = player.position(); track = player.tracks[player.index]
            safe_add(win, 0, 2, f" {title} "[:max(10, w - 4)], accent())
            status = (f"{player.state} │ track {player.index + 1}/{count} │ shuffle {'on' if player.shuffle else 'off'} │ repeat {player.repeat} │ "
                      + ("sound off" if player.muted else f"volume {volume_get()}%"))
            safe_add(win, 1, 2, status[:max(10, w - 4)], 1)                             # the status line and the hints stay at the top / bottom
            block = max(40, min(w - 8, 76)); x0 = (w - block) // 2                      # the player itself is one centered block between them
            last = h - 2 if SETTINGS.get("hide_hints", False) else h - 5
            avail = last - 2 + 1
            list_h = max(1, min(count, avail - 10))
            top = 2 + max(0, (avail - (10 + list_h)) // 2)
            center(win, top, "NOW PLAYING", accent())
            center(win, top + 1, (info.get("title") or track.stem)[:block], accent())
            sub = " — ".join(x for x in (info.get("artist"), info.get("album")) if x)
            center(win, top + 2, (sub or track.parent.name or str(track.parent))[:block], 1)
            center(win, top + 3, f"{info.get('codec', '')}  {track.name}"[:block], 1)
            clock = video_clock(pos) + (f" / {video_clock(length)}" if length else "") + " "
            safe_add(win, top + 5, x0, clock, 1)
            safe_add(win, top + 5, x0 + len(clock), bar(pos, length, max(10, block - len(clock))), accent())          # follows the theme color
            if not player.muted:                                                                                    # one empty line below the length; the volume is at the same left edge
                safe_add(win, top + 7, x0, "VOL ", 1); safe_add(win, top + 7, x0 + 4, bar(volume_get(), 100, 20), accent()); safe_add(win, top + 7, x0 + 25, f"{volume_get():>3}%", accent())
            if player.state == "error": center(win, top + 8, player.error[:block], 6)
            elif player.notice and player.notice[1] > now: center(win, top + 8, player.notice[0][:block], player.notice[2])
            ly = top + 10
            if player.index < list_top: list_top = player.index
            if player.index >= list_top + list_h: list_top = player.index - list_h + 1
            list_top = max(0, min(list_top, max(0, count - list_h)))
            for i in range(list_top, min(count, list_top + list_h)):
                y = ly + i - list_top; current = i == player.index
                safe_add(win, y, x0, "▶" if current else " ", accent())
                cached = AUDIO_META.get(str(player.tracks[i])); tail = video_clock(cached["duration"]) if cached and cached.get("duration") else ""
                safe_add(win, y, x0 + 2, f"{i + 1:>3}. {player.tracks[i].stem}"[:max(10, block - 4 - len(tail))], accent() if current else 1)
                if tail: safe_add(win, y, x0 + block - len(tail), tail, 1)
            if list_top > 0: safe_add(win, ly, x0 + block + 1, "▲", accent())
            if list_top + list_h < count: safe_add(win, ly + list_h - 1, x0 + block + 1, "▼", accent())
            hint_add(win, h - 4, 2, "space play/pause │ ←→ -/+ 5 s │ PgUp/PgDn +/- 30 s │ ↑↓ volume"[:max(10, w - 4)], 5)
            hint_add(win, h - 3, 2, "n / p next / previous │ s shuffle │ r repeat │ m sound on/off"[:max(10, w - 4)], 5)
            hint_add(win, h - 2, 2, "l track list │ Home restart │ x stop │ q back, the music goes on"[:max(10, w - 4)], 5)
            win.refresh()
            win.timeout(150 if player.state == "playing" else 250)
            try: key = normalize_key(win, win.getch())
            finally: win.timeout(-1)
            if key in (-1, curses.KEY_RESIZE): continue
            if key in (ord("q"), 27): keep = True; return
            elif key == ord("x"): return
            elif key == ord(" "): player.toggle()
            elif key == curses.KEY_LEFT: player.seek(-5)
            elif key == curses.KEY_RIGHT: player.seek(5)
            elif key in PAGE_UP_KEYS: player.seek(30)
            elif key in PAGE_DOWN_KEYS: player.seek(-30)
            elif key in (curses.KEY_UP, ord("+"), ord("=")):
                volume_change(VOLUME_STEP)
                if player.muted: player.muted = False; player.level_changed(now=True)
                else: player.level_changed()
                player.flash(f"volume {volume_get()}%", 1.2, 4)
            elif key in (curses.KEY_DOWN, ord("-"), ord("_")):
                volume_change(-VOLUME_STEP); player.level_changed(); player.flash(f"volume {volume_get()}%", 1.2, 4)
            elif key == ord("m"): player.muted = not player.muted; player.level_changed(now=True)
            elif key == ord("n"): player.advance(False)
            elif key == ord("p"): player.previous()
            elif key == ord("s"): player.set_shuffle(not player.shuffle); player.flash("shuffle " + ("on" if player.shuffle else "off"), 1.5, 4)
            elif key == ord("r"):
                player.repeat = REPEAT_MODES[(REPEAT_MODES.index(player.repeat) + 1) % len(REPEAT_MODES)]; player.flash("repeat " + player.repeat, 1.5, 4)
            elif key in (curses.KEY_HOME, ord("0")): player._launch(0.0)
            elif key == ord("l"):
                labels = [f"{i + 1:>3}. {p.stem}" for i, p in enumerate(player.tracks)]
                chosen = music_pick(win, "TRACKS", labels, hint="↑↓ select │ ENTER play │ q back", selected=player.index)
                if chosen and chosen[0] == "choose": player.play_at(chosen[1])
    finally:
        MUSIC["attached"] = False
        if keep and player.state in ("playing", "paused"):
            MUSIC["last"] = player.index                              # the music goes on in the background
            music_notify(player)
        else:
            music_close()
        volume_save()
        try: win.timeout(-1)
        except Exception: pass


def fm_open_audio(win, target):
    # ENTER on an audio file in File Manager: the player opens; the audio files of the same folder are its list.
    siblings = []
    try:
        siblings = sorted([p for p in target.parent.iterdir() if p.is_file() and p.suffix.lower() in AUDIO_EXTS], key=music_natural)
    except OSError:
        pass
    if target not in siblings: siblings = [target]
    audio_player_screen(win, siblings, siblings.index(target), "AUDIO PLAYER")


def music_natural(path):
    return [int(t) if t.isdigit() else t for t in re.split(r"([0-9]+)", str(path).lower())]       # track 2 before track 10


def music_scan(root, limit=20000):
    # [(playlist name, [files])] of a music folder. Every folder inside it is a playlist (with everything below it); music lying directly
    # in the folder is one more list. With several lists "All music" comes first.
    root = Path(root); show_hidden = SETTINGS.get("show_hidden", False)

    def audio_in(folder):
        found = []
        for current, dirs, files in os.walk(folder):
            dirs[:] = sorted(d for d in dirs if show_hidden or not d.startswith("."))
            for name in files:
                if (show_hidden or not name.startswith(".")) and os.path.splitext(name)[1].lower() in AUDIO_EXTS: found.append(Path(current) / name)
            if len(found) >= limit: break
        return sorted(found, key=music_natural)

    loose = []; subs = []
    for entry in sorted(root.iterdir(), key=lambda p: p.name.lower()):
        if not show_hidden and entry.name.startswith("."): continue
        try:
            if entry.is_dir():
                files = audio_in(entry)
                if files: subs.append((entry.name, files))
            elif entry.suffix.lower() in AUDIO_EXTS: loose.append(entry)
        except OSError:
            continue
    loose.sort(key=music_natural)
    lists = []
    if subs:
        if loose: lists.append(("(files in this folder)", loose))
        lists += subs
    elif loose:
        lists.append((root.name or str(root), loose))
    if len(lists) > 1: lists.insert(0, ("All music", [p for _, files in lists for p in files]))
    return lists


def music_locations():
    # Places where music usually is: ~/Music and the mounted drives.
    found = []

    def add(path):
        try:
            if path.is_dir() and path not in found: found.append(path)
        except OSError:
            pass

    for name in ("Music", "music", "Музыка"): add(HOME / name)
    user = os.environ.get("USER") or ""
    for base in ("/media", "/media/" + user, "/run/media/" + user, "/mnt"):
        try:
            for path in sorted(Path(base).iterdir(), key=lambda p: p.name.lower()):
                if path.is_dir() and not path.name.startswith(".") and not (base == "/media" and path.name == user): add(path)
        except OSError:
            pass
    return found


def music_browse(win, start):
    # Folder browser: ENTER goes into a folder, the first line chooses the folder you are in.
    path = Path(start)
    if not path.is_dir(): path = HOME
    try: path = path.resolve()
    except OSError: pass
    while True:
        try: dirs = sorted([p for p in path.iterdir() if p.is_dir() and (SETTINGS.get("show_hidden") or not p.name.startswith("."))], key=lambda p: p.name.lower())
        except OSError: dirs = []
        up = path.parent != path
        labels = ["[ use this folder ]"] + (["[ .. up ]"] if up else []) + [p.name + "/" for p in dirs]
        chosen = music_pick(win, "CHOOSE THE MUSIC FOLDER", labels, hint="↑↓ select │ ENTER open │ q cancel", subtitle=str(path))
        if not chosen: return None
        at = chosen[1]
        if at == 0: return str(path)
        if up and at == 1: path = path.parent; continue
        path = dirs[at - (2 if up else 1)]


def music_choose_location(win, current=""):
    # Where the music lives: a usual place, any folder (browse) or a typed path. Returns the path or None.
    places = music_locations()
    labels = [str(p).replace(str(HOME), "~", 1) for p in places] + ["Browse folders…", "Type a path…"]
    chosen = music_pick(win, "MUSIC FOLDER", labels, hint="↑↓ select │ ENTER choose │ q cancel",
                        subtitle="Where is your music? Every folder inside it becomes a playlist.")
    if not chosen: return None
    at = chosen[1]
    if at < len(places): return str(places[at])
    if at == len(places): return music_browse(win, current or str(HOME))
    value = prompt(win, "Music folder path: ").strip()
    if PROMPT_CANCELLED or not value: return None
    path = Path(os.path.expanduser(value))
    if not path.is_dir():
        message_screen(win, ["This is not a folder:", value[:70]], 6, "MUSIC FOLDER"); return None
    try: return str(path.resolve())
    except OSError: return str(path)


def player_app(win):
    # Player (2.3): a music folder as a library. Every folder inside it is a playlist; ENTER opens the player for it. Music that plays in the
    # background is the first line of the list (ENTER shows its player again, x stops it).
    if AudioEngine.backend() is None:
        message_screen(win, ["Sound needs ffplay (package \"ffmpeg\") or mpv.", "Install one of them (sudo apt install ffmpeg) and open Player again."], 6, "PLAYER"); return
    root = SETTINGS.get("music_dir", "")
    if not root or not Path(root).is_dir():
        root = music_choose_location(win)
        if not root: return
        SETTINGS["music_dir"] = root; save_settings()
    selected = 0; lists = None
    while True:
        if lists is None:
            status, lists = run_task(win, "Looking for music…", lambda r=root: music_scan(r))
            if status == "cancel": return
            if status == "error":
                message_screen(win, ["Cannot read the music folder", explain_error(lists)[:200], root[:70]], 6, "PLAYER")
                lists = []
        live = MUSIC["player"]
        labels = ([f"♪ Now playing: {music_title(live)[:44]}  ({live.state})"] if live is not None else [])
        labels += [f"{name}  ({len(files)} track{'s' if len(files) != 1 else ''})" for name, files in lists]
        if not labels: labels = ["No music found here: press c to choose another folder"]
        picked = music_pick(win, "PLAYER", labels, hint="↑↓ select │ ENTER play │ c folder │ r rescan │ x stop music │ q back",
                            subtitle=root.replace(str(HOME), "~", 1), extra=(ord("c"), ord("r"), ord("x")), selected=selected)
        if picked is None: return
        selected = picked[-1]
        if picked[0] == "key":
            if picked[1] == ord("c"):
                new = music_choose_location(win, root)
                if new: root = new; SETTINGS["music_dir"] = root; save_settings(); selected = 0; lists = None
            elif picked[1] == ord("r"): lists = None
            elif picked[1] == ord("x"): music_close()
            continue
        if live is not None and selected == 0:
            audio_player_screen(win, None, resume=True); continue
        at = selected - (1 if live is not None else 0)
        if 0 <= at < len(lists): audio_player_screen(win, lists[at][1], 0, "PLAYER — " + lists[at][0])


# ─────────────────────────────────────────────
# Bad Apple (2.3, step 3): the video on the whole screen, in ASCII or Unicode (chosen at random at every start), one color
# ─────────────────────────────────────────────
# The video file is not part of VTOS: the app looks for it (a name with "bad" and "apple" in ~/Videos, ~/Downloads, ~, the VTOS folder ...), and
# when it is not there it offers to download it from the example repository or to take any file. The picture is decoded by ffmpeg as gray pixels;
# the sound goes through ffplay (↑↓ volume, as in every video). Esc or q leaves.

# The address is pinned to one commit of the repository and the file is checked (size and SHA-256), so a changed file cannot be slipped in.
BADAPPLE_URL = "https://github.com/bad-apple-lab/Bad-Apple/raw/80e39ed58d754e4de420b7a1c474e53e20a71ba3/badapple.mp4"
BADAPPLE_SIZE = 33253859
BADAPPLE_SHA256 = "d8339642fd3303a0c4971e1564515e82f69ef61b700ce17b681debb19404c23a"
BADAPPLE_FILE = CONFIG / "badapple.mp4"
BADAPPLE_RAMP = " .,:;-=+*oO#%@"                                    # from dark to bright: the white of the picture gets the heavy characters
BADAPPLE_TABLE = bytes(ord(BADAPPLE_RAMP[min(len(BADAPPLE_RAMP) - 1, v * len(BADAPPLE_RAMP) // 256)]) for v in range(256))
BADAPPLE_HALF = " ▀▄█"                                              # Unicode: two picture rows in one text row (top, bottom, both)
BADAPPLE_FPS = 30


class GrayStream(VideoStream):
    # ffmpeg decoding in the background like VideoStream, but 8-bit gray pixels (one byte each): the picture is black and white anyway.
    def __init__(self, source, start, width, height, fps):
        self.size = (width, height); self.frame_bytes = width * height; self.closing = False
        self.queue = queue.Queue(maxsize=24)
        command = ["ffmpeg", "-v", "error", "-nostdin"] + (["-ss", f"{start:.3f}"] if start > 0 else []) + [
            "-i", str(source), "-an", "-sn", "-vf", f"fps={fps},scale={width}:{height}:flags=area",
            "-f", "rawvideo", "-pix_fmt", "gray", "pipe:1"]
        self.proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
        self.thread = threading.Thread(target=self._pump, daemon=True); self.thread.start()


class AudioClock:
    # The sound of the video through ffplay that also tells where it really is (its status line on stderr). The picture follows this clock, so
    # the start delay of the sound (ffplay needs a moment) and any later delay cannot put the picture out of step.
    def __init__(self):
        self.proc = None; self.pos = None; self.stamp = 0.0; self.fallback = None; self.started = 0.0

    @staticmethod
    def available():
        return shutil.which("ffplay") is not None

    def start(self, source, position, volume):
        self.stop()
        command = ["ffplay", "-nodisp", "-autoexit", "-loglevel", "error", "-stats", "-vn", "-ss", f"{max(0.0, position):.3f}",
                   "-volume", str(max(0, min(100, int(volume)))), os.path.abspath(str(source))]
        try:
            self.proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        except OSError:
            self.proc = None; return False
        AUDIO_PROCS.append(self.proc)
        self.pos = None; self.stamp = 0.0; self.fallback = position; self.started = time.monotonic()
        threading.Thread(target=self._read, args=(self.proc,), daemon=True).start()
        return True

    def _read(self, proc):
        pending = b""
        try:
            while True:
                chunk = os.read(proc.stderr.fileno(), 512)
                if not chunk: break
                parts = (pending + chunk).replace(b"\n", b"\r").split(b"\r"); pending = parts.pop()
                for part in parts:
                    match = re.match(rb"\s*(-?\d+(?:\.\d+)?)\s+[A-Za-z-]+:", part)           # "  12.34 M-A: ..." (nan before the sound starts)
                    if match and proc is self.proc: self.pos = float(match.group(1)); self.stamp = time.monotonic()
        except Exception:
            pass

    def position(self, now):
        # Where the sound is (seconds); None while it has not started yet. When the sound cannot be heard at all (ffplay failed to
        # start) the clock goes on by itself after 3 seconds, so the picture never waits for nothing.
        if self.proc is None: return None
        if self.pos is not None: return max(0.0, self.pos + (now - self.stamp))
        if now - self.started > 3.0 or self.proc.poll() is not None: return self.fallback + (now - self.started) if self.fallback is not None else None
        return None

    def stop(self):
        proc = self.proc; self.proc = None
        if proc is not None:
            try: proc.kill(); proc.wait(timeout=2)
            except Exception: pass
            if proc in AUDIO_PROCS: AUDIO_PROCS.remove(proc)


def badapple_sound_file(win, path):
    # The sound of the video as a WAV file next to the VTOS settings (made once): a WAV starts at once and seeks exactly, unlike the video
    # file, whose sound can start at the key frame before the wanted second. Returns the WAV, or the video itself when ffmpeg cannot do it.
    try: stat = path.stat()
    except OSError: return path
    wav = CONFIG / f"badapple-sound-{stat.st_size}-{int(stat.st_mtime)}.wav"            # the name tells which video file it belongs to
    try:
        if wav.is_file() and wav.stat().st_size > 1000: return wav
    except OSError:
        pass

    def make():
        CONFIG.mkdir(parents=True, exist_ok=True)
        part = Path(str(wav) + ".part")
        result = subprocess.run(["ffmpeg", "-v", "error", "-nostdin", "-y", "-i", str(path), "-vn", "-ac", "2", "-ar", "44100", "-c:a", "pcm_s16le", "-f", "wav", str(part)],
                                capture_output=True, timeout=600)
        if result.returncode != 0 or not part.is_file() or part.stat().st_size < 1000:
            try: part.unlink()
            except OSError: pass
            raise RuntimeError("no sound")
        os.replace(part, wav)
        for other in CONFIG.glob("badapple-sound-*.wav"):                                # sounds of other / older video files are not needed
            if other != wav:
                try: other.unlink()
                except OSError: pass
        return wav

    status, value = run_task(win, "Preparing the sound", make)
    if status == "cancel": return None
    return value if status == "ok" else path


def badapple_find():
    # The Bad Apple video on this computer, or None.
    seen = []
    saved = SETTINGS.get("badapple_path", "")
    for candidate in ([Path(saved)] if saved else []) + [BADAPPLE_FILE]:
        try:
            if candidate.is_file(): return candidate
        except OSError:
            pass
    folders = [HOME / "Videos", HOME / "Downloads", HOME, CONFIG, Path.cwd(), Path("/usr/share/vtos"), Path("/opt/vtos")]
    for folder in folders:
        try:
            for path in sorted(folder.iterdir(), key=lambda p: p.name.lower()):
                name = path.name.lower()
                if "bad" in name and "apple" in name and path.suffix.lower() in VIDEO_EXTS and path.is_file() and path not in seen:
                    return path
        except OSError:
            continue
    return None


def badapple_download(win, dest):
    # Downloads the video (about 33 MB) with a progress bar. Returns the path, or None (cancelled / failed: a message was shown).
    state = {"done": 0, "total": 0, "error": None, "finished": False, "cancel": False}
    part = Path(str(dest) + ".part")

    def worker():
        try:
            CONFIG.mkdir(parents=True, exist_ok=True)
            request = urllib.request.Request(BADAPPLE_URL, headers={"User-Agent": FIND_UA})
            try: part.unlink()
            except OSError: pass
            descriptor = os.open(part, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)          # exclusive: never follows a planted link
            digest = hashlib.sha256()
            with urllib.request.urlopen(request, timeout=30) as response, os.fdopen(descriptor, "wb") as out:
                state["total"] = int(response.headers.get("Content-Length") or BADAPPLE_SIZE)
                while not state["cancel"]:
                    chunk = response.read(65536)
                    if not chunk: break
                    out.write(chunk); digest.update(chunk); state["done"] += len(chunk)
                    if state["done"] > BADAPPLE_SIZE: raise OSError("the file is larger than expected")
            if state["cancel"]: return
            if state["done"] != BADAPPLE_SIZE or not hmac.compare_digest(digest.hexdigest(), BADAPPLE_SHA256):
                raise OSError("the downloaded file is not the expected video (size or checksum differs): it was deleted")
            os.replace(part, dest)
        except BaseException as error:
            state["error"] = error
        finally:
            state["finished"] = True
            if state["cancel"] or state["error"]:
                try: part.unlink()
                except OSError: pass

    busy = IdleBusy(); busy.begin()
    threading.Thread(target=worker, daemon=True).start()
    try:
        try: curses.curs_set(0)
        except curses.error: pass
        while not state["finished"]:
            win.erase(); h, w = win.getmaxyx()
            done, total = state["done"], state["total"]
            center(win, h // 2 - 2, "Downloading the Bad Apple video", accent())
            center(win, h // 2, bar(done, total, 40) if total else "…", accent())
            center(win, h // 2 + 1, f"{done / 1048576:.1f} / {total / 1048576:.1f} MB" if total else f"{done / 1048576:.1f} MB", 1)
            hint_center(win, h // 2 + 3, "q / Esc cancel", 5)
            win.refresh(); win.timeout(150)
            try: key = win.getch()
            finally: win.timeout(-1)
            if key in (27, ord("q")): state["cancel"] = True; break
    finally:
        busy.end()
    for _ in range(40):                                              # the worker cleans up its part file
        if state["finished"]: break
        time.sleep(0.05)
    if state["cancel"]: return None
    if state["error"] is not None:
        message_screen(win, ["Cannot download the video", explain_error(state["error"])[:200], "You can also copy the file into ~/Videos yourself."], 6, "BAD APPLE")
        return None
    return dest


def badapple_get(win):
    # The video is not on the computer: download it or take a file the user names. Returns a path or None.
    chosen = pick_from_list(win, "BAD APPLE", ["Download the video (33 MB, from the example repository)", "Choose a video file…"],
                            hint="↑↓ select │ ENTER choose │ q back", subtitle="The Bad Apple video was not found on this computer.", subtitle_color=1)
    if not chosen: return None
    if chosen[1] == 0:
        path = badapple_download(win, BADAPPLE_FILE)
    else:
        value = prompt(win, "Path of the Bad Apple video file: ").strip()
        if PROMPT_CANCELLED or not value: return None
        path = Path(os.path.abspath(os.path.expanduser(value)))                           # an absolute path: a name starting with "-" is no option
        if not path.is_file():
            message_screen(win, ["This file does not exist:", value[:70]], 6, "BAD APPLE"); return None
        SETTINGS["badapple_path"] = str(path)
        try: save_settings()
        except Exception: pass
    return path


def badapple_grid(info, cols, rows, style):
    # (picture width, picture height in pixels, text columns, text rows): the picture fits the whole screen, the proportions stay
    gw, gh = image_fit(info["width"], info["height"], cols, rows)
    return (gw, gh * 2, gw, gh) if style == "unicode" else (gw, gh, gw, gh)


def badapple_rows(data, pw, ph, style):
    if style == "unicode":
        rows = []
        for y in range(0, ph - 1, 2):
            top = data[y * pw:(y + 1) * pw]; bottom = data[(y + 1) * pw:(y + 2) * pw]
            rows.append("".join(BADAPPLE_HALF[(a >> 7) | ((b >> 7) << 1)] for a, b in zip(top, bottom)))
        return rows
    text = data.translate(BADAPPLE_TABLE).decode("ascii")
    return [text[y * pw:(y + 1) * pw] for y in range(ph)]


def badapple_play(win, path, info, sound_source):
    style = "unicode" if GFX["unicode"] and random.random() < 0.5 else "ascii"        # ASCII or Unicode: chosen at random at every start
    audio = AudioClock() if (info["audio"] and AudioClock.available()) else None
    st = {"stream": None, "t0": None, "base": 0.0, "k": 0, "held": None, "paused": False, "pos": 0.0, "ended": False, "end_at": None,
          "term": None, "rows": [], "top": 0, "left": 0, "sound_at": None, "notice": None, "muted": False, "started": False, "last": 0.0}
    saved_skip = NOTIFY["skip_overlay"]; NOTIFY["skip_overlay"] = True                # nothing is drawn over the picture
    try: curses.curs_set(0)
    except curses.error: pass

    def media_time(now):
        # The time of the video that is on now. With sound the sound is the clock (None = it has not started yet: the picture waits for it).
        if st["paused"]: return st["pos"]
        if audio is not None: return audio.position(now)
        return None if st["t0"] is None else now - st["t0"]

    def begin(at, h, w):
        if st["stream"] is not None: st["stream"].close()
        pw, ph, gw, gh = badapple_grid(info, w, h, style)
        st["stream"] = GrayStream(path, at, pw, ph, BADAPPLE_FPS)
        st.update(base=at, k=0, held=None, t0=None, size=(pw, ph), top=max(0, (h - gh) // 2), left=max(0, (w - gw) // 2), rows=[])
        win.erase()

    def paint(now):
        win.erase(); h, w = win.getmaxyx()
        for y, line in enumerate(st["rows"]):
            try: win.addstr(st["top"] + y, st["left"], line, curses.color_pair(1))
            except curses.error: pass                                              # the last cell of the screen always reports an error
        if st["notice"] and st["notice"][1] > now: safe_add(win, h - 1, 0, f" {st['notice'][0]} ", 2)

    def flash(text, seconds, now):
        st["notice"] = (text, now + seconds); paint(now)

    def sound(at):
        # (Re)starts the sound at the second `at`; the picture waits until the sound reports that it plays. Sound off = volume 0, so the clock stays.
        if audio is not None and not st["paused"]: audio.start(sound_source, at, 0 if st["muted"] else volume_get())

    try:
        while True:
            now = time.monotonic(); idle_touch()
            h, w = win.getmaxyx()
            if (h, w) != st["term"]:                                                # first start, or the terminal was resized
                first = st["term"] is None; st["term"] = (h, w)
                begin(0.0 if first else st["last"], h, w)
                if first: sound(0.0)
            mt = media_time(now)
            if mt is not None: st["last"] = mt
            if st["sound_at"] is not None and now >= st["sound_at"]: st["sound_at"] = None; sound(st["last"])
            repaint = False
            if st["notice"] and st["notice"][1] <= now: st["notice"] = None; repaint = True        # the short note disappears
            if not st["paused"] and not st["ended"]:
                frame = None
                while True:
                    if st["held"] is None:
                        kind, data = st["stream"].pop()
                        if kind == "frame":
                            st["held"] = (st["base"] + st["k"] / BADAPPLE_FPS, data); st["k"] += 1; st["started"] = True
                            if audio is None and st["t0"] is None: st["t0"] = now - st["base"]        # no sound: the clock starts with the first picture
                        elif kind == "end": st["ended"] = True; st["end_at"] = now; break
                        else: break
                    mt = media_time(now)
                    if st["held"] is not None and mt is not None and st["held"][0] <= mt:
                        frame = st["held"][1]; st["held"] = None; continue         # frames that are already late are skipped, the last one wins
                    break
                if frame is not None:
                    pw, ph = st["size"]; st["rows"] = badapple_rows(frame, pw, ph, style); repaint = True
                if st["ended"] and not st["started"]:                              # nothing could be decoded
                    message_screen(win, ["Cannot decode this video", "Is ffmpeg installed and is the file a video?"], 6, "BAD APPLE"); return
            if repaint: paint(now)
            # the video is over: back to the menu (after the last picture has been shown for a moment; also when the end marker never came)
            if st["ended"] and st["held"] is None and st["end_at"] is not None and now - st["end_at"] > 0.8: return
            if info["duration"] and st["last"] > info["duration"] + 1.5: return
            win.refresh()
            win.timeout(20)
            try: key = normalize_key(win, win.getch())
            finally: win.timeout(-1)
            if key in (-1, curses.KEY_RESIZE): continue
            now = time.monotonic()
            if key in (ord("q"), 27): return
            elif key == ord(" ") and not st["ended"]:
                if st["paused"]:
                    st["paused"] = False
                    if audio is not None: sound(st["pos"])
                    else: st["t0"] = now - st["pos"]
                    flash("playing", 1.0, now)
                else:
                    st["pos"] = st["last"]; st["paused"] = True
                    if audio is not None: audio.stop()
                    flash("paused", 1.5, now)
            elif key in (curses.KEY_UP, curses.KEY_DOWN, ord("+"), ord("="), ord("-"), ord("_")):
                if audio is None: flash("This video has no sound", 2.0, now)
                else:
                    level = volume_change(VOLUME_STEP if key in (curses.KEY_UP, ord("+"), ord("=")) else -VOLUME_STEP)
                    if st["muted"] and level > 0: st["muted"] = False
                    st["sound_at"] = now + 0.25; flash(f"volume {level}%", 1.2, now)
            elif key == ord("m") and audio is not None:
                st["muted"] = not st["muted"]; st["sound_at"] = now; flash("sound off" if st["muted"] else f"volume {volume_get()}%", 1.2, now)
    finally:
        if st["stream"] is not None: st["stream"].close()
        if audio is not None: audio.stop()
        NOTIFY["skip_overlay"] = saved_skip; volume_save()
        try: win.clear()
        except curses.error: pass


def badapple_app(win):
    # Bad Apple: the video on the whole screen (ASCII or Unicode at random, one color). Esc or q leaves; at the end of the video the menu comes back.
    if shutil.which("ffmpeg") is None:
        message_screen(win, ["Bad Apple needs ffmpeg to decode the video.", "Install it: sudo apt install ffmpeg"], 6, "BAD APPLE"); return
    path = badapple_find() or badapple_get(win)
    if path is None: return
    try:
        info = video_probe(path)
    except Exception as error:
        message_screen(win, ["Cannot open this video", explain_error(error)[:200], str(path)[:70]], 6, "BAD APPLE"); return
    sound_source = badapple_sound_file(win, path) if info["audio"] else None
    if info["audio"] and sound_source is None: return                                # cancelled while the sound was prepared
    badapple_play(win, path, info, sound_source)


# ─────────────────────────────────────────────
# Security (2.3, step 5): basic cybersecurity tools
# ─────────────────────────────────────────────
# Port scanner, the open ports and connections of this computer, TLS certificate check, file hashes with verification (the DNS lookup is in Network),
# password strength, file integrity check (baseline of a folder) and a read-only security check of this computer.
# Use the network tools only on computers you own or are allowed to test.

SEC_COMMON_PORTS = [20, 21, 22, 23, 25, 26, 53, 67, 68, 69, 80, 81, 88, 110, 111, 113, 119, 123, 135, 137, 138, 139, 143, 161, 162, 179, 389, 427, 443, 445, 465,
                    500, 512, 513, 514, 515, 543, 544, 548, 554, 587, 631, 636, 646, 873, 990, 993, 995, 1025, 1080, 1194, 1433, 1521, 1723, 1883, 2049, 2082,
                    2083, 2181, 2375, 2376, 3000, 3128, 3306, 3389, 3690, 4444, 5000, 5060, 5222, 5432, 5601, 5672, 5900, 5984, 6000, 6379, 6667, 7001, 8000,
                    8008, 8080, 8081, 8443, 8888, 9000, 9090, 9092, 9200, 9300, 10000, 11211, 15672, 27017, 50000]
SEC_RISKY_PORTS = {21: "FTP sends passwords unencrypted", 23: "Telnet is unencrypted: use SSH", 69: "TFTP has no authentication", 110: "POP3 unencrypted",
                   135: "Windows RPC: should not be reachable from outside", 139: "NetBIOS: should not be reachable from outside",
                   143: "IMAP unencrypted", 161: "SNMP: check the community string", 445: "SMB: a frequent attack target", 512: "r-services: obsolete and insecure",
                   513: "r-services: obsolete and insecure", 514: "rsh / syslog: obsolete or open", 1433: "database: do not expose to the internet",
                   2375: "Docker API without TLS: full control of the host", 3306: "database: do not expose to the internet", 3389: "RDP: a frequent attack target",
                   5432: "database: do not expose to the internet", 5900: "VNC: often weak or no password", 6379: "Redis: often without a password",
                   9200: "Elasticsearch: often without authentication", 11211: "Memcached: do not expose", 27017: "MongoDB: often without authentication"}
SEC_COMMON_PASSWORDS = {"password", "123456", "12345678", "123456789", "1234567890", "qwerty", "qwerty123", "abc123", "111111", "123123", "iloveyou", "admin",
                        "welcome", "monkey", "dragon", "letmein", "login", "passw0rd", "master", "sunshine", "princess", "football", "baseball", "shadow", "superman",
                        "michael", "000000", "1q2w3e4r", "qazwsx", "zaq12wsx", "password1", "trustno1", "654321", "666666", "121212", "qwertyuiop", "1qaz2wsx",
                        "q1w2e3r4", "asdfgh", "asdfghjkl", "zxcvbnm", "root", "toor", "changeme", "default", "guest", "test", "user", "pass", "secret", "ubuntu",
                        "raspberry", "p@ssw0rd", "pa$$w0rd", "йцукен", "пароль", "привет", "123qwe", "qwe123", "1234", "12345", "123321", "7777777", "88888888"}


def sec_clean(text, limit=60):
    # Text that came from the network or from a file may hold control characters: only printable ones are shown.
    return "".join(ch if ch.isprintable() else "." for ch in str(text))[:limit]


def sec_progress(win, title, worker):
    # Runs worker(state) in a thread and shows its progress: state["done"] / state["total"] / state["note"]. Esc or q sets state["cancel"].
    # Returns the state (result, error, cancel).
    state = {"done": 0, "total": 0, "note": "", "cancel": False, "finished": False, "result": None, "error": None}

    def run():
        try: state["result"] = worker(state)
        except BaseException as error: state["error"] = error
        finally: state["finished"] = True

    busy = IdleBusy(); busy.begin()
    threading.Thread(target=run, daemon=True).start()
    try:
        try: curses.curs_set(0)
        except curses.error: pass
        while not state["finished"]:
            win.erase(); h, w = win.getmaxyx()
            center(win, h // 2 - 3, title, accent())
            if state["total"]: center(win, h // 2 - 1, bar(state["done"], state["total"], 40) + f" {state['done']}/{state['total']}", accent())
            if state["note"]: center(win, h // 2 + 1, state["note"][:max(10, w - 6)], 1)
            hint_center(win, h // 2 + 3, "q / Esc cancel", 5)
            win.refresh(); win.timeout(150)
            try: key = win.getch()
            finally: win.timeout(-1)
            if key in (27, ord("q")): state["cancel"] = True; break
    finally:
        busy.end()
    for _ in range(60):                                       # the worker notices the cancel
        if state["finished"]: break
        time.sleep(0.05)
    return state


def sec_report(win, title, lines):
    width = max(30, win.getmaxyx()[1] - 4)
    text_viewer(win, title, "\n".join(wrap_report(lines, width)))


def sec_fail(win, title, error):
    message_screen(win, [title + " failed", explain_error(error)[:200]], 6, "SECURITY")


# ── 1. port scanner ──────────────────────────────────────────────────────────────────────────────────────

def sec_parse_ports(text):
    # "22,80,8000-8100" -> sorted list of ports, or None when the text is not a valid list
    ports = set()
    try:
        for part in text.replace(" ", "").split(","):
            if not part: continue
            if "-" in part:
                low, high = (int(x) for x in part.split("-", 1))
                if not (1 <= low <= high <= 65535): return None
                ports.update(range(low, high + 1))
            else:
                port = int(part)
                if not 1 <= port <= 65535: return None
                ports.add(port)
    except ValueError:
        return None
    return sorted(ports) or None


def sec_banner(family, address, port, timeout):
    # What the service says by itself (SSH, FTP, SMTP ...); web servers are asked for their headers. Control characters are removed.
    try:
        with socket.socket(family, socket.SOCK_STREAM) as sock:
            sock.settimeout(timeout); sock.connect((address, port))
            data = b""
            try: data = sock.recv(120)
            except OSError: pass
            if not data and port in (80, 81, 8000, 8008, 8080, 8081, 8888):
                try: sock.sendall(b"HEAD / HTTP/1.0\r\n\r\n"); data = sock.recv(200)
                except OSError: pass
            return sec_clean(data.decode("latin-1").replace("\r", " ").replace("\n", " ").strip(), 70)
    except OSError:
        return ""


def sec_scan_ports(host, ports, timeout, state, workers=150):
    # TCP connect scan with a pool of threads. Returns (ip address, [(port, service, banner)], seconds).
    infos = socket.getaddrinfo(host, None, type=socket.SOCK_STREAM)
    family, address = infos[0][0], infos[0][4][0]
    todo = queue.Queue()
    for port in ports: todo.put(port)
    state["total"] = len(ports); found = []; lock = threading.Lock(); started = time.monotonic()

    def work():
        while not state["cancel"]:
            try: port = todo.get_nowait()
            except queue.Empty: return
            try:
                with socket.socket(family, socket.SOCK_STREAM) as sock:
                    sock.settimeout(timeout)
                    if sock.connect_ex((address, port)) == 0:
                        with lock: found.append(port)
                        state["note"] = f"open: {', '.join(str(p) for p in sorted(found)[:12])}"
            except OSError:
                pass
            with lock: state["done"] += 1

    threads = [threading.Thread(target=work, daemon=True) for _ in range(min(workers, len(ports)))]
    for thread in threads: thread.start()
    for thread in threads: thread.join()
    result = []
    for port in sorted(found):
        try: service = socket.getservbyport(port, "tcp")
        except OSError: service = "?"
        result.append((port, service, "" if state["cancel"] else sec_banner(family, address, port, 0.6)))
    return address, result, time.monotonic() - started


def sec_tool_scan(win):
    host = prompt(win, "Target host or IP address: ").strip()
    if PROMPT_CANCELLED or not host: return
    try: address = socket.getaddrinfo(host, None, type=socket.SOCK_STREAM)[0][4][0]
    except OSError as error: return sec_fail(win, "Name lookup", error)
    chosen = pick_from_list(win, "PORT SCANNER", ["Common ports (about 100, fast)", "Well-known ports 1-1024", "All ports 1-65535 (slow)", "Own list or range…"],
                            hint="↑↓ select │ ENTER choose │ q back", subtitle=f"Target: {host} ({address})", subtitle_color=1)
    if not chosen: return
    if chosen[1] == 0: ports = SEC_COMMON_PORTS
    elif chosen[1] == 1: ports = list(range(1, 1025))
    elif chosen[1] == 2: ports = list(range(1, 65536))
    else:
        ports = sec_parse_ports(prompt(win, "Ports (e.g. 22,80,8000-8100): "))
        if ports is None:
            message_screen(win, ["This is not a valid port list", "Example: 22,80,443,8000-8100"], 6, "PORT SCANNER"); return
    if not address.startswith("127.") and address != "::1":
        if prompt(win, f"Scan {address}? Only scan computers you own or may test. y/N: ").strip().lower() != "y": return
    timeout = 0.4 if (address.startswith(("127.", "10.", "192.168.")) or address == "::1") else 1.0
    state = sec_progress(win, f"Scanning {host} ({address})", lambda st: sec_scan_ports(host, ports, timeout, st))
    if state["error"] is not None: return sec_fail(win, "Scan", state["error"])
    if state["result"] is None: return
    address, found, seconds = state["result"]
    lines = [f"Port scan of {host} ({address})", f"{len(ports)} ports in {seconds:.1f} s" + ("  (cancelled: the result is partial)" if state["cancel"] else ""), ""]
    if not found: lines.append("No open ports found (closed or filtered by a firewall).")
    else:
        lines.append(f"{'PORT':<7}{'SERVICE':<14}BANNER")
        for port, service, banner in found: lines.append(f"{port:<7}{service:<14}{banner}")
        warnings = [f"  {port}: {SEC_RISKY_PORTS[port]}" for port, _, _ in found if port in SEC_RISKY_PORTS]
        if warnings: lines += ["", "Worth a look:"] + warnings
    sec_report(win, "PORT SCAN", lines)


# ── 2. open ports and connections of this computer ───────────────────────────────────────────────────────────────

def sec_local_sockets():
    # [(protocol, local address, local port, remote address, remote port, status, process)] of this computer.
    rows = []
    if psutil:
        try:
            for conn in psutil.net_connections(kind="inet"):
                name = ""
                if conn.pid:
                    try: name = psutil.Process(conn.pid).name()
                    except Exception: name = "?"
                rows.append(("tcp" if conn.type == socket.SOCK_STREAM else "udp", conn.laddr.ip if conn.laddr else "", conn.laddr.port if conn.laddr else 0,
                             conn.raddr.ip if conn.raddr else "", conn.raddr.port if conn.raddr else 0, conn.status, name))
            return rows
        except Exception:
            rows = []
    for proto, path in (("tcp", "/proc/net/tcp"), ("tcp", "/proc/net/tcp6"), ("udp", "/proc/net/udp"), ("udp", "/proc/net/udp6")):    # without psutil
        try: lines = Path(path).read_text().splitlines()[1:]
        except OSError: continue
        for line in lines:
            parts = line.split()
            try:
                (lip, lport), (rip, rport) = (p.rsplit(":", 1) for p in parts[1:3]); state_code = parts[3]
                decode = (lambda h: str(ipaddress.IPv4Address(int(h, 16).to_bytes(4, "little")))) if len(lip) == 8 else (lambda h: "::")
                status = {"0A": "LISTEN", "01": "ESTABLISHED"}.get(state_code, "OTHER") if proto == "tcp" else ("LISTEN" if state_code == "07" else "NONE")
                rows.append((proto, decode(lip), int(lport, 16), decode(rip) if int(rport, 16) else "", int(rport, 16), status, ""))
            except Exception:
                continue
    return rows


def sec_tool_local(win):
    status, rows = run_task(win, "Reading the sockets", sec_local_sockets)
    if status == "cancel": return
    if status == "error": return sec_fail(win, "Reading the sockets", rows)
    listening = sorted({(r[0], r[1], r[2], r[6]) for r in rows if r[5] == "LISTEN" or (r[0] == "udp" and not r[3])}, key=lambda r: (r[2], r[0]))
    lines = ["Listening on this computer  (! = reachable from other computers)", f"{'':<2}{'PROTO':<6}{'ADDRESS':<24}{'PORT':<7}PROCESS"]
    for proto, address, port, process in listening:
        exposed = address in ("0.0.0.0", "::", "")
        lines.append(f"{'!' if exposed else ' ':<2}{proto:<6}{address:<24}{port:<7}{process or '(not visible: needs root)'}" + (f"   {SEC_RISKY_PORTS[port]}" if exposed and port in SEC_RISKY_PORTS else ""))
    if not listening: lines.append("  nothing is listening")
    lines += ["", "Connections to other computers", f"{'PROTO':<6}{'LOCAL':<24}{'REMOTE':<30}PROCESS"]
    established = sorted((r for r in rows if r[5] == "ESTABLISHED"), key=lambda r: (r[3], r[4]))
    for proto, lip, lport, rip, rport, _, process in established: lines.append(f"{proto:<6}{lip + ':' + str(lport):<24}{rip + ':' + str(rport):<30}{process}")
    if not established: lines.append("  none")
    if os.geteuid() != 0: lines += ["", "Process names of other users are only visible when VTOS runs as root."]
    sec_report(win, "OPEN PORTS AND CONNECTIONS", lines)


# ── 3. TLS certificate check ────────────────────────────────────────────────────────────────────────────

def sec_tls_info(host, port):
    context = ssl.create_default_context()
    with socket.create_connection((host, port), timeout=8) as sock:
        with context.wrap_socket(sock, server_hostname=host) as tls:
            return tls.getpeercert(), tls.version(), tls.cipher()


def sec_tool_tls(win):
    value = prompt(win, "Host (and port, default 443): ").strip()
    if PROMPT_CANCELLED or not value: return
    host, _, port_text = value.partition(":")
    try: port = int(port_text) if port_text else 443
    except ValueError: port = 0
    if not host or not 1 <= port <= 65535:
        message_screen(win, ["Use: host or host:port"], 5, "TLS CHECK"); return
    status, info = run_task(win, f"Connecting to {host}:{port}", lambda: sec_tls_info(host, port))
    if status == "cancel": return
    if status == "error":
        lines = [f"TLS check of {host}:{port}", "", "The certificate could NOT be verified or the connection failed:", "  " + explain_error(info)]
        if isinstance(info, ssl.SSLCertVerificationError): lines += ["", "Do not trust this server: the certificate is invalid, expired, self-signed or for another name."]
        return sec_report(win, "TLS CHECK", lines)
    cert, version, cipher = info
    flat = lambda items: ", ".join(f"{k}={v}" for rdn in items for k, v in rdn)
    expires = ssl.cert_time_to_seconds(cert["notAfter"]); days = int((expires - time.time()) // 86400)
    sans = [v for k, v in cert.get("subjectAltName", ()) if k == "DNS"]
    lines = [f"TLS check of {host}:{port}", "", "Certificate is valid and trusted (chain and name verified).", "",
             f"Subject:   {flat(cert.get('subject', ()))}", f"Issuer:    {flat(cert.get('issuer', ()))}", f"Valid:     {cert['notBefore']}  to  {cert['notAfter']}",
             f"Expires in {days} days" + ("   ! renew soon" if days < 30 else ""), f"Names:     {', '.join(sans[:8])}{' ...' if len(sans) > 8 else ''}", "",
             f"Protocol:  {version}" + ("   ! outdated: use TLS 1.2 or 1.3" if version in ("TLSv1", "TLSv1.1", "SSLv3") else ""), f"Cipher:    {cipher[0]} ({cipher[2]} bits)"]
    sec_report(win, "TLS CHECK", lines)


# ── 4. file hashes ────────────────────────────────────────────────────────────────────────────────────────

def sec_hash_file(path, state):
    def make(name):
        try: return hashlib.new(name, usedforsecurity=False)          # a checksum for comparing files, not a safeguard
        except TypeError: return hashlib.new(name)  # nosec B324 - old Python without the parameter; still only a checksum

    hashes = {name: make(name) for name in ("md5", "sha1", "sha256", "sha512")}
    size = path.stat().st_size; state["total"] = max(1, size)
    with path.open("rb") as handle:
        while True:
            if state["cancel"]: return None
            chunk = handle.read(1 << 20)
            if not chunk: break
            for item in hashes.values(): item.update(chunk)
            state["done"] += len(chunk)
    return {name: item.hexdigest() for name, item in hashes.items()}, size


def sec_tool_hash(win):
    value = prompt(win, "File path: ").strip()
    if PROMPT_CANCELLED or not value: return
    path = Path(os.path.expanduser(value))
    if not path.is_file():
        message_screen(win, ["This is not a file:", value[:70]], 6, "FILE HASHES"); return
    state = sec_progress(win, f"Hashing {path.name}"[:60], lambda st: sec_hash_file(path, st))
    if state["error"] is not None: return sec_fail(win, "Hashing", state["error"])
    if state["result"] is None: return
    hashes, size = state["result"]
    expected = prompt(win, "Expected hash to compare (blank = none): ").strip().lower().replace(" ", "")
    lines = [f"File: {path}", f"Size: {size} bytes", ""] + [f"{name.upper():<7}{digest}" for name, digest in hashes.items()]
    if expected and not PROMPT_CANCELLED:
        match = [name for name, digest in hashes.items() if hmac.compare_digest(digest, expected)]
        lines += ["", f"Comparison: MATCH ({match[0].upper()}): the file is exactly the one that the hash belongs to." if match
                  else "Comparison: DIFFERENT! The file is not the expected one (damaged, changed or the wrong hash). Do not use it."]
    sec_report(win, "FILE HASHES", lines)


# ── 5. password strength ──────────────────────────────────────────────────────────────────────────────────

def sec_password_analysis(password):
    # (bits, [findings]) an estimate: the character pool and the length, minus repeats, sequences and common passwords. Nothing is stored.
    pool = 0
    for chars, size in ((string_lower, 26), (string_upper, 26), ("0123456789", 10)):
        if any(c in chars for c in password): pool += size
    if any(not c.isalnum() for c in password): pool += 33
    if any(ord(c) > 127 and c.isalpha() for c in password): pool += 60
    bits = len(password) * math.log2(pool) if pool else 0.0
    findings = []
    lowered = password.lower()
    if lowered in SEC_COMMON_PASSWORDS or lowered.rstrip("0123456789!") in SEC_COMMON_PASSWORDS:
        findings.append("It is (or starts with) one of the most used passwords: it is guessed in seconds."); bits = min(bits, 12)
    if len(set(password)) <= max(1, len(password) // 3): findings.append("Many repeated characters."); bits *= 0.5
    run = any(all(ord(password[i + k + 1]) - ord(password[i + k]) == 1 for k in range(3)) for i in range(len(password) - 3)) if len(password) >= 4 else False
    if run or any(row in lowered for row in ("qwert", "asdf", "zxcv", "йцук", "фыва")): findings.append("It contains a sequence (abcd, 1234, qwerty ...)."); bits *= 0.75
    if re.fullmatch(r"[A-Za-z]+\d{1,4}[!@#$%.]?", password): findings.append("Word + digits is the first pattern that attackers try."); bits *= 0.8
    if len(password) < 12: findings.append(f"Short ({len(password)} characters): use 12 or more, a passphrase of 4-5 random words is easy to remember.")
    return bits, findings


string_lower = "abcdefghijklmnopqrstuvwxyz"
string_upper = string_lower.upper()


def sec_time_text(seconds):
    for limit, divisor, name in ((60, 1, "seconds"), (3600, 60, "minutes"), (86400, 3600, "hours"), (86400 * 365, 86400, "days"), (86400 * 365 * 1000, 86400 * 365, "years")):
        if seconds < limit:
            count = max(1, round(seconds / divisor)); return f"{count} {name[:-1] if count == 1 else name}"
    return "thousands of years or more"


def sec_sha1(password):
    # SHA-1 is what the Have I Been Pwned service asks for; it protects nothing here (flagged so that analysers do not mistake it for a safeguard).
    try: return hashlib.sha1(password.encode("utf-8"), usedforsecurity=False).hexdigest().upper()
    except TypeError: return hashlib.sha1(password.encode("utf-8")).hexdigest().upper()  # nosec B324 - old Python; the service asks for SHA-1


def sec_pwned(password):
    # Have I Been Pwned: only the first 5 characters of the SHA-1 hash leave the computer (k-anonymity). Returns the number of known leaks.
    digest = sec_sha1(password)
    request = urllib.request.Request("https://api.pwnedpasswords.com/range/" + digest[:5], headers={"User-Agent": "VTOS", "Add-Padding": "true"})
    with urllib.request.urlopen(request, timeout=10) as response: body = response.read().decode("ascii", "replace")
    for line in body.splitlines():
        suffix, _, count = line.strip().partition(":")
        if suffix == digest[5:]: return int(count or 0)
    return 0


def sec_tool_password(win):
    password = prompt_secret(win, "Password to check (not shown, not stored; Esc cancels):")
    if not password: return
    bits, findings = sec_password_analysis(password)
    verdict = "VERY WEAK" if bits < 28 else "WEAK" if bits < 40 else "FAIR" if bits < 60 else "STRONG" if bits < 80 else "VERY STRONG"
    lines = [f"Length: {len(password)} characters", f"Estimated strength: {bits:.0f} bits  ->  {verdict}", "",
             f"Guessing it online (1000 tries/s):      {sec_time_text(2 ** min(bits, 200) / 2 / 1e3)}",
             f"Guessing it offline (10 billion/s):     {sec_time_text(2 ** min(bits, 200) / 2 / 1e10)}", ""]
    lines += findings or ["No obvious weak pattern found."]
    if prompt(win, "Check the known data leaks online? Only 5 characters of its hash are sent. y/N: ").strip().lower() == "y" and not PROMPT_CANCELLED:
        status, count = run_task(win, "Checking known leaks", lambda: sec_pwned(password))
        lines.append("")
        if status == "ok": lines.append(f"FOUND in {count} known data leaks: never use it again." if count else "Not found in the known data leaks.")
        elif status == "error": lines.append("The online check failed: " + explain_error(count))
    sec_report(win, "PASSWORD STRENGTH", lines)


# ── 6. file integrity (baseline of a folder) ────────────────────────────────────────────────────────────────

SEC_INTEGRITY_DIR = CONFIG / "integrity"


def sec_baseline_path(folder):
    return SEC_INTEGRITY_DIR / (hashlib.sha256(str(folder).encode("utf-8")).hexdigest()[:16] + ".json")


def sec_scan_folder(folder, state, limit=50000):
    # {relative path: [size, sha256]} of every regular file below the folder (symbolic links are not followed)
    files = []
    for current, dirs, names in os.walk(folder, followlinks=False):
        dirs.sort()
        for name in sorted(names):
            path = Path(current) / name
            if path.is_symlink() or not path.is_file(): continue
            files.append(path)
            if len(files) >= limit: break
        if len(files) >= limit: break
    state["total"] = len(files); table = {}
    for path in files:
        if state["cancel"]: return None
        state["note"] = path.name
        try:
            digest = hashlib.sha256()
            with path.open("rb") as handle:
                for chunk in iter(lambda: handle.read(1 << 20), b""): digest.update(chunk)
            table[str(path.relative_to(folder))] = [path.stat().st_size, digest.hexdigest()]
        except OSError:
            pass
        state["done"] += 1
    return table


def sec_tool_integrity(win):
    chosen = pick_from_list(win, "FILE INTEGRITY", ["Create a baseline of a folder (fingerprints of all files)", "Check a folder against its baseline"],
                            hint="↑↓ select │ ENTER choose │ q back", subtitle="Finds changed, new and deleted files: the sign of tampering.", subtitle_color=1)
    if not chosen: return
    value = prompt(win, "Folder: ").strip()
    if PROMPT_CANCELLED or not value: return
    folder = Path(os.path.expanduser(value))
    try: folder = folder.resolve()
    except OSError: pass
    if not folder.is_dir():
        message_screen(win, ["This is not a folder:", value[:70]], 6, "FILE INTEGRITY"); return
    state = sec_progress(win, f"Fingerprinting {folder.name or folder}"[:60], lambda st: sec_scan_folder(folder, st))
    if state["error"] is not None: return sec_fail(win, "Reading the folder", state["error"])
    if state["result"] is None: return
    table = state["result"]; path = sec_baseline_path(folder)
    if chosen[1] == 0:
        try:
            private_dir(SEC_INTEGRITY_DIR)
            path.write_text(json.dumps({"folder": str(folder), "created": time.strftime("%Y-%m-%d %H:%M:%S"), "files": table}), encoding="utf-8")
            os.chmod(path, 0o600)
        except OSError as error: return sec_fail(win, "Saving the baseline", error)
        message_screen(win, [f"Baseline saved: {len(table)} files", str(folder)[:70], "Check the folder later with the second option."], 4, "FILE INTEGRITY"); return
    try: baseline = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        message_screen(win, ["There is no baseline for this folder yet", "Create one first."], 6, "FILE INTEGRITY"); return
    old = baseline.get("files", {})
    changed = sorted(n for n in table if n in old and table[n][1] != old[n][1]); added = sorted(n for n in table if n not in old); gone = sorted(n for n in old if n not in table)
    lines = [f"Folder: {folder}", f"Baseline of {baseline.get('created', '?')}: {len(old)} files, now {len(table)}", ""]
    if not (changed or added or gone): lines.append("Everything is unchanged: no file was modified, added or deleted.")
    for title, names, mark in (("MODIFIED", changed, "~"), ("NEW", added, "+"), ("DELETED", gone, "-")):
        if names: lines += [f"{title} ({len(names)}):"] + [f"  {mark} {sec_clean(n, 200)}" for n in names[:200]] + (["  ..."] if len(names) > 200 else []) + [""]
    sec_report(win, "FILE INTEGRITY", lines)


# ── 7. security check of this computer (read-only) ───────────────────────────────────────────────────────────

def sec_read(path):
    try: return Path(path).read_text(errors="replace")
    except OSError: return None


def sec_service_active(*names):
    if shutil.which("systemctl") is None: return None
    for name in names:
        try:
            if subprocess.run(["systemctl", "is-active", "--quiet", name], timeout=5, capture_output=True).returncode == 0: return name
        except Exception:
            pass
    return ""


def sec_checks():
    # [(status, title, advice)]: status OK / WARN / INFO. Nothing is changed on the computer.
    results = []

    def add(status, title, advice=""): results.append((status, title, advice))

    if not sys.platform.startswith("linux"):
        return [("INFO", "The security check is written for Linux", "Other systems are not checked.")]
    if os.geteuid() == 0: add("WARN", "VTOS runs as root", "Work as a normal user and use sudo only when needed: a mistake or a bug has no limits as root.")
    else: add("OK", "VTOS runs as a normal user")
    firewall = sec_service_active("ufw", "nftables", "firewalld", "netfilter-persistent")
    if firewall: add("OK", f"A firewall service is active ({firewall})")
    elif firewall == "": add("WARN", "No active firewall service found", "Install and enable one: sudo apt install ufw && sudo ufw enable")
    sshd = sec_service_active("ssh", "sshd")
    if sshd:
        config = (sec_read("/etc/ssh/sshd_config") or "") + "\n" + "\n".join(sec_read(p) or "" for p in sorted(str(x) for x in Path("/etc/ssh/sshd_config.d").glob("*.conf")))
        def option(name, default):
            found = re.findall(r"^\s*" + name + r"\s+(\S+)", config, re.I | re.M)
            return found[0].lower() if found else default
        add("INFO", "An SSH server is running")
        if option("PermitRootLogin", "prohibit-password") == "yes": add("WARN", "SSH allows the root login with a password", "Set PermitRootLogin no in /etc/ssh/sshd_config.")
        if option("PasswordAuthentication", "yes") == "yes": add("WARN", "SSH accepts passwords", "Use keys and set PasswordAuthentication no (stops password guessing).")
        if option("PermitEmptyPasswords", "no") == "yes": add("WARN", "SSH accepts empty passwords", "Set PermitEmptyPasswords no.")
    exposed = sorted({(r[2], r[6]) for r in sec_local_sockets() if r[0] == "tcp" and r[5] == "LISTEN" and r[1] in ("0.0.0.0", "::")})
    if exposed: add("INFO", "Reachable from the network: " + ", ".join(f"{p}{'/' + n if n else ''}" for p, n in exposed[:10]), "Close what you do not need (see Open ports).")
    else: add("OK", "No service listens on all interfaces")
    for name, wanted, text in (("randomize_va_space", "2", "Address space randomisation (ASLR)"), ("tcp_syncookies", "1", "SYN flood protection")):
        value = (sec_read("/proc/sys/kernel/" + name) if name.startswith("rand") else sec_read("/proc/sys/net/ipv4/" + name))
        if value is not None: add("OK" if value.strip() == wanted else "WARN", f"{text}: {'on' if value.strip() == wanted else 'off'}", "" if value.strip() == wanted else f"sudo sysctl -w {'kernel' if name.startswith('rand') else 'net.ipv4'}.{name}={wanted}")
    for name, text in (("accept_redirects", "ICMP redirects are accepted"), ("send_redirects", "ICMP redirects are sent")):
        value = sec_read(f"/proc/sys/net/ipv4/conf/all/{name}")
        if value is not None and value.strip() == "1": add("WARN", text, f"sudo sysctl -w net.ipv4.conf.all.{name}=0")
    for path, limit, text in (("/etc/shadow", 0o007, "readable by everyone"), ("/etc/passwd", 0o002, "writable by everyone"), ("/etc/sudoers", 0o027, "too open")):
        try:
            mode = os.stat(path).st_mode & 0o777
            if mode & limit: add("WARN", f"{path} is {text} (mode {mode:o})", f"sudo chmod {'640' if 'shadow' in path else '644' if 'passwd' in path else '440'} {path}")
        except OSError:
            pass
    passwd = sec_read("/etc/passwd") or ""
    extra = [l.split(":")[0] for l in passwd.splitlines() if l.count(":") >= 3 and l.split(":")[2] == "0" and l.split(":")[0] != "root"]
    empty = [l.split(":")[0] for l in passwd.splitlines() if l.count(":") >= 3 and l.split(":")[1] == ""]
    if extra: add("WARN", "More than one account with root rights: " + ", ".join(extra), "Only root should have UID 0.")
    if empty: add("WARN", "Accounts without a password: " + ", ".join(empty), "Set a password or lock them: sudo passwd -l NAME")
    try:
        mode = HOME.stat().st_mode & 0o777
        if mode & 0o002: add("WARN", f"Your home folder can be changed by every user (mode {mode:o})", f"chmod 750 {HOME}")
        elif mode & 0o005: add("INFO", f"Your home folder can be read by other users (mode {mode:o}, the usual default of Debian)", f"For more privacy: chmod 750 {HOME}")
        else: add("OK", "Your home folder is private")
    except OSError:
        pass
    try:
        mode = CONFIG.stat().st_mode & 0o777
        if mode & 0o077: add("WARN", f"The VTOS settings folder is open to other users (mode {mode:o})", f"chmod 700 {CONFIG}")
    except OSError:
        pass
    if lock_password_exists(): add("OK", "The VTOS lock screen has a password")
    else: add("WARN", "The VTOS lock screen has no password", "Set one in System Center / lock password.")
    writable = []
    for root in ("/etc", "/usr/local/bin", "/usr/bin", "/usr/sbin", "/bin", "/sbin"):
        for current, dirs, files in os.walk(root, followlinks=False):
            if current.count("/") > 3: dirs[:] = []; continue
            for name in files:
                try:
                    full = os.path.join(current, name)
                    if not os.path.islink(full) and os.stat(full).st_mode & 0o002: writable.append(full)
                except OSError:
                    pass
    if writable: add("WARN", f"{len(writable)} system files are writable by everyone, e.g. {writable[0]}", "sudo chmod o-w FILE   (anybody could change these programs / settings)")
    else: add("OK", "No system file in /etc and the program folders is writable by everyone")
    if shutil.which("apt-get"):
        try:
            out = subprocess.run(["apt-get", "-s", "upgrade"], capture_output=True, text=True, timeout=25, env=child_env()).stdout
            pending = [l for l in out.splitlines() if l.startswith("Inst ")]; security = [l for l in pending if "security" in l.lower()]
            if security: add("WARN", f"{len(security)} security updates are waiting", "sudo apt update && sudo apt upgrade")
            elif pending: add("INFO", f"{len(pending)} updates are waiting", "sudo apt upgrade")
            else: add("OK", "No updates are waiting (as far as the package lists know)")
        except Exception:
            add("INFO", "The update state could not be read")
    return results


def sec_tool_check(win):
    status, results = run_task(win, "Checking this computer", sec_checks)
    if status == "cancel": return
    if status == "error": return sec_fail(win, "Check", results)
    mark = {"OK": "[ OK ]", "WARN": "[WARN]", "INFO": "[INFO]"}
    warns = sum(1 for r in results if r[0] == "WARN")
    lines = [f"Security check of {platform.node()}   (read-only: nothing was changed)", f"{len(results)} checks, {warns} warning{'s' if warns != 1 else ''}", ""]
    for state_text, title, advice in sorted(results, key=lambda r: {"WARN": 0, "INFO": 1, "OK": 2}[r[0]]):
        lines.append(f"{mark[state_text]} {title}")
        if advice: lines.append(f"       -> {advice}")
    sec_report(win, "SECURITY CHECK", lines)


SEC_TOOLS = [("Port scanner", sec_tool_scan), ("Open ports and connections of this computer", sec_tool_local), ("Security check of this computer", sec_tool_check),
             ("TLS certificate check", sec_tool_tls), ("File hashes and verification", sec_tool_hash),
             ("Password strength", sec_tool_password), ("File integrity (baseline of a folder)", sec_tool_integrity)]


def security_app(win):
    try: win.keypad(True)
    except Exception: pass
    selected = 0
    while True:
        picked = pick_from_list(win, "SECURITY", [name for name, _ in SEC_TOOLS], hint="↑↓ select │ ENTER run │ q back",
                                subtitle="Use the network tools only on computers you own or may test.", subtitle_color=5, selected=selected)
        if picked is None: return
        selected = picked[-1]
        SEC_TOOLS[selected][1](win)


LOGO_ART = [
    '                           █████          █████          ',
    '                                                         ',
    '                           █████             █████       ',
    '                                                         ',
    '█████        █████  ██████████████████          █████    ',
    '                                                         ',
    '  █████     █████          █████                    █████',
    '                                                         ',
    '   █████  █████            █████                █████    ',
    '                                                         ',
    '     ████████              █████             █████       ',
    '                                                         ',
    '       █████                ██████████    █████          ',
]

# ─────────────────────────────────────────────
# Boot screen, lock screen, shutdown screen (2.2)
# ─────────────────────────────────────────────

LOCK_FILE = CONFIG / "lock.json"
LOCK_ITERATIONS = 200_000
LOCK_MIN_ITERATIONS = 1_000          # sane bounds for the value read from lock.json (a huge value would hang the lock screen)
LOCK_MAX_ITERATIONS = 5_000_000
LOCK_MIN_LENGTH = 4                  # shortest allowed password (no spaces: Space unlocks the screen)
LOCK_FREE_TRIES = 3                  # wrong passwords in a row that cost nothing; then 2, 4, 8 ... 60 seconds of waiting
LOCK_STATE = {"fails": 0, "until": 0.0}

def lock_penalty(fails):
    if fails <= LOCK_FREE_TRIES: return 0
    return min(60, 2 ** (fails - LOCK_FREE_TRIES))

def draw_logo(win, color=1):
    # System logo (same art as on Desktop), centered both ways. Returns the top row.
    h, w = win.getmaxyx()
    top = max(0, (h - len(LOGO_ART)) // 2)
    for row, art_line in enumerate(LOGO_ART):
        center(win, top + row, art_line, color)
    return top

def load_lock_record():
    # {"salt": ..., "hash": ...}, or None when no password is set (the file does not exist).
    # A file that exists but cannot be read or understood is NOT "no password": treating it so would silently switch
    # the lock off. A {"damaged": True} record is returned instead; no password can unlock it (fail-closed).
    try:
        raw = LOCK_FILE.read_text(encoding="utf-8")
    except FileNotFoundError:
        return None
    except Exception:
        return {"damaged": True}
    try:
        data = json.loads(raw)
        iterations = data.get("iterations", LOCK_ITERATIONS) if isinstance(data, dict) else None
        if isinstance(data, dict) and isinstance(data.get("salt"), str) and isinstance(data.get("hash"), str) \
                and data["salt"] and data["hash"] \
                and isinstance(iterations, int) and not isinstance(iterations, bool) \
                and LOCK_MIN_ITERATIONS <= iterations <= LOCK_MAX_ITERATIONS:
            return data
    except Exception:
        pass
    return {"damaged": True}

def lock_file_present():
    # True when a lock password is set (or the lock file is damaged). Cheap: used while a long operation is running.
    try: return LOCK_FILE.exists()
    except OSError: return True

def lock_password_exists():
    return load_lock_record() is not None

def _lock_hash(password, salt_hex, iterations):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt_hex), iterations).hex()

def set_lock_password(password):
    salt = secrets.token_hex(16)
    record = {"salt": salt, "iterations": LOCK_ITERATIONS, "hash": _lock_hash(password, salt, LOCK_ITERATIONS)}
    # Atomic write: the new record is written next to the old one and then swapped in, so an interrupted write
    # (power loss, full disk) can never leave a half-written lock.json that would disable the lock.
    temp = LOCK_FILE.with_name(LOCK_FILE.name + ".tmp")
    try:
        try: temp.unlink()
        except OSError: pass
        descriptor = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)     # private from the first byte, never follows a link
        with os.fdopen(descriptor, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(record)); handle.flush(); os.fsync(handle.fileno())
        os.replace(temp, LOCK_FILE)
    finally:
        try: temp.unlink()
        except OSError: pass

def check_lock_password(password, record=None):
    record = record or load_lock_record()
    if record is None: return True
    if record.get("damaged"): return False
    try:
        expected = _lock_hash(password, record["salt"], int(record.get("iterations", LOCK_ITERATIONS)))
        return hmac.compare_digest(expected, record["hash"])
    except Exception:
        return False

def remove_lock_password():
    # Raises OSError when the file cannot be deleted.
    try: LOCK_FILE.unlink()
    except FileNotFoundError: pass

def prompt_secret(win, message):
    # Reads a line without showing it (stars instead). Returns None if cancelled with Esc.
    win.timeout(-1)
    buffer = ""
    while True:
        h, w = win.getmaxyx()
        safe_add(win, h - 3, 2, " " * max(0, w - 4), 1)
        safe_add(win, h - 2, 2, " " * max(0, w - 4), 1)
        safe_add(win, h - 3, 2, message, 5)
        safe_add(win, h - 2, 2, "❯ " + "•" * len(buffer), 4)
        win.refresh()
        try: ch = win.get_wch()
        except curses.error: continue
        if ch in ("\n", "\r") or ch == curses.KEY_ENTER: return buffer
        if ch == "\x1b": return None
        if ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE: buffer = buffer[:-1]
        elif isinstance(ch, str) and ch.isprintable() and len(buffer) < 64: buffer += ch

def manage_lock_password(win):
    # Settings → Lock password. Returns (message, color).
    existing = load_lock_record()
    if existing is not None and existing.get("damaged"):
        return ("Lock file is damaged: delete " + str(LOCK_FILE).replace(str(HOME), "~") + " in another terminal", 6)
    if existing is None:
        first = prompt_secret(win, f"New password (at least {LOCK_MIN_LENGTH} characters, no spaces; Esc cancels):")
        if not first: return ("Cancelled: password not set", 5)
        if " " in first: return ("Password cannot contain spaces (Space unlocks the screen)", 6)
        if len(first) < LOCK_MIN_LENGTH: return (f"Password must have at least {LOCK_MIN_LENGTH} characters", 6)
        second = prompt_secret(win, "Confirm password:")
        if second is None: return ("Cancelled: password not set", 5)
        if second != first: return ("Passwords do not match: password not set", 6)
        try: set_lock_password(first)
        except OSError as error: return (f"Cannot save the password: {error.strerror or error}", 6)
        return ("Password created", 4)
    current = prompt_secret(win, "Enter the current password to remove it (Esc cancels):")
    if current is None: return ("Cancelled: password kept", 5)
    if check_lock_password(current):
        try: remove_lock_password()
        except OSError as error: return (f"Cannot remove the password: {error.strerror or error}", 6)
        return ("Password removed", 4)
    return ("Wrong password: password kept", 6)

def boot_sequence(win):
    # 1) white logo exactly 1 second, centered; settings are loaded while it is on screen.
    preload_graphics()                                  # Unicode / ASCII is known before the first symbol is drawn
    win.erase(); draw_logo(win, 1); win.refresh()
    started = time.monotonic()
    load_settings(); refresh_theme_pairs()
    remaining = 1.0 - (time.monotonic() - started)
    if remaining > 0: time.sleep(remaining)

    # 2) loading bar in the theme color under the logo. Real start-up work, no artificial delays:
    #    the bar advances as fast as the computer finishes each step.
    tasks = [
        apply_timezone,
        lambda: (platform.node(), platform.system(), platform.release(), platform.python_version(), platform.machine()),
        lambda: psutil and (psutil.cpu_percent(interval=None), psutil.virtual_memory(), psutil.boot_time()),
        lambda: psutil and psutil.sensors_battery(),
        lambda: (net_speed(), link_text()),
        lambda: (shutil.disk_usage("/"), private_dir(CONFIG), private_dir(DATA)),
        lambda: (NOTES.exists(), APP_CONFIG.exists()),
        lock_password_exists,
    ]

    def frame(done):
        h, w = win.getmaxyx()
        win.erase()
        top = draw_logo(win, 1)
        width = max(10, min(len(LOGO_ART[0]), w - 4))
        center(win, top + len(LOGO_ART) + 2, bar(done, len(tasks), width), accent())
        win.refresh()

    frame(0)
    for index, task in enumerate(tasks, 1):
        try: task()
        except Exception: pass
        frame(index)
    try: curses.flushinp()   # drop keys typed during boot
    except curses.error: pass

class _LockSignals:
    # While a password lock screen is shown, Ctrl+C, Ctrl+Z and Ctrl+\\ are ignored. Otherwise they would stop VTOS
    # (KeyboardInterrupt ends the program, SIGTSTP / SIGQUIT drop to the parent shell) without the password.
    NAMES = ("SIGINT", "SIGTSTP", "SIGQUIT")
    def __enter__(self):
        self.saved = {}
        for name in self.NAMES:
            number = getattr(signal, name, None)
            if number is None: continue
            try: self.saved[number] = signal.signal(number, signal.SIG_IGN)
            except (ValueError, OSError): pass          # not the main thread: nothing to do
        return self
    def __exit__(self, *exc):
        for number, handler in self.saved.items():
            try: signal.signal(number, handler if handler is not None else signal.SIG_DFL)
            except (ValueError, OSError, TypeError): pass
        return False

def lock_screen(win):
    saved = NOTIFY["skip_overlay"]; NOTIFY["skip_overlay"] = True        # 2.3: the lock screen draws the notes itself, in the center
    try:
        if load_lock_record() is None: return _lock_screen_inner(win)    # no password: nothing to protect
        with _LockSignals(): return _lock_screen_inner(win)
    finally:
        NOTIFY["skip_overlay"] = saved

def _lock_screen_inner(win):
    # Clock and date (follow Settings) in the upper part; the password line is the exact screen center.
    # Enter or Space unlocks (with a password it has to be typed first).
    record = load_lock_record()
    typed = ""; wrong = False
    try: win.keypad(True)
    except Exception: pass
    while True:
        wait_left = LOCK_STATE["until"] - time.monotonic()      # > 0: too many wrong passwords, input is ignored
        win.erase(); h, w = win.getmaxyx()
        show_clock = SETTINGS.get("lock_clock", True)       # Settings → Clock on lock screen
        if show_clock:
            clock_y = max(0, h // 2 - 10)
            draw_big_clock(win, clock_y, max(0, (w - CLOCK_WIDTH) // 2), center_ink=True)
            center(win, clock_y + CLOCK_HEIGHT + 2, date_text(), accent())
        if record is not None:
            field_y = h // 2
            field_x = max(0, (w - CLOCK_WIDTH) // 2)         # same left edge as the big clock (left of the center)
            safe_add(win, field_y, field_x, "❯", 4)
            if wait_left > 0: safe_add(win, field_y, field_x + 2, f"Too many wrong passwords. Wait {math.ceil(wait_left)} s", 6)
            elif wrong: safe_add(win, field_y, field_x + 2, "Wrong password. Try again", 6)
            elif typed: safe_add(win, field_y, field_x + 2, "•" * len(typed), accent())
            else: safe_add(win, field_y, field_x + 2, "Enter password", 1)
            if record.get("damaged"):
                center(win, field_y + 2, "Lock file is damaged: no password can unlock it", 6)
                center(win, field_y + 3, "Delete " + str(LOCK_FILE).replace(str(HOME), "~") + " in another terminal and restart VTOS", 5)
        elif not show_clock:
            center(win, h // 2, "Press Enter or Space to unlock", 1)
        note, note_count = notify_current()                  # 2.3: notes in the center, under the clock face / the password
        if note:
            if record is not None: note_y = h // 2 + (5 if record.get("damaged") else 2)
            elif show_clock: note_y = max(0, h // 2 - 10) + CLOCK_HEIGHT + 4
            else: note_y = h // 2 + 2
            center(win, min(h - 1, note_y), notification_text(note, note_count)[:max(1, w - 4)], NOTIFY_COLORS.get(note["kind"], 2))
        state = battery_state()                               # 2.3: bottom right: BAT, % and AC; colored like the battery of the main menu
        if state: bat_text, bat_color = f"BAT {state[0]:.0f}%" + (" AC" if state[1] else ""), state[3]
        else: bat_text, bat_color = "BAT NO DATA", 6
        safe_add(win, h - 2, max(0, w - len(bat_text) - 2), bat_text, bat_color)
        win.refresh()
        win.timeout(250)
        try: ch = win.get_wch()
        except curses.error: continue      # no key: just redraw (the clock keeps running)
        finally: win.timeout(-1)
        if wait_left > 0: typed = ""; continue                  # keys typed during the wait are thrown away
        if ch in ("\n", "\r", " ") or ch == curses.KEY_ENTER:
            if record is None: return
            if not typed: wrong = True; continue                # an empty try is not counted
            if check_lock_password(typed, record):
                LOCK_STATE["fails"] = 0; LOCK_STATE["until"] = 0.0
                return
            LOCK_STATE["fails"] += 1
            delay = lock_penalty(LOCK_STATE["fails"])
            if delay: LOCK_STATE["until"] = time.monotonic() + delay
            wrong = True; typed = ""
        elif ch == "\x1b": typed = ""; wrong = False
        elif ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE: typed = typed[:-1]; wrong = False
        elif isinstance(ch, str) and ch.isprintable() and len(typed) < 64: typed += ch; wrong = False

def shutdown_screen(win):
    # Centered white logo (no bar) for exactly 1 second, then VTOS shuts down at once.
    win.erase(); draw_logo(win, 1); win.refresh()
    time.sleep(1.0)
    try: curses.flushinp()   # keys typed meanwhile must not leak into the shell
    except curses.error: pass


# ─────────────────────────────────────────────
# Shared helpers for network apps (2.2)
# ─────────────────────────────────────────────

FIND_UA = "Mozilla/5.0 (X11; Linux x86_64; rv:128.0) Gecko/20100101 Firefox/128.0 VTOS-Find/" + VERSION


def run_task(win, title, func, hint="Esc / q cancel", color=None):
    busy = IdleBusy(); busy.begin()                    # a task is running: no automatic sleep / lock meanwhile
    try: return _run_task(win, title, func, hint, color)
    finally: busy.end()


def _run_task(win, title, func, hint="Esc / q cancel", color=None):
    # Runs func() in a background thread while a spinner is shown (the interface never freezes).
    # Returns ("ok", value), ("error", exception) or ("cancel", None).
    result = {}

    def worker():
        try: result["value"] = func()
        except BaseException as error: result["error"] = error

    thread = threading.Thread(target=worker, daemon=True)
    thread.start()
    frames = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏" if GFX["unicode"] else "|/-\\"; step = 0
    try: curses.curs_set(0)
    except curses.error: pass
    while thread.is_alive():
        win.erase(); h, w = win.getmaxyx()
        center(win, h // 2, f"{frames[step % len(frames)]}  {title}"[:max(10, w - 4)], accent() if color is None else color)
        hint_center(win, h // 2 + 2, hint, 5)
        try: win.move(h - 1, 0)       # if a terminal ignores "hide cursor", it at least sits in the corner
        except curses.error: pass
        win.refresh()
        win.timeout(120)
        try: key = win.getch()
        finally: win.timeout(-1)
        if key in (27, ord("q")): return ("cancel", None)
        step += 1
    if "error" in result: return ("error", result["error"])
    return ("ok", result.get("value"))


def explain_error(error):
    if isinstance(error, UnsupportedRedirect): return str(error.reason)
    if isinstance(error, urllib.error.HTTPError): return f"HTTP {error.code} {error.reason}"
    if isinstance(error, urllib.error.URLError):
        reason = getattr(error, "reason", error)
        if isinstance(reason, socket.gaierror): return "Cannot resolve the host name (no internet or wrong address)"
        if isinstance(reason, (socket.timeout, TimeoutError)): return "Connection timed out"
        return f"Cannot connect: {reason}"
    if isinstance(error, (socket.timeout, TimeoutError)): return "Connection timed out"
    if isinstance(error, socket.gaierror): return "Cannot resolve the host name (no internet or wrong address)"
    return str(error) or error.__class__.__name__


def message_screen(win, lines, color=6, title=""):
    win.erase(); h, w = win.getmaxyx()
    if title: safe_add(win, 0, 2, f" {title} ", accent())
    shown = []
    for i, line in enumerate(lines):
        for part in (textwrap.wrap(str(line), max(10, w - 6)) or [""]): shown.append((part, color if i == 0 else 1))
    top = max(2, h // 2 - len(shown) // 2 - 1)
    for i, (part, part_color) in enumerate(shown): center(win, top + i, part, part_color)
    wait_key(win)


def normalize_url(url):
    # Adds https://, converts international host names (IDN) and escapes spaces/non-ASCII characters.
    url = url.strip()
    other = re.match(r"^(javascript|mailto|tel|data|file|about|blob|view-source|sms|magnet):", url, re.I)
    if other: raise ValueError(f"Only http:// and https:// addresses are supported ({other.group(1).lower()}: cannot be opened)")
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", url): url = "https://" + url
    parts = urllib.parse.urlsplit(url)
    if parts.scheme.lower() not in ("http", "https"): raise ValueError("Only http:// and https:// addresses are supported")
    if parts.username is not None or parts.password is not None:
        raise ValueError("Addresses with a user name and password (user:pass@host) are not supported")
    host = parts.hostname or ""
    if not host: raise ValueError("Address has no host name")
    if re.search(r"\s", host): raise ValueError("The host name contains a space")
    try: host = host.encode("idna").decode("ascii")
    except UnicodeError: pass
    netloc = f"[{host}]" if ":" in host else host
    if parts.port: netloc += f":{parts.port}"
    path = urllib.parse.quote(parts.path, safe="/%:@!$&'()*+,;=~-._")
    query = urllib.parse.quote(parts.query, safe="=&%:@!$'()*+,;/?~-._")
    return urllib.parse.urlunsplit((parts.scheme.lower(), netloc, path, query, ""))


def decode_content(body, encoding, limit):
    # Some servers send gzip / deflate even though "identity" was asked for. The result is cut at `limit` bytes.
    name = (encoding or "").strip().lower()
    if name in ("gzip", "x-gzip"): attempts = [16 + zlib.MAX_WBITS]
    elif name == "deflate": attempts = [zlib.MAX_WBITS, -zlib.MAX_WBITS]
    else: return body
    for wbits in attempts:
        try: return zlib.decompressobj(wbits).decompress(body, limit)
        except zlib.error: continue
    raise RuntimeError(f"the server sent data in a format that cannot be read ({name})")


PAGE_LIMIT = 3_000_000
FIND_COOKIE_FILE = CONFIG / "cookies.txt"
FIND_COOKIES = {"jar": None, "opener": None}


class UnsupportedRedirect(urllib.error.URLError):
    pass


class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    # Only http and https are followed: a redirect to ftp:, file: or another handler is refused with a clear message.
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.lower().startswith(("http://", "https://")):
            raise UnsupportedRedirect("The site redirects to an address that is not http or https (" + newurl.split(":", 1)[0][:20] + ":)")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


FIND_PLAIN_OPENER = urllib.request.build_opener(_SafeRedirect)


def find_cookie_jar():
    # Cookies of vt> Find (2.2): a login stays valid while VTOS runs. Cookies that have an expiry date are also kept
    # in a private file (mode 600) between runs, like a browser does; cookies without one are forgotten at exit.
    if FIND_COOKIES["jar"] is None:
        jar = http.cookiejar.MozillaCookieJar(str(FIND_COOKIE_FILE))
        if SETTINGS.get("find_save_cookies", False):                      # 2.3: only when the person chose it (Settings → Privacy)
            try: jar.load(ignore_discard=False, ignore_expires=False)
            except (OSError, ValueError): jar.clear()          # a missing or damaged file: start with no cookies (LoadError is an OSError)
        else:
            try: FIND_COOKIE_FILE.unlink()                      # session only: the file of an earlier version is not kept
            except OSError: pass
        FIND_COOKIES["jar"] = jar
        FIND_COOKIES["opener"] = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar), _SafeRedirect)
    return FIND_COOKIES["jar"]


def find_cookies_save():
    jar = FIND_COOKIES["jar"]
    if jar is None or not SETTINGS.get("find_save_cookies", False): return
    try:
        if not FIND_COOKIE_FILE.exists() and not any(cookie.expires for cookie in jar): return     # nothing worth keeping
        private_dir(CONFIG)
        os.close(os.open(FIND_COOKIE_FILE, os.O_WRONLY | os.O_CREAT, 0o600)); os.chmod(FIND_COOKIE_FILE, 0o600)
        jar.save(ignore_discard=False, ignore_expires=False)
    except (OSError, ValueError):
        pass


def find_cookies_clear():
    find_cookie_jar().clear()
    try: FIND_COOKIE_FILE.unlink()
    except OSError: pass


def http_get(url, timeout=8, limit=2_000_000, data=None, headers=None, cookies=False):
    # cookies=True: the request sends and stores cookies (pages the person opens), other requests (search engines,
    # previews of results, pictures) stay without them.
    request_headers = {"User-Agent": FIND_UA,
                       "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                       "Accept-Language": "en-US,en;q=0.8,ru;q=0.6",
                       "Accept-Encoding": "identity"}
    request_headers.update(headers or {})
    request = urllib.request.Request(url, data=data, headers=request_headers)
    if cookies: find_cookie_jar(); opened = FIND_COOKIES["opener"].open(request, timeout=timeout)
    else: opened = FIND_PLAIN_OPENER.open(request, timeout=timeout)
    with opened as response:
        body = decode_content(response.read(limit), response.headers.get("Content-Encoding"), limit)
        result = {"url": response.geturl(), "type": response.headers.get("Content-Type", "") or "",
                  "charset": response.headers.get_content_charset(), "body": body,
                  "status": getattr(response, "status", 200)}
    if cookies: find_cookies_save()
    return result


def decode_body(response):
    body = response["body"]; candidates = []
    if response.get("charset"): candidates.append(response["charset"])
    meta = re.search(rb'<meta[^>]+charset=["\']?\s*([\w-]+)', body[:4096], re.I)
    if meta: candidates.append(meta.group(1).decode("ascii", "ignore"))
    candidates.append("utf-8")
    for name in candidates:
        try: return body.decode(name)
        except (LookupError, UnicodeDecodeError): continue
    return body.decode("utf-8", "replace")


# ─────────────────────────────────────────────
# vt> Find: search engine parsers (2.2)
# ─────────────────────────────────────────────

def _classes(attrs):
    return (dict(attrs).get("class") or "").split()


def ddg_real_url(href):
    # DuckDuckGo wraps result links: //duckduckgo.com/l/?uddg=<real url>&rut=...
    if "uddg=" in href:
        query = urllib.parse.urlsplit(href).query
        values = urllib.parse.parse_qs(query).get("uddg")
        if values: return values[0]
    if href.startswith("//"): return "https:" + href
    return href


def bing_real_url(href):
    # Bing wraps result links: https://www.bing.com/ck/a?...&u=a1<base64 of the real url>
    try:
        parts = urllib.parse.urlsplit(href)
        if parts.netloc.endswith("bing.com") and parts.path.startswith("/ck/"):
            value = urllib.parse.parse_qs(parts.query).get("u", [""])[0]
            if value.startswith("a1"):
                raw = value[2:]; raw += "=" * (-len(raw) % 4)
                return base64.urlsafe_b64decode(raw).decode("utf-8", "replace")
    except Exception:
        pass
    return href


class _SearchParser(HTMLParser):
    # One parser for both engines; `mode` is "ddg" or "bing".
    def __init__(self, mode):
        super().__init__(convert_charrefs=True)
        self.mode = mode; self.results = []; self.cur = None
        self.cap = None; self.cap_tag = None; self.cap_depth = 0; self.in_h2 = False

    def _finish(self):
        cur, self.cur = self.cur, None
        if cur and cur["title"].strip() and cur["url"].lower().startswith(("http://", "https://")) and not cur.get("ad"):
            cur["title"] = " ".join(cur["title"].split()); cur["snippet"] = " ".join(cur["snippet"].split())
            if all(r["url"] != cur["url"] for r in self.results): self.results.append(cur)

    def _begin(self, name, tag):
        self.cap = name; self.cap_tag = tag; self.cap_depth = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs); cls = _classes(attrs)
        if self.cap and tag == self.cap_tag: self.cap_depth += 1
        if self.mode == "ddg":
            if tag == "a" and "result__a" in cls:
                href = a.get("href") or ""
                self._finish()
                self.cur = {"title": "", "url": ddg_real_url(href), "snippet": "", "ad": "/y.js" in href or "ad_domain=" in href}
                self._begin("title", "a")
            elif self.cur is not None and "result__snippet" in cls and tag in ("a", "div", "td"):
                self._begin("snippet", tag)
        else:
            if tag == "li" and "b_algo" in cls:
                self._finish(); self.cur = {"title": "", "url": "", "snippet": ""}
            elif self.cur is not None and tag == "h2": self.in_h2 = True
            elif self.cur is not None and tag == "a" and self.in_h2 and not self.cur["url"]:
                self.cur["url"] = bing_real_url(a.get("href") or ""); self._begin("title", "a")
            elif self.cur is not None and tag == "p" and not self.cur["snippet"] and self.cap is None:
                self._begin("snippet", "p")

    def handle_endtag(self, tag):
        if tag == "h2": self.in_h2 = False
        if self.cap and tag == self.cap_tag:
            if self.cap_depth: self.cap_depth -= 1
            else: self.cap = None

    def handle_data(self, data):
        if self.cur is not None and self.cap in ("title", "snippet"): self.cur[self.cap] += data

    def close(self):
        super().close(); self._finish()


def parse_search_html(page, mode):
    parser = _SearchParser(mode)
    parser.feed(page); parser.close()
    return parser.results


class _DdgNextParser(HTMLParser):
    # Finds the "Next" form of a DuckDuckGo results page: its hidden fields are what the next page needs.
    def __init__(self):
        super().__init__(convert_charrefs=True); self.forms = []; self.cur = None
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "form": self.cur = {"hidden": {}, "next": False}; self.forms.append(self.cur)
        elif tag == "input" and self.cur is not None:
            kind = (a.get("type") or "").lower()
            if kind == "hidden" and a.get("name"): self.cur["hidden"][a["name"]] = a.get("value") or ""
            elif kind == "submit" and (a.get("value") or "").strip().lower() in ("next", "next page"): self.cur["next"] = True
    def handle_endtag(self, tag):
        if tag == "form": self.cur = None


def ddg_next_state(page):
    parser = _DdgNextParser(); parser.feed(page); parser.close()
    for form in reversed(parser.forms):
        if form["next"] and form["hidden"]: return form["hidden"]
    return None


def ddg_fetch(query, state):
    # One DuckDuckGo page. state: None = first page, otherwise the hidden fields of the "Next" form of the previous page.
    fields = state if state else {"q": query, "b": "", "kl": "wt-wt"}
    response = http_get("https://html.duckduckgo.com/html/", timeout=10, data=urllib.parse.urlencode(fields).encode(),
                        headers={"Content-Type": "application/x-www-form-urlencoded", "Referer": "https://html.duckduckgo.com/"})
    page = decode_body(response)
    results = parse_search_html(page, "ddg")
    if not results and ("anomaly" in page or response["status"] == 202): raise RuntimeError("DuckDuckGo asked for a captcha")
    return results, (ddg_next_state(page) if results else None)


def bing_fetch(query, state):
    # One Bing page. state: None = first page, otherwise the number of the page (0-based).
    n = state or 0
    params = {"q": query, "setlang": "en"}
    if n: params["first"] = 1 + 10 * n
    results = parse_search_html(decode_body(http_get("https://www.bing.com/search?" + urllib.parse.urlencode(params), timeout=10)), "bing")
    return results, (n + 1 if results and n < 9 else None)


def search_duckduckgo(query): return ddg_fetch(query, None)[0]
def search_bing(query): return bing_fetch(query, None)[0]


SEARCH_ENGINES = [("DuckDuckGo", ddg_fetch), ("Bing", bing_fetch)]


def web_search(query):
    # Tries the engines one after another and returns a search session (first page of results).
    # Raises RuntimeError if every engine fails.
    problems = []
    for name, fetch in SEARCH_ENGINES:
        try:
            results, nxt = fetch(query, None)
            if results: return {"query": query, "engine": name, "fetch": fetch, "results": results, "next": nxt}
            problems.append(f"{name}: no results")
        except Exception as error:
            problems.append(f"{name}: {explain_error(error)}")
    raise RuntimeError("; ".join(problems))


def search_more(session, count):
    # Loads further result pages until the session holds `count` results or the engine has no more.
    # An error while paging only stops the paging: what is already loaded stays.
    rounds = 0
    while len(session["results"]) < min(count, 300) and session["next"] is not None and rounds < 8:
        rounds += 1
        try: results, nxt = session["fetch"](session["query"], session["next"])
        except Exception as error: session["next"] = None; session["error"] = explain_error(error); break
        known = {r["url"] for r in session["results"]}
        fresh = [r for r in results if r["url"] not in known]
        session["results"].extend(fresh); session["next"] = nxt if fresh else None
    return session


def search_first(query, count):
    return search_more(web_search(query), count)


def split_snippet(snippet):
    # First sentence = short description, the rest = bigger description.
    text = " ".join(snippet.split())
    if not text: return "", ""
    match = re.search(r"(?<=[.!?…])\s+(?=\S)", text)
    if match and match.start() >= 20: return text[:match.start()], text[match.end():]
    return text, ""


def fit_lines(text, width, count):
    # Wraps text to `count` lines of `width` characters; the last line ends with "…" if text was cut.
    lines = textwrap.wrap(text, max(10, width), break_long_words=True) if text else []
    if len(lines) > count:
        lines = lines[:count]; lines[-1] = lines[-1][:max(0, width - 1)].rstrip() + "…"
    return lines


class _MetaParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True); self.found = {}
    def handle_starttag(self, tag, attrs):
        if tag != "meta": return
        a = dict(attrs); key = (a.get("name") or a.get("property") or "").lower()
        if key in ("description", "og:description", "twitter:description") and a.get("content"): self.found.setdefault(key, a["content"])


def extract_meta_description(page):
    parser = _MetaParser(); parser.feed(page)
    for key in ("og:description", "description", "twitter:description"):
        if parser.found.get(key): return " ".join(parser.found[key].split())
    return ""


# ─────────────────────────────────────────────
# vt> Find: page parser (HTML → readable text)
# ─────────────────────────────────────────────

# Links inside page text are marked with invisible characters: LINK_START + (one char with the link number) ... LINK_END.
# They take no screen width; they let the browser underline links and highlight the selected one.
LINK_START = "\ue000"
LINK_END = "\ue001"


def link_tokens(text):
    # Yields (token, visible width): normal characters (1), start markers (2 characters, 0), end markers (0).
    i = 0; n = len(text)
    while i < n:
        c = text[i]
        if c == LINK_START: yield text[i:i + 2], 0; i += 2
        elif c == LINK_END: yield c, 0; i += 1
        else: yield c, 1; i += 1


def visible_len(text):
    return sum(w for _, w in link_tokens(text))


def strip_markers(text):
    return "".join(t for t, w in link_tokens(text) if w)


def cut_visible(text, width):
    out = []; used = 0; active = False
    for token, w in link_tokens(text):
        if w and used >= width: break
        if token == LINK_END: active = False
        elif w == 0: active = True
        out.append(token); used += w
    if active: out.append(LINK_END)
    return "".join(out)


def split_visible(word, size):
    pieces = []; current = []; used = 0
    for token, w in link_tokens(word):
        if w and used >= size: pieces.append("".join(current)); current = []; used = 0
        current.append(token); used += w
    if current: pieces.append("".join(current))
    return pieces


def wrap_marked(text, width, first="", rest=""):
    # Like textwrap.wrap, but link markers do not count as width.
    width = max(8, width); lines = []; cur = first; length = len(first); empty = True
    for word in re.findall(r"[^ \t\n\r\f\v]+", text):
        wl = visible_len(word); gap = 0 if empty else 1
        if length + gap + wl <= width:
            cur += ("" if empty else " ") + word; length += gap + wl; empty = False; continue
        if not empty: lines.append(cur); cur = rest; length = len(rest); empty = True
        if length + wl <= width: cur += word; length += wl; empty = False; continue
        for k, piece in enumerate(split_visible(word, max(1, width - length))):
            if k > 0: lines.append(cur); cur = rest; length = len(rest)
            cur += piece; length += visible_len(piece); empty = False
    if not empty or not lines: lines.append(cur)
    return lines


# Form controls are links of a special kind: they live in the same list (doc["links"]) and are marked in the text like
# links, so ↑↓ jumps over them in reading order. Their on-screen text is built at render time (their value changes).
FIELD_TOKEN = "\ue002"
FIELD_RE = re.compile(LINK_START + "(.)" + FIELD_TOKEN + LINK_END, re.S)
FIELD_NON_TEXT = {"checkbox", "radio", "submit", "image", "button", "reset", "hidden", "select"}


def is_text_field(entry):
    return entry.get("kind") == "field" and entry["ftype"] not in FIELD_NON_TEXT


def field_display(entry):
    # Returns (label before the control, text of the control). The control text has no spaces: it must not be wrapped.
    kind = entry["ftype"]
    if kind == "checkbox": return "", "[x]" if entry["checked"] else "[ ]"
    if kind == "radio": return "", "(•)" if entry["checked"] else "( )"
    if kind in ("submit", "image", "button", "reset"): return "", f"[ {entry.get('label') or 'Submit'} ]".replace(" ", "\u00a0")
    label = (entry.get("placeholder") or "")[:24]
    if kind == "select":
        shown = next((o["label"] for o in entry["options"] if o["value"] == entry["value"]), entry["value"])
        return label, f"[{(shown or '—')[:24].replace(' ', chr(0x2423))} ▾]"
    value = entry["value"]
    shown = ("•" * len(value) if kind == "password" else value).replace(" ", "\u2423").replace("\n", "\u21b5")
    width = 20
    if len(shown) > width: shown = "…" + shown[-(width - 1):]
    return label, "[" + shown.ljust(width, "_") + "]"


def expand_fields(text, links):
    if FIELD_TOKEN not in text: return text
    def replace(match):
        index = ord(match.group(1)) - 0xE100
        if not 0 <= index < len(links): return ""
        label, shown = field_display(links[index])
        return (label + ": " if label else "") + LINK_START + match.group(1) + shown + LINK_END
    return FIELD_RE.sub(replace, text)


CONTROL_CHARS = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f]")


class _PageParser(HTMLParser):
    SKIP = {"script", "style", "noscript", "template", "svg", "iframe", "object", "canvas", "datalist"}
    VOID = {"br", "hr", "img", "input", "meta", "link", "area", "base", "col", "embed", "source", "track", "wbr"}
    FLUSH = {"p", "div", "section", "article", "header", "footer", "nav", "main", "aside", "ul", "ol", "table", "thead",
             "tbody", "tfoot", "tr", "form", "blockquote", "dl", "dt", "dd", "figure", "figcaption", "details", "summary",
             "address", "body", "fieldset", "caption"}
    HEADINGS = {"h1", "h2", "h3", "h4", "h5", "h6"}

    def __init__(self, base):
        super().__init__(convert_charrefs=True)
        self.base = base; self.title = ""; self.in_title = False; self.skip = 0
        self.blocks = []; self.buf = []; self.kind = "p"; self.in_pre = 0
        self.links = []; self.open = []; self.images = []; self.in_video = 0; self.video_found = False
        self.forms = []; self.cur_form = None; self.select = None; self.option = None; self.textarea = None; self.button = None
        self.cell_seen = False; self.refresh = None; self.base_set = False

    def _close_option(self):
        # An <option> (like <td>, <li>, <p>) may have no end tag: it ends where the next option or the list ends.
        if self.option is None or self.select is None: self.option = None; return
        option = self.option; self.option = None
        option["label"] = " ".join(option["label"].split())
        if option["value"] is None: option["value"] = option["label"]
        self.select["options"].append(option)

    def _end_anchor(self):
        anchor = self.open.pop()
        if anchor["id"] is not None:
            self.links[anchor["id"]]["text"] = " ".join(anchor["text"].split())
            self.buf.append(LINK_END)

    def flush(self):
        # A link that continues in the next block is closed here and re-opened there.
        inner = next((a["id"] for a in reversed(self.open) if a["id"] is not None), None)
        if inner is not None: self.buf.append(LINK_END)
        text = "".join(self.buf); self.buf = []
        if self.in_pre: text = text.strip("\n")
        else: text = re.sub(r"\s*\u2502\s*$", "", " ".join(text.split()))
        if strip_markers(text).strip(): self.blocks.append({"t": "pre" if self.in_pre else self.kind, "text": text})
        if inner is not None: self.buf.append(LINK_START + chr(0xE100 + inner))

    def _add(self, text):
        self.buf.append(text)
        for anchor in self.open: anchor["text"] += text

    def _field(self, entry):
        if len(self.links) >= 500: return
        entry.update(kind="field", text="", url="", form=self.cur_form)
        index = len(self.links); self.links.append(entry)
        if self.cur_form is not None: self.forms[self.cur_form]["fields"].append(index)
        if entry["ftype"] != "hidden": self.buf.append(LINK_START + chr(0xE100 + index) + FIELD_TOKEN + LINK_END)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in self.SKIP:
            self.skip += 1; return
        if self.skip: return
        if tag == "base" and not self.base_set:                    # <base href>: relative links are counted from it
            href = (a.get("href") or "").strip()
            if href:
                joined = urllib.parse.urljoin(self.base, href)
                if joined.lower().startswith(("http://", "https://")): self.base = joined; self.base_set = True
        elif tag == "meta" and (a.get("http-equiv") or "").strip().lower() == "refresh" and self.refresh is None:
            found = re.match(r"\s*(\d+(?:\.\d+)?)\s*(?:[;,]\s*(?:url\s*=\s*)?['\"]?([^'\"]*))?", a.get("content") or "", re.I)
            if found and found.group(2) and found.group(2).strip():
                target = urllib.parse.urljoin(self.base, found.group(2).strip())
                if target.lower().startswith(("http://", "https://")): self.refresh = (float(found.group(1)), target)
        if tag == "img" and len(self.images) < 200:
            src = (a.get("src") or a.get("data-src") or "").strip()
            url = src if src.lower().startswith("data:image/") else urllib.parse.urljoin(self.base, src) if src else ""
            if url.lower().startswith(("http://", "https://", "data:image/")):
                self.images.append({"src": url, "alt": " ".join((a.get("alt") or a.get("title") or "").split())})
        if tag == "video": self.in_video += 1; self.video_found = False
        if tag in ("video", "source") and (tag == "video" or self.in_video) and not self.video_found and len(self.images) < 200:
            src = (a.get("src") or "").strip()
            if src and (tag == "video" or (a.get("type") or "video/").lower().startswith("video/")):
                url = urllib.parse.urljoin(self.base, src)
                if url.lower().startswith(("http://", "https://")):
                    self.images.append({"src": url, "alt": " ".join((a.get("title") or a.get("aria-label") or "").split()) or "video", "video": True})
                    self.video_found = True
        if tag == "title": self.in_title = True
        elif tag == "br": self.flush()
        elif tag == "hr": self.flush(); self.blocks.append({"t": "hr", "text": ""})
        elif tag in self.HEADINGS: self.flush(); self.kind = "h"
        elif tag == "li": self.flush(); self.kind = "li"
        elif tag == "pre": self.flush(); self.in_pre += 1
        elif tag == "form":
            self.flush()
            self.forms.append({"action": urllib.parse.urljoin(self.base, a.get("action") or ""),
                               "method": (a.get("method") or "get").lower(), "fields": []})
            self.cur_form = len(self.forms) - 1
        elif tag == "input":
            kind = (a.get("type") or "text").lower()
            if kind == "file": return
            entry = {"ftype": kind, "name": a.get("name") or "", "value": a.get("value") or "",
                     "checked": "checked" in a, "label": "",
                     "placeholder": a.get("placeholder") or a.get("aria-label") or a.get("title") or a.get("name") or ""}
            if kind in ("checkbox", "radio") and not entry["value"]: entry["value"] = "on"
            if kind in ("submit", "image", "button", "reset"):
                entry["label"] = a.get("value") or a.get("alt") or {"reset": "Reset"}.get(kind, "Submit")
            self._field(entry)
        elif tag == "textarea":
            self.textarea = {"ftype": "textarea", "name": a.get("name") or "", "value": "", "checked": False, "label": "",
                             "placeholder": a.get("placeholder") or a.get("aria-label") or a.get("name") or ""}
        elif tag == "select":
            self.select = {"ftype": "select", "name": a.get("name") or "", "value": "", "checked": False, "label": "",
                           "options": [], "placeholder": a.get("aria-label") or a.get("name") or ""}
        elif tag == "option" and self.select is not None:
            self._close_option()
            self.option = {"value": a.get("value"), "label": "", "selected": "selected" in a}
        elif tag == "button":
            self.button = {"ftype": (a.get("type") or "submit").lower(), "name": a.get("name") or "", "value": a.get("value") or "",
                           "checked": False, "label": "", "placeholder": ""}
        elif tag in ("td", "th"):
            if not self.in_pre:
                if self.cell_seen: self.buf.append(" \u2502 ")       # cells are separated even when </td> is left out
                self.cell_seen = True
        elif tag in self.FLUSH:
            self.flush()
            if tag in ("tr", "table", "thead", "tbody", "tfoot"): self.cell_seen = False
        elif tag == "a":
            while self.open: self._end_anchor()                    # a link cannot contain a link: an unclosed one ends here
            href = (a.get("href") or "").strip(); url = None
            if href and not href.startswith("#") and not href.lower().startswith(("javascript:", "mailto:", "tel:")):
                url = urllib.parse.urljoin(self.base, href)
                if not url.lower().startswith(("http://", "https://")): url = None
            entry = None
            if url and len(self.links) < 500:
                entry = len(self.links); self.links.append({"text": "", "url": url})
                self.buf.append(LINK_START + chr(0xE100 + entry))
            self.open.append({"url": url, "id": entry, "text": ""})
        elif tag == "img" and self.open and a.get("alt"): self._add(" " + a["alt"].strip() + " ")

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            self.skip = max(0, self.skip - 1); return
        if self.skip: return
        if tag == "video": self.in_video = max(0, self.in_video - 1)
        if tag == "title": self.in_title = False
        elif tag in self.HEADINGS or tag == "li": self.flush(); self.kind = "p"
        elif tag == "pre": self.flush(); self.in_pre = max(0, self.in_pre - 1)
        elif tag == "option" and self.option is not None and self.select is not None: self._close_option()
        elif tag == "select" and self.select is not None:
            self._close_option()
            entry = self.select; self.select = None; self.option = None
            options = entry["options"]
            chosen = next((o for o in options if o["selected"]), options[0] if options else None)
            entry["value"] = chosen["value"] if chosen else ""
            self._field(entry)
        elif tag == "textarea" and self.textarea is not None:
            entry = self.textarea; self.textarea = None; entry["value"] = entry["value"].strip("\n"); self._field(entry)
        elif tag == "button" and self.button is not None:
            entry = self.button; self.button = None
            entry["label"] = " ".join(entry["label"].split()) or entry["value"] or "Submit"; self._field(entry)
        elif tag == "form": self.flush(); self.cur_form = None
        elif tag in self.FLUSH:
            self.flush()
            if tag in ("tr", "table", "thead", "tbody", "tfoot"): self.cell_seen = False
        elif tag == "a" and self.open: self._end_anchor()

    def handle_data(self, data):
        data = CONTROL_CHARS.sub("", data)                          # a page cannot put terminal control characters on the screen
        if self.in_title: self.title += data
        elif self.skip: return
        elif self.select is not None:
            if self.option is not None: self.option["label"] += data
        elif self.textarea is not None: self.textarea["value"] += data
        elif self.button is not None: self.button["label"] += data
        else: self._add(data)

    def close(self):
        super().close()
        while self.open: self._end_anchor()                        # a link that was never closed ends with the page
        self.flush()


def html_to_blocks(page, base_url, info=None):
    # info (a dict) receives "refresh": (seconds, address) of a <meta http-equiv="refresh">. The page also gets a link to that address.
    parser = _PageParser(base_url)
    parser.feed(page); parser.close()
    if parser.refresh:
        if info is not None: info["refresh"] = parser.refresh
        if len(parser.links) < 500:
            index = len(parser.links); parser.links.append({"text": "Redirects to " + parser.refresh[1], "url": parser.refresh[1]})
            parser.blocks.insert(0, {"t": "p", "text": LINK_START + chr(0xE100 + index) + "This page redirects to " + parser.refresh[1] + LINK_END})
    return " ".join(parser.title.split()), parser.blocks, parser.links, parser.forms, parser.images


def error_page_response(error, url):
    # An error answer (404, 500...) often carries a readable page. Returns a response like http_get does, or raises RuntimeError.
    note = f"HTTP {error.code} {error.reason}"
    try:
        ctype = (error.headers.get("Content-Type") or "") if error.headers else ""
        body = error.read(500_000) if error.code >= 400 else b""
        if body and "html" in ctype.lower():
            return {"url": error.geturl() or url, "type": ctype, "charset": error.headers.get_content_charset(),
                    "body": decode_content(body, error.headers.get("Content-Encoding"), 500_000), "status": error.code}, note
    except Exception:
        pass
    raise RuntimeError(note)


def load_page(url, data=None, _hops=0):
    # data: bytes of a POST request body (form submission), None for a normal GET.
    url = normalize_url(url)
    headers = {"Content-Type": "application/x-www-form-urlencoded"} if data is not None else None
    status_note = None
    try: response = http_get(url, timeout=12, limit=PAGE_LIMIT, data=data, headers=headers, cookies=True)
    except urllib.error.HTTPError as error: response, status_note = error_page_response(error, url)
    ctype = response["type"].lower(); final = response["url"]; forms = []; images = []; picture = None; video = None
    cut = len(response["body"]) >= PAGE_LIMIT and status_note is None            # the page is longer than the limit
    if "html" in ctype or not ctype:
        info = {}
        title, blocks, links, forms, images = html_to_blocks(decode_body(response), final, info)
        refresh = info.get("refresh")
        if refresh and refresh[0] <= 1 and refresh[1] != final and _hops < 3 and data is None and status_note is None:
            return load_page(refresh[1], None, _hops + 1)                         # "refresh after 0 seconds" is a redirect, as in a browser
    elif ctype.startswith("text/") or any(x in ctype for x in ("json", "xml", "javascript")):
        title, blocks, links = final, [{"t": "pre", "text": CONTROL_CHARS.sub("", decode_body(response))}], []
    elif ctype.startswith("video/"):
        title, links = final, []; video = final
        blocks = [{"t": "p", "text": "This is a video. Press i to play it again, o to open it in your external browser."}]
    elif ctype.startswith("image/"):
        picture = response["body"]
        if len(picture) >= PAGE_LIMIT: picture = http_get(final, timeout=30, limit=IMAGE_MAX_BYTES, cookies=True)["body"]     # the page limit cut it off
        title, links = final, []; cut = False
        blocks = [{"t": "p", "text": "This is a picture. Press i to show it again, o to open it in your external browser."}]
    else:
        title, links = final, []; cut = False
        blocks = [{"t": "p", "text": f"This content ({ctype.split(';')[0]}) cannot be shown as text. Press d to download it, o to open it in your external browser."}]
    if status_note:
        blocks.insert(0, {"t": "h", "text": status_note}); title = status_note + (" — " + title if title and title != final else "")
    if not blocks: blocks = [{"t": "p", "text": "(This page has no readable text.)"}]
    if cut: blocks.append({"t": "p", "text": f"… The page is longer than {PAGE_LIMIT // 1_000_000} MB, the rest is not shown. Press d to download the whole page."})
    return {"url": final, "title": title or final, "blocks": blocks, "links": links, "forms": forms, "images": images, "image": picture, "video": video}


def render_page_lines(doc, width):
    # Wraps the page to the current terminal width. Returns [(text with link markers, kind)], kind: "h" heading, "n" normal.
    width = max(20, width); lines = []; blocks = doc["blocks"]
    for index, block in enumerate(blocks):
        kind, text = block["t"], expand_fields(block["text"], doc["links"])
        following = blocks[index + 1]["t"] if index + 1 < len(blocks) else None
        if kind == "hr": lines.append(("─" * width, "n")); continue
        if kind == "pre":
            lines += [(cut_visible(line.expandtabs(4), width), "n") for line in text.split("\n")]
        elif kind == "li":
            lines += [(line, "n") for line in wrap_marked(text, width, "• ", "  ")]
            if following == "li": continue
        else:
            lines += [(line, "h" if kind == "h" else "n") for line in wrap_marked(text, width)]
        lines.append(("", "n"))
    return lines


def analyze_page(lines):
    # Returns (link active at the start of each line, links in reading order, {link: (line, column)}).
    active = None; starts = []; first = {}
    for y, (text, _) in enumerate(lines):
        starts.append(active); x = 0
        for token, w in link_tokens(text):
            if token == LINK_END: active = None
            elif w == 0: active = ord(token[1]) - 0xE100
            else:
                if active is not None and active not in first: first[active] = (y, x)
                x += 1
    return starts, sorted(first, key=lambda k: first[k]), first


def draw_marked(win, y, x, text, active, kind, selected, fg, hl, limit):
    # Draws one page line: links are underlined, the selected link is highlighted.
    base = curses.color_pair(fg) | curses.A_BOLD if kind == "h" else curses.color_pair(1)
    segment = []; style = None; col = x

    def flush():
        nonlocal segment, col
        if segment and col < limit:
            shown = gfx(clean_text("".join(segment)))
            try: win.addstr(y, col, shown[:max(0, limit - col)], style)
            except curses.error: pass
            col += len(shown)
        else: col += len(segment)
        segment = []

    for token, w in link_tokens(text):
        if w == 0:
            flush(); active = None if token == LINK_END else ord(token[1]) - 0xE100; continue
        if active is None: wanted = base
        elif active == selected: wanted = curses.color_pair(hl) | curses.A_BOLD
        else: wanted = curses.color_pair(fg) | curses.A_UNDERLINE
        if wanted != style: flush(); style = wanted
        segment.append(token)
    flush()


# ─────────────────────────────────────────────
# vt> Find: browser view and results
# ─────────────────────────────────────────────

def find_pairs():
    # Returns (text color pair, highlight pair) for the color chosen in vt> Find.
    name = SETTINGS.get("find_color", "theme")
    color = THEMES.get(theme_name, THEMES["cyan"])["accent"] if name == "theme" else FIND_COLORS.get(name, curses.COLOR_CYAN)
    try:
        curses.init_pair(11, color, -1)
        curses.init_pair(12, curses.COLOR_BLACK, color)
    except curses.error:
        pass
    return 11, 12


def system_opener():
    # The program that opens a file or a link with the application chosen by the system.
    if os.name == "nt": return "startfile"
    for tool in ("xdg-open", "open", "termux-open"):
        if shutil.which(tool): return tool
    return None


def open_with_system(win, target):
    # File manager "o": opens a file or folder with the system application. Asks first if Settings say so. Returns a notice.
    if SETTINGS.get("confirm_external", True):
        if prompt(win, f"Open {target.name} with the system application? y/N: ").strip().lower() != "y": return ("Cancelled", 5)
    try:
        opener = system_opener()
        if opener is None: raise RuntimeError("no system opener found (xdg-open, open or termux-open)")
        if opener == "startfile": os.startfile(str(target))
        else: subprocess.Popen([opener, str(target)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, env=child_env())
        return (f"Opened with the system application: {target.name}", 4)
    except Exception as error:
        return (f"Cannot open: {error}", 6)


def find_open_external(win, url):
    # Only http / https links go to the system opener (a result or redirect could name file:, ftp: or another handler);
    # asks first if Settings say so.
    scheme = urllib.parse.urlsplit(url).scheme.lower()
    if scheme not in ("http", "https"): return (f"Not opened: only http and https links are opened ({scheme or 'no scheme'})"[:200], 6)
    if SETTINGS.get("confirm_external", True):
        shown = "".join(c for c in url if c.isprintable())
        if len(shown) > 60: shown = shown[:57] + "…"
        if prompt(win, f"Open {shown} in the external browser? y/N: ").strip().lower() != "y": return ("Cancelled", 5)
    try:
        opener = system_opener()
        if opener is None: raise RuntimeError("no system opener found (xdg-open, open or termux-open)")
        if opener == "startfile": os.startfile(url)
        else: subprocess.Popen([opener, url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, env=child_env())
        return ("Opened in the external browser", 4)
    except Exception as error:
        return (f"Cannot open: {error}", 6)


def find_link_picker(win, doc):
    links = [link for link in doc["links"] if link["text"]]
    if not links: return None
    selected = 0; offset = 0
    while True:
        fg, hl = find_pairs()
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, " vt> Find — links ", fg)
        hint_add(win, 1, 2, "↑↓ select │ ENTER follow │ q / ESC back", 5)
        visible = max(1, (h - 6) // 2)
        if selected < offset: offset = selected
        if selected >= offset + visible: offset = selected - visible + 1
        for i, link in enumerate(links[offset:offset + visible]):
            idx = i + offset; y = 3 + i * 2
            label = f"[{idx + 1}] {link['text']}"[:max(10, w - 8)]
            if idx == selected:
                safe_add(win, y, 2, "▶", fg); safe_add(win, y, 4, label, hl)
            else: safe_add(win, y, 4, label, fg)
            safe_add(win, y + 1, 7, link["url"][:max(10, w - 10)], 1)
        draw_scrollbar(win, 3, visible * 2, offset, visible, len(links), fg)
        safe_add(win, h - 2, 2, f"{selected + 1}/{len(links)}", 4)
        win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(len(links) - 1, selected + 1)
        elif key in PAGE_UP_KEYS: selected = max(0, selected - visible)
        elif key in PAGE_DOWN_KEYS: selected = min(len(links) - 1, selected + visible)
        elif key in (10, 13, curses.KEY_ENTER): return links[selected]["url"]


def scroll_to_line(line, scroll, visible, max_scroll):
    if line < scroll: return max(0, line - 1)
    if line >= scroll + visible: return min(max_scroll, line - visible + 2)
    return scroll


def find_submit_request(doc, entry):
    # Builds the request for a form from the current values of its controls.
    # Returns ("submit", {"url": ..., "data": bytes or absent}) or ("notice", (text, color)).
    if entry.get("form") is None: return ("notice", ("This control is not inside a form, so there is nothing to send", 5))
    form = doc["forms"][entry["form"]]; pairs = []
    for index in form["fields"]:
        item = doc["links"][index]; kind = item["ftype"]; name = item.get("name")
        if not name: continue
        if kind in ("submit", "image", "button", "reset"):
            if item is entry and kind in ("submit", "image"): pairs.append((name, item["value"]))
        elif kind in ("checkbox", "radio"):
            if item["checked"]: pairs.append((name, item["value"] or "on"))
        else: pairs.append((name, item["value"]))
    action = form["action"] or doc["url"]
    if form["method"] == "post": return ("submit", {"url": action, "data": urllib.parse.urlencode(pairs).encode()})
    parts = urllib.parse.urlsplit(action)
    return ("submit", {"url": urllib.parse.urlunsplit((parts.scheme, parts.netloc, parts.path, urllib.parse.urlencode(pairs), ""))})


def find_field_action(win, doc, index):
    # ENTER on a form control. Returns None (nothing more to do), ("submit", request) or ("notice", (text, color)).
    entry = doc["links"][index]; kind = entry["ftype"]; fg = find_pairs()[0]
    if kind == "checkbox":
        entry["checked"] = not entry["checked"]; return None
    if kind == "radio":
        if entry.get("form") is not None:
            for i in doc["forms"][entry["form"]]["fields"]:
                other = doc["links"][i]
                if other["ftype"] == "radio" and other.get("name") == entry.get("name"): other["checked"] = False
        entry["checked"] = True; return None
    if kind in ("submit", "image"): return find_submit_request(doc, entry)
    if kind in ("button", "reset"):
        return ("notice", ("This button needs JavaScript, which vt> Find does not run", 5))
    if kind == "select":
        labels = [o["label"] or o["value"] for o in entry["options"]]
        if not labels: return ("notice", ("This list has no options", 5))
        current = next((i for i, o in enumerate(entry["options"]) if o["value"] == entry["value"]), 0)
        chosen = pick_from_list(win, "SELECT", labels, subtitle=entry.get("placeholder") or "", selected=current, color=fg)
        if chosen: entry["value"] = entry["options"][chosen[1]]["value"]
        return None
    label = entry.get("placeholder") or entry.get("name") or "Text"
    if kind == "password":
        text = prompt_secret(win, f"{label} (hidden, Esc cancels):")
        if text is None: return None
    else:
        text = prompt(win, f"{label}: ", entry["value"])
        if PROMPT_CANCELLED: return None
    entry["value"] = text
    if entry.get("form") is not None:
        textual = [i for i in doc["forms"][entry["form"]]["fields"] if is_text_field(doc["links"][i])]
        if len(textual) == 1: return find_submit_request(doc, entry)     # a form with one text field is sent right away, like Enter in a browser
    return None


# ─────────────────────────────────────────────
# vt> Find (2.2): bookmarks, history, downloads, search in the page
# ─────────────────────────────────────────────

FIND_BOOKMARKS_FILE = CONFIG / "find_bookmarks.json"
FIND_HISTORY_FILE = CONFIG / "find_history.json"
FIND_HISTORY_MAX = 300
FIND_DOWNLOAD_DIR = HOME / "Downloads"


def find_store_load(path):
    # Bookmarks and history: a list of {"title", "url", "time"}. A damaged or hand-edited file never breaks the browser.
    try: data = json.loads(path.read_text(encoding="utf-8"))
    except Exception: return []
    items = []
    if not isinstance(data, list): return items
    for item in data:
        if isinstance(item, dict) and isinstance(item.get("url"), str) and item["url"].lower().startswith(("http://", "https://")):
            title = " ".join(str(item.get("title") or "").split()) or item["url"]
            items.append({"title": title, "url": item["url"], "time": " ".join(str(item.get("time") or "").split())})
    return items


def find_store_save(path, items):
    # Written next to the old file and then swapped in, so an interrupted write cannot destroy the list.
    temp = path.with_name(path.name + ".tmp")
    try:
        private_dir(CONFIG)
        temp.write_text(json.dumps(items, ensure_ascii=False, indent=1), encoding="utf-8")
        os.replace(temp, path)
    except OSError:
        try: temp.unlink()
        except OSError: pass


def find_history_add(doc):
    # Every page that was opened (most recent first, one entry per address).
    entry = {"title": " ".join(str(doc.get("title") or "").split())[:200] or doc["url"], "url": doc["url"], "time": time.strftime("%Y-%m-%d %H:%M")}
    items = [item for item in find_store_load(FIND_HISTORY_FILE) if item["url"] != entry["url"]]
    items.insert(0, entry)
    find_store_save(FIND_HISTORY_FILE, items[:FIND_HISTORY_MAX])


def find_bookmark_add(doc):
    # Returns a notice (text, color).
    marks = find_store_load(FIND_BOOKMARKS_FILE)
    if any(mark["url"] == doc["url"] for mark in marks): return ("This page is already in the bookmarks", 5)
    marks.append({"title": " ".join(str(doc.get("title") or "").split())[:200] or doc["url"], "url": doc["url"], "time": time.strftime("%Y-%m-%d %H:%M")})
    find_store_save(FIND_BOOKMARKS_FILE, marks)
    return (f"Bookmarked: {doc['title'][:60]}", 4)


def find_bookmarks_view(win):
    # Returns the address chosen with ENTER, or None.
    notice = None; selected = 0
    while True:
        marks = find_store_load(FIND_BOOKMARKS_FILE)
        labels = [f"{mark['title'][:36]:<36}  {mark['url']}" for mark in marks]
        subtitle = notice or (f"{len(marks)} bookmark{'s' if len(marks) != 1 else ''}" if marks else "No bookmarks yet: press a on a page to add it")
        chosen = pick_from_list(win, "vt> Find — BOOKMARKS", labels, hint="ENTER open │ d remove │ q back", subtitle=subtitle,
                                extra=(ord("d"),), selected=selected, color=find_pairs()[0])
        notice = None
        if chosen is None: return None
        if chosen[0] == "choose": return marks[chosen[1]]["url"]
        index = chosen[2]; removed = marks.pop(index); find_store_save(FIND_BOOKMARKS_FILE, marks)
        notice = f"Removed: {removed['title'][:50]}"; selected = max(0, min(index, len(marks) - 1))


def find_history_view(win):
    # Returns the address chosen with ENTER, or None.
    notice = None; selected = 0
    while True:
        items = find_store_load(FIND_HISTORY_FILE)
        labels = [f"{item['time'][:16]:<16}  {item['title'][:30]:<30}  {item['url']}" for item in items]
        subtitle = notice or (f"{len(items)} page{'s' if len(items) != 1 else ''}, the latest first" if items else "The history is empty")
        chosen = pick_from_list(win, "vt> Find — HISTORY", labels, hint="ENTER open │ d remove │ C clear all │ q back", subtitle=subtitle,
                                extra=(ord("d"), ord("C")), selected=selected, color=find_pairs()[0])
        notice = None
        if chosen is None: return None
        if chosen[0] == "choose": return items[chosen[1]]["url"]
        index = chosen[2]
        if chosen[1] == ord("C"):
            if prompt(win, "Delete the whole history? y/N: ").strip().lower() == "y":
                find_store_save(FIND_HISTORY_FILE, []); notice = "History cleared"; selected = 0
            else: notice = "Cancelled"
        else:
            removed = items.pop(index); find_store_save(FIND_HISTORY_FILE, items)
            notice = f"Removed: {removed['title'][:50]}"; selected = max(0, min(index, len(items) - 1))


def find_download_name(url, disposition=""):
    # The file name of a download: from Content-Disposition (also the filename*= form), otherwise from the address.
    name = ""
    match = re.search(r"filename\*\s*=\s*([^;]+)", disposition or "", re.I)
    if match:
        encoding, _, rest = match.group(1).strip().strip('"').partition("'"); _, _, text = rest.partition("'")
        if text:
            try: name = urllib.parse.unquote(text, encoding=encoding or "utf-8")
            except LookupError: name = urllib.parse.unquote(text)
    if not name:
        match = re.search(r'filename\s*=\s*(?:"([^"]*)"|([^;]+))', disposition or "", re.I)
        if match: name = (match.group(1) if match.group(1) is not None else match.group(2)).strip()
    if not name: name = urllib.parse.unquote(urllib.parse.urlsplit(url).path.rsplit("/", 1)[-1])
    name = name.replace("\\", "/").rsplit("/", 1)[-1]
    name = "".join(c for c in name if c.isprintable()).strip().lstrip(".").strip()       # no folders, no hidden file, no control characters
    if len(name) > 150:
        stem, dot, ext = name.rpartition(".")
        name = (stem[:max(1, 150 - len(ext) - 1)] + "." + ext) if dot and len(ext) < 20 else name[:150]
    return name or "download"


def find_download_work(url, state):
    # Runs in a thread. state: done / total (bytes, total 0 = unknown), name, path, cancel (Event). Raises on a failure.
    request = urllib.request.Request(url, headers={"User-Agent": FIND_UA, "Accept": "*/*", "Accept-Encoding": "identity"})
    find_cookie_jar(); part = None
    try:
        with FIND_COOKIES["opener"].open(request, timeout=15) as response:
            length = (response.headers.get("Content-Length") or "").strip()
            state["total"] = int(length) if length.isdigit() else 0
            state["name"] = find_download_name(response.geturl(), response.headers.get("Content-Disposition", ""))
            FIND_DOWNLOAD_DIR.mkdir(parents=True, exist_ok=True)
            part = FIND_DOWNLOAD_DIR / ("." + state["name"][:100] + "." + secrets.token_hex(3) + ".part")
            descriptor = os.open(part, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o666)       # never overwrites and never follows a link
            packed = (response.headers.get("Content-Encoding") or "").strip().lower()
            unpack = zlib.decompressobj(16 + zlib.MAX_WBITS) if packed in ("gzip", "x-gzip") else None      # like a browser: the file is saved unpacked
            with os.fdopen(descriptor, "wb") as handle:
                while True:
                    if state["cancel"].is_set(): raise InterruptedError("cancelled")
                    chunk = response.read(65536)
                    if not chunk: break
                    state["done"] += len(chunk)                                        # progress counts the bytes received
                    handle.write(unpack.decompress(chunk) if unpack else chunk)
                if unpack: handle.write(unpack.flush())
        if state["total"] and state["done"] != state["total"]: raise OSError("the connection was closed before the file was complete")
        target = fm_unique(FIND_DOWNLOAD_DIR / state["name"])                              # nothing is ever overwritten
        os.replace(part, target); part = None; state["path"] = target
    finally:
        if part is not None:
            try: part.unlink()
            except OSError: pass
    find_cookies_save()


def find_download(win, url):
    # Downloads a file into ~/Downloads with a progress indicator; q / Esc cancels. Returns a notice (text, color).
    try: url = normalize_url(url)
    except ValueError as error: return (str(error), 6)
    state = {"done": 0, "total": 0, "name": "", "path": None, "cancel": threading.Event()}; result = {}

    def worker():
        try: find_download_work(url, state)
        except BaseException as error: result["error"] = error

    thread = threading.Thread(target=worker, daemon=True); thread.start()
    busy = IdleBusy(); busy.begin(); started = time.monotonic(); step = 0
    frames = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏" if GFX["unicode"] else "|/-\\"
    try:
        try: curses.curs_set(0)
        except curses.error: pass
        while thread.is_alive():
            win.erase(); h, w = win.getmaxyx()
            elapsed = max(0.001, time.monotonic() - started); done, total = state["done"], state["total"]; speed = done / elapsed
            center(win, h // 2 - 4, f"{frames[step % len(frames)]}  Downloading"[:max(10, w - 4)], find_pairs()[0])
            center(win, h // 2 - 2, (state["name"] or url)[-max(10, w - 10):], 1)
            if total:
                center(win, h // 2, bar(done, total, max(10, min(40, w - 20))), find_pairs()[0])
                eta = f" │ about {int((total - done) / speed)} s left" if speed > 0 and done < total else ""
                center(win, h // 2 + 1, f"{fm_size_text(done)} of {fm_size_text(total)} │ {int(done * 100 / total)}% │ {fm_size_text(speed)}/s{eta}"[:max(10, w - 4)], 1)
            else:
                center(win, h // 2 + 1, f"{fm_size_text(done)} │ size unknown │ {fm_size_text(speed)}/s"[:max(10, w - 4)], 1)
            hint_center(win, h // 2 + 4, "q / Esc cancel"[:max(10, w - 4)], 5)
            win.refresh(); win.timeout(120)
            try: key = normalize_key(win, win.getch())
            finally: win.timeout(-1)
            if key in (27, ord("q")): state["cancel"].set(); break
            step += 1
        thread.join(3)
    finally:
        busy.end()
    seconds = time.monotonic() - started
    if state["cancel"].is_set(): return ("Download cancelled", 5)
    if "error" in result:
        error = result["error"]
        return (f"Download failed: {explain_error(error)}"[:200], 6)
    try: size = state["path"].stat().st_size
    except OSError: size = state["done"]
    text = f"Saved: {state['path']} ({fm_size_text(size)})"
    if seconds > 3: notify(f"Downloaded {state['path'].name}", "ok")
    return (text, 4)


def find_page_matches(lines, term):
    # Every place where `term` occurs in the wrapped page: [[(line, column, length), ...], ...]. A match that the wrapping
    # split over two lines has two parts. A term without capital letters ignores the case.
    if not term: return []
    smart = term == term.lower(); needle = term.lower() if smart else term
    plain = [strip_markers(text) for text, _ in lines]
    hay = []
    for text in plain:
        folded = text.lower() if smart else text
        hay.append(folded if len(folded) == len(text) else text)          # a few letters change length when lowered: keep the columns right
    found = []
    for index, text in enumerate(hay):
        pos = text.find(needle)
        while pos >= 0:
            found.append([(index, pos, len(needle))]); pos = text.find(needle, pos + len(needle))
        if index + 1 < len(hay):
            first = text.rstrip(); second = hay[index + 1]; stripped = second.lstrip()
            if first and stripped:
                joined = first + " " + stripped; offset = len(second) - len(stripped); pos = joined.find(needle)
                while pos >= 0:
                    end = pos + len(needle)
                    if pos < len(first) and end > len(first) + 1:
                        found.append([(index, pos, len(first) - pos), (index + 1, offset, end - len(first) - 1)])
                    pos = joined.find(needle, pos + 1)
    found.sort(key=lambda parts: (parts[0][0], parts[0][1]))
    return found


def find_browser(win, start_url):
    # Text browser. ↑↓ jump between links and form controls (links are underlined), ENTER follows a link or uses a control.
    # PgUp/PgDn/Space scroll, j/k scroll by a line, l = list of links, i = pictures and videos of the page, g = address, b = back, r = reload, o = system browser.
    # 2.2: / search in the page (n / N next / previous match, Esc clears), d download a file, a add bookmark, m bookmarks, h history, C delete cookies.
    try: win.keypad(True)
    except Exception: pass
    doc = None; history = []; scroll = 0; sel = None; pending = start_url; push = True; notice = None; cache = {}; search = None
    while True:
        if pending:
            target, pending = pending, None
            if isinstance(target, str): target = {"url": target}
            status, value = run_task(win, "Loading " + target["url"][:60], lambda t=target: load_page(t["url"], t.get("data")), color=find_pairs()[0])
            if status == "ok":
                if doc is not None and push: history.append((doc, scroll, sel))
                doc = value; scroll = 0; sel = None; cache = {}; search = None
                if target.get("data") is None: find_history_add(doc)                  # form answers (logins...) are not written to the history
                if doc.get("image"): image_open(win, doc["image"], doc["title"])        # a link straight to a picture
                elif doc.get("video"): video_open(win, doc["video"], doc["title"])      # ... or to a video
            else:
                if status == "error":
                    message_screen(win, [f"Cannot open the page: {explain_error(value)}", target["url"][:70]], 6, "vt> Find")
                if doc is None: return
            push = True
            continue
        fg, hl = find_pairs()
        win.erase(); h, w = win.getmaxyx()
        if cache.get("w") != w:
            lines = render_page_lines(doc, w - 4); starts, order, pos = analyze_page(lines)
            cache = {"w": w, "lines": lines, "starts": starts, "order": order, "pos": pos}
        lines, starts, order, pos = cache["lines"], cache["starts"], cache["order"], cache["pos"]
        visible = max(1, h - 8 + hg(3)); max_scroll = max(0, len(lines) - visible); scroll = max(0, min(scroll, max_scroll))   # rows 3..h-6; h-5 status; h-4, h-3, h-2 hints
        if search and cache.get("term") != search["term"]:          # the matches are found again for a new term or a new width
            cache["term"] = search["term"]; cache["matches"] = find_page_matches(lines, search["term"]); cache["by_line"] = {}
            for index, parts in enumerate(cache["matches"]):
                for row, col, length in parts: cache["by_line"].setdefault(row, []).append((index, col, length))
            if not cache["matches"]:
                notice = (f"Not found: {search['term']}"[:200], 5); search = None; cache.pop("term", None)
            else:
                if search["k"] < 0: search["k"] = next((i for i, parts in enumerate(cache["matches"]) if parts[0][0] >= scroll), 0)
                search["k"] = min(search["k"], len(cache["matches"]) - 1)
                scroll = scroll_to_line(cache["matches"][search["k"]][0][0], scroll, visible, max_scroll)
                now = [k for k in order if scroll <= pos[k][0] < scroll + visible]
                if sel is not None and sel not in now: sel = now[0] if now else None
        safe_add(win, 0, 2, f" vt> Find — {doc['title']} "[:max(10, w - 4)], fg)
        safe_add(win, 1, 2, doc["url"][:max(10, w - 4)], 5)
        if search: safe_add(win, 2, 2, f"/{search['term']}   match {search['k'] + 1} of {len(cache['matches'])}   (n next │ N previous │ Esc clear)"[:max(10, w - 4)], 4)
        for i in range(visible):
            row = scroll + i
            if row >= len(lines): break
            draw_marked(win, 3 + i, 2, lines[row][0], starts[row], lines[row][1], sel, fg, hl, w - 3)
        if search:                                                  # the matches are painted over the page text
            for i in range(visible):
                row = scroll + i
                for index, col, length in cache["by_line"].get(row, ()):
                    plain = clean_text(strip_markers(lines[row][0])); x = 2 + len(gfx(plain[:col])); shown = gfx(plain[col:col + length])
                    style = (curses.color_pair(1) | curses.A_REVERSE | curses.A_BOLD) if index == search["k"] else curses.color_pair(hl)
                    if x < w - 3:
                        try: win.addstr(3 + i, x, shown[:max(0, w - 3 - x)], style)
                        except curses.error: pass
        draw_scrollbar(win, 3, visible, scroll, visible, len(lines), fg)
        percent = 100 if max_scroll == 0 else int(scroll * 100 / max_scroll)
        safe_add(win, h - 5 + hg(3), max(2, w - 8), f"{percent:>3}%", 5)
        if notice: safe_add(win, h - 5 + hg(3), 2, notice[0][:max(0, w - 12)], notice[1])
        elif sel is not None:
            entry = doc["links"][sel]
            if entry.get("kind") == "field":
                action = {"checkbox": "toggle", "radio": "choose", "select": "choose an option", "submit": "send the form",
                          "image": "send the form", "button": "(needs JavaScript)", "reset": "(not supported)"}.get(entry["ftype"], "type text")
                safe_add(win, h - 5 + hg(3), 2, f"✎ {entry.get('name') or entry['ftype']} │ ENTER: {action}"[:max(0, w - 12)], fg)
            else: safe_add(win, h - 5 + hg(3), 2, ("→ " + entry["url"])[:max(0, w - 12)], fg)
        hint_add(win, h - 4, 2, "↑↓ links and fields │ ENTER follow link / use field │ PgUp PgDn (Ctrl+B Ctrl+F) Space scroll │ j k line"[:max(10, w - 4)], 5)
        hint_add(win, h - 3, 2, "l link list │ i pictures and videos │ g go to address │ b back │ r reload │ o system browser │ q close"[:max(10, w - 4)], 5)
        hint_add(win, h - 2, 2, "/ find in page │ n N next / previous │ d download │ a bookmark │ m bookmarks │ h history │ C cookies"[:max(10, w - 4)], 5)
        win.refresh(); key = timed_key(win)
        if key != -1: notice = None
        if KEY_DEBUG["unknown"]:
            notice = (f"Unknown key sequence: {KEY_DEBUG['unknown']} (not supported)", 5); KEY_DEBUG["unknown"] = ""
        if key == 27 and search: search = None                       # Esc first clears the search, then it closes the page
        elif key in (ord("q"), 27): return
        elif key == curses.KEY_DOWN:
            if sel is not None and sel in pos and order.index(sel) + 1 < len(order):
                sel = order[order.index(sel) + 1]; scroll = scroll_to_line(pos[sel][0], scroll, visible, max_scroll)
            elif sel is None and order and [k for k in order if pos[k][0] >= scroll]:
                sel = [k for k in order if pos[k][0] >= scroll][0]; scroll = scroll_to_line(pos[sel][0], scroll, visible, max_scroll)
            else: scroll += 1
        elif key == curses.KEY_UP:
            if sel is not None and sel in pos and order.index(sel) > 0:
                sel = order[order.index(sel) - 1]; scroll = scroll_to_line(pos[sel][0], scroll, visible, max_scroll)
            elif sel is None and order and [k for k in order if pos[k][0] < scroll + visible]:
                sel = [k for k in order if pos[k][0] < scroll + visible][-1]; scroll = scroll_to_line(pos[sel][0], scroll, visible, max_scroll)
            else: scroll -= 1
        elif key in (ord("j"), ord("k"), ord(" "), curses.KEY_HOME, curses.KEY_END) + PAGE_UP_KEYS + PAGE_DOWN_KEYS:
            if key == ord("j"): scroll += 1
            elif key == ord("k"): scroll -= 1
            elif key in PAGE_DOWN_KEYS or key == ord(" "): scroll += visible
            elif key in PAGE_UP_KEYS: scroll -= visible
            elif key == curses.KEY_HOME: scroll = 0
            else: scroll = max_scroll
            scroll = max(0, min(scroll, max_scroll))
            now = [k for k in order if scroll <= pos[k][0] < scroll + visible]
            if sel is not None and sel not in now: sel = (now[-1] if key in PAGE_UP_KEYS or key == curses.KEY_END else now[0]) if now else None
        elif key in (10, 13, curses.KEY_ENTER):
            if sel is None: notice = ("Select a link or a field with ↑↓ first" if order else "This page has no links or fields", 5)
            elif doc["links"][sel].get("kind") != "field": pending = doc["links"][sel]["url"]
            else:
                result = find_field_action(win, doc, sel); cache = {}
                if result and result[0] == "submit": pending = result[1]
                elif result: notice = result[1]
        elif key == ord("l"):
            if not any(not link.get("kind") and link["text"] for link in doc["links"]): notice = ("This page has no links", 5)
            else:
                url = find_link_picker(win, doc)
                if url: pending = url
        elif key == ord("i"):
            if doc.get("image"): image_open(win, doc["image"], doc["title"])
            elif doc.get("video"): video_open(win, doc["video"], doc["title"])
            elif not doc.get("images"): notice = ("This page has no pictures or videos", 5)
            else: find_image_picker(win, doc)
        elif key == ord("g"):
            text = prompt(win, "Address (URL): ", doc["url"]).strip()
            if text and not PROMPT_CANCELLED:
                try: pending = normalize_url(text)
                except ValueError as error: notice = (str(error), 6)
        elif key in (ord("b"), curses.KEY_BACKSPACE, 127, 8):
            if history: doc, scroll, sel = history.pop(); cache = {}; search = None
            else: notice = ("No previous page", 5)
        elif key == ord("r"): pending = doc["url"]; push = False
        elif key == ord("o"): notice = find_open_external(win, doc["url"])
        elif key == ord("/"):
            text = prompt(win, "Search in this page: ")
            if text and not PROMPT_CANCELLED: search = {"term": text, "k": -1}; cache.pop("term", None)
        elif key in (ord("n"), ord("N")):
            if not search: notice = ("Press / to search in this page first", 5)
            else:
                total = len(cache["matches"]); nxt = search["k"] + (1 if key == ord("n") else -1)
                if nxt >= total or nxt < 0: notice = ("Search started again from the other end of the page", 5)
                search["k"] = nxt % total
                scroll = scroll_to_line(cache["matches"][search["k"]][0][0], scroll, visible, max_scroll)
                now = [k for k in order if scroll <= pos[k][0] < scroll + visible]
                if sel is not None and sel not in now: sel = now[0] if now else None
        elif key == ord("d"):
            url = doc["links"][sel]["url"] if sel is not None and doc["links"][sel].get("kind") != "field" else doc["url"]
            text = prompt(win, "Download from (URL; Esc cancels): ", url).strip()
            if text and not PROMPT_CANCELLED: notice = find_download(win, text)
        elif key == ord("a"): notice = find_bookmark_add(doc)
        elif key == ord("m"):
            url = find_bookmarks_view(win)
            if url: pending = url
        elif key == ord("h"):
            url = find_history_view(win)
            if url: pending = url
        elif key == ord("C"):
            if prompt(win, "Delete all cookies? You will be logged out of every site. y/N: ").strip().lower() == "y":
                find_cookies_clear(); notice = ("Cookies deleted", 4)
            else: notice = ("Cancelled", 5)


# Pixel font: every "#" is drawn as two solid blocks (██), so the big text has no thin "shadow" strips.
FIND_PIXELS = {
    "v": ["     ", "#   #", "#   #", " # # ", "  #  "],
    "t": [" #  ", "####", " #  ", " #  ", " ## "],
    ">": ["#  ", " # ", "  #", " # ", "#  "],
    " ": [" ", " ", " ", " ", " "],
    "F": ["####", "#   ", "### ", "#   ", "#   "],
    "i": ["#", " ", "#", "#", "#"],
    "n": ["    ", "### ", "#  #", "#  #", "#  #"],
    "d": ["   #", "   #", " ###", "#  #", " ###"],
}


def find_logo_rows():
    # Returns 5 rows; each row is a list of (text, key): key "main" for "vt>", 0..3 for the letters F, i, n, d.
    word = "vt> Find"; rows = [[] for _ in range(5)]
    for index, char in enumerate(word):
        key = "main" if index < 4 else index - 4
        for y, pixels in enumerate(FIND_PIXELS[char]):
            rows[y].append(("".join("██" if c == "#" else "  " for c in pixels) + "  ", key))
    return rows


def find_letter_pairs():
    # 4 different random colors (new ones on every launch), blue included.
    import random
    return random.sample([1, 3, 4, 5, 6, 7, 8], 4)


FIND_TLDS = {"com", "org", "net", "io", "dev", "app", "edu", "gov", "info", "biz", "me", "co", "uk", "de", "fr", "eu", "tv",
             "cc", "xyz", "online", "site", "tech", "ai", "it", "pl", "nl", "es", "us", "ca", "au", "jp", "cn", "in", "br",
             "ru", "ua", "by", "kz", "cz", "se", "no", "fi", "ch", "at", "be", "pt", "tr", "kr", "mil", "int", "wiki", "blog"}

def find_url_from_input(text):
    # Returns a URL if the input looks like an address, otherwise None (= it is a search query).
    t = text.strip()
    if not t or " " in t: return None
    low = t.lower()
    if low.startswith(("http://", "https://")): return t
    if low.startswith("www."): return "https://" + t
    host = re.split(r"[/?#:]", low, 1)[0]
    if host == "localhost" or re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", host): return "http://" + t
    if "." in host and host.rsplit(".", 1)[1] in FIND_TLDS and re.fullmatch(r"[^\s/]+(:\d+)?([/?#]\S*)?", t): return "https://" + t
    return None


def find_results_view(win, session):
    # Returns ("search", new query) or None. Shows SETTINGS["find_results"] results per page; ← / → switch pages
    # (more results are loaded from the search engine on demand). One result = 6 lines: name, link, short text,
    # 2 lines of long text, a "─" separator.
    try: win.keypad(True)
    except Exception: pass
    query = session["query"]
    page = 0; selected = 0; first = 0; meta = {}; busy = {"url": None}; since = [time.monotonic(), -1]; notice = None

    def fetch_meta(url):
        try:
            response = http_get(normalize_url(url), timeout=6, limit=250_000)
            meta[url] = extract_meta_description(decode_body(response)) if "html" in response["type"].lower() else ""
        except Exception:
            meta[url] = ""
        finally:
            busy["url"] = None

    while True:
        fg, hl = find_pairs()
        win.erase(); h, w = win.getmaxyx()
        text_w = max(10, w - 8)
        size = max(1, int(SETTINGS.get("find_results", 10)))
        items = session["results"][page * size:(page + 1) * size]
        if not items and page > 0: page -= 1; continue
        selected = max(0, min(selected, len(items) - 1))
        more = session["next"] is not None or len(session["results"]) > (page + 1) * size
        safe_add(win, 0, 2, " vt> Find ", fg)
        head = f'"{query}" │ page {page + 1} │ results {page * size + 1}–{page * size + len(items)} │ {session["engine"]}' + (" │ more →" if more else "")
        safe_add(win, 1, 2, head[:max(10, w - 4)], 1)
        if notice: safe_add(win, 2, 2, notice[0][:max(0, w - 6)], notice[1])
        screen = max(1, (h - 6 + hg(2)) // 6)
        if selected < first: first = selected
        if selected >= first + screen: first = selected - screen + 1
        if since[1] != (page, selected): since[:] = [time.monotonic(), (page, selected)]
        current = items[selected]
        # The bigger description of the selected result is read from the site itself (after a short pause).
        if current["url"] not in meta and busy["url"] is None and time.monotonic() - since[0] > 0.4:
            busy["url"] = current["url"]
            threading.Thread(target=fetch_meta, args=(current["url"],), daemon=True).start()
        for n, result in enumerate(items[first:first + screen]):
            idx = n + first; y = 3 + n * 6
            short, rest = split_snippet(result["snippet"])
            if len(short) > text_w:
                cut = short.rfind(" ", 0, text_w - 1); cut = cut if cut > 20 else text_w - 1
                short, rest = short[:cut], (short[cut:].strip() + " " + rest).strip()
            site_text = meta.get(result["url"], "")
            long_text = rest or (site_text if site_text and site_text != result["snippet"] else "")
            long_lines = fit_lines(long_text, text_w, 2)
            if not long_lines and result["url"] == current["url"] and result["url"] not in meta and not rest: long_lines = ["…"]
            title = result["title"][:text_w]
            if idx == selected:
                safe_add(win, y, 2, "▶", fg); safe_add(win, y, 4, title, hl)
            else: safe_add(win, y, 4, title, fg)
            safe_add(win, y + 1, 4, result["url"][:text_w], 1)
            safe_add(win, y + 2, 4, short, fg)
            for k, line in enumerate(long_lines): safe_add(win, y + 3 + k, 4, line, 1)
            safe_add(win, y + 5, 2, "─" * max(1, w - 6), 1)
        draw_scrollbar(win, 3, screen * 6, first, screen, len(items), fg)
        hint_add(win, h - 3, 2, f"↑↓ select │ PgUp PgDn (Ctrl+B Ctrl+F) scroll │ ← → results page │ ENTER open   {selected + 1}/{len(items)}"[:max(10, w - 4)], 5)
        hint_add(win, h - 2, 2, "s new search │ g open address │ o open in system browser │ q back"[:max(10, w - 4)], 5)
        win.refresh()
        win.timeout(200)      # short wait: the bigger description appears as soon as it is loaded
        try: key = normalize_key(win, win.getch())
        finally: win.timeout(-1)
        if key != -1: notice = None
        if KEY_DEBUG["unknown"]:
            notice = (f"Unknown key sequence: {KEY_DEBUG['unknown']} (not supported)", 5); KEY_DEBUG["unknown"] = ""
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(len(items) - 1, selected + 1)
        elif key in PAGE_DOWN_KEYS: selected = min(len(items) - 1, selected + screen)
        elif key in PAGE_UP_KEYS: selected = max(0, selected - screen)
        elif key == curses.KEY_HOME: selected = 0
        elif key == curses.KEY_END: selected = len(items) - 1
        elif key == curses.KEY_LEFT:
            if page > 0: page -= 1; selected = 0; first = 0
            else: notice = ("This is the first page of results", 5)
        elif key == curses.KEY_RIGHT:
            need = (page + 1) * size + 1
            full = (page + 2) * size                   # a whole next page, not just its first results
            if len(session["results"]) < full and session["next"] is not None:
                run_task(win, "Loading more results", lambda: search_more(session, full), color=fg)
            if len(session["results"]) >= need: page += 1; selected = 0; first = 0
            elif session.get("error"): notice = (f"Could not load more results from {session['engine']}: {session['error']}"[:200], 6)
            else: notice = ("No more results", 5)
        elif key in (10, 13, curses.KEY_ENTER): find_browser(win, current["url"])
        elif key == ord("o"): notice = find_open_external(win, current["url"])
        elif key in (ord("s"), ord("/")):
            text = prompt(win, "New search: ", query).strip()
            if text and not PROMPT_CANCELLED: return ("search", text)
        elif key == ord("g"):
            text = prompt(win, "Address (URL): ").strip()
            if text and not PROMPT_CANCELLED:
                url = find_url_from_input(text) or text
                find_browser(win, url)


def find_search(win, query):
    while True:
        size = max(1, int(SETTINGS.get("find_results", 10)))
        status, value = run_task(win, f"Searching: {query}"[:70], lambda q=query, n=size: search_first(q, n), color=find_pairs()[0])
        if status == "cancel": return
        if status == "error":
            message_screen(win, ["Search failed", str(value)[:200], "Check your internet connection (Network app)."], 6, "vt> Find"); return
        action = find_results_view(win, value)
        if action and action[0] == "search": query = action[1]; continue
        return


def find_submit(win, text):
    try:
        url = find_url_from_input(text)
        if url: find_browser(win, url)
        else: find_search(win, text)
    except ValueError as error:
        message_screen(win, [str(error)], 6, "vt> Find")


FIND_START_ACTIONS = ("Bookmarks", "History", "Clear cookies")


def find_start_action(win, index):
    # The row under the color row of the start screen.
    if index == 2:
        if prompt(win, "Delete all cookies? You will be logged out of every site. y/N: ").strip().lower() == "y":
            find_cookies_clear(); message_screen(win, ["Cookies deleted"], 4, "vt> Find")
        return
    url = find_bookmarks_view(win) if index == 0 else find_history_view(win)
    if url: find_submit(win, url)


def find_app(win):
    try: win.keypad(True)
    except Exception: pass
    names = list(FIND_COLORS)
    swatch = {"theme": None, "cyan": 3, "green": 4, "amber": 5, "red": 6, "magenta": 7, "blue": 8, "white": 1}
    logo = find_logo_rows(); letter_pairs = find_letter_pairs()
    logo_w = sum(len(t) for t, _ in logo[0]) - 2
    text = ""; pos = 0; focus = 0; act = 0     # focus 0 = search / URL field, 1 = color row, 2 = bookmarks / history / cookies row

    def change_color(step):
        current = SETTINGS.get("find_color", "theme")
        SETTINGS["find_color"] = names[(names.index(current) + step) % len(names)] if current in names else "theme"
        try: save_settings()
        except Exception: pass

    try:
        while True:
            fg, hl = find_pairs()
            win.erase(); h, w = win.getmaxyx()
            safe_add(win, 0, 2, " vt> Find ", fg)
            top = max(2, h // 2 - 9)
            if w >= logo_w + 2:
                for i, row in enumerate(logo):
                    x = (w - logo_w) // 2
                    for piece, key in row:
                        safe_add(win, top + i, x, piece, fg if key == "main" else letter_pairs[key]); x += len(piece)
            else: center(win, top + 2, "vt> Find", fg)
            center(win, top + 6, "search the web or open a site from the terminal", 1)
            bw = max(20, min(w - 8, 66)); bx = max(0, (w - bw) // 2); by = top + 8
            border = fg if focus == 0 else 1
            safe_add(win, by, bx, "┌" + "─" * (bw - 2) + "┐", border)
            safe_add(win, by + 1, bx, "│", border); safe_add(win, by + 1, bx + bw - 1, "│", border)
            safe_add(win, by + 2, bx, "└" + "─" * (bw - 2) + "┘", border)
            inner = max(1, bw - 6); start = 0 if pos < inner else pos - inner + 1
            safe_add(win, by + 1, bx + 2, ">", fg)
            if text: safe_add(win, by + 1, bx + 4, text[start:start + inner], 1)
            else: safe_add(win, by + 1, bx + 4, "Search or type a URL, then press Enter"[:inner], fg)
            # Color row: ● swatches, the chosen one is in brackets.
            current = SETTINGS.get("find_color", "theme"); row_y = by + 5
            row_w = 7 + len(names) * 3
            rx = max(0, (w - row_w - 12) // 2)
            safe_add(win, row_y, rx, "Color", hl if focus == 1 else 1)
            for i, name in enumerate(names):
                pair = swatch[name] if swatch[name] is not None else accent()
                x = rx + 8 + i * 3
                if name == current:
                    safe_add(win, row_y, x - 1, "[", 1); safe_add(win, row_y, x, "●", pair); safe_add(win, row_y, x + 1, "]", 1)
                else: safe_add(win, row_y, x, "●", pair)
            safe_add(win, row_y, rx + 8 + len(names) * 3 + 1, current, fg)
            labels = [f" {name} " for name in FIND_START_ACTIONS]; total_w = sum(len(l) for l in labels) + 3 * (len(labels) - 1)
            ax = max(0, (w - total_w) // 2)
            for i, label in enumerate(labels):
                safe_add(win, row_y + 2, ax, label, hl if focus == 2 and i == act else fg); ax += len(label) + 3
            hint_center(win, row_y + 4, "ENTER search / open │ ↓ color and bookmarks, ←→ change │ TAB color │ ^U clear │ ESC exit", 5)
            if focus == 0:
                try: curses.curs_set(1)
                except curses.error: pass
                try: win.move(by + 1, bx + 4 + min(pos - start, inner))
                except curses.error: pass
            else:
                try: curses.curs_set(0)
                except curses.error: pass
            win.refresh()
            win.timeout(-1)
            try: ch = win.get_wch()
            except curses.error: continue
            if ch == "\x1b":                 # Esc leaves the app (Ctrl+U clears the field); arrows that arrive as ESC [ ... are turned into keys first
                ch = normalize_key(win, 27)
                if ch == 27: return
                if ch == -1: continue
            elif ch in ("\n", "\r") or ch == curses.KEY_ENTER:
                if focus == 0 and text.strip():
                    try: curses.curs_set(0)
                    except curses.error: pass
                    find_submit(win, text.strip())
                elif focus == 2: find_start_action(win, act)
                else: focus = 0
            elif ch == "\t": change_color(1)
            elif ch == curses.KEY_BTAB: change_color(-1)
            elif ch == curses.KEY_DOWN: focus = min(2, focus + 1)
            elif ch == curses.KEY_UP: focus = max(0, focus - 1)
            elif ch == curses.KEY_LEFT:
                if focus == 1: change_color(-1)
                elif focus == 2: act = (act - 1) % len(FIND_START_ACTIONS)
                else: pos = max(0, pos - 1)
            elif ch == curses.KEY_RIGHT:
                if focus == 1: change_color(1)
                elif focus == 2: act = (act + 1) % len(FIND_START_ACTIONS)
                else: pos = min(len(text), pos + 1)
            elif ch == curses.KEY_HOME: pos = 0
            elif ch == curses.KEY_END: pos = len(text)
            elif ch == curses.KEY_DC: text = text[:pos] + text[pos + 1:]
            elif ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE:
                if pos > 0: text = text[:pos - 1] + text[pos:]; pos -= 1
            elif ch == "\x15": text = ""; pos = 0
            elif isinstance(ch, str) and ch.isprintable() and len(text) < 500:
                focus = 0; text = text[:pos] + ch + text[pos:]; pos += 1
    finally:
        try: curses.curs_set(0)
        except curses.error: pass


# ─────────────────────────────────────────────
# Text editor (2.2): any path, several formats / encodings / line endings
# ─────────────────────────────────────────────

EDITOR_FORMATS = ["txt", "md", "json", "csv", "html", "xml", "yaml", "ini", "conf", "log", "py", "sh"]
EDITOR_ENCODINGS = [("utf-8", "UTF-8"), ("utf-8-sig", "UTF-8 + BOM"), ("utf-16", "UTF-16 LE"), ("utf-16be", "UTF-16 BE"), ("cp1251", "Windows-1251"), ("latin-1", "Latin-1")]
EDITOR_EOLS = [("\n", "LF"), ("\r\n", "CRLF"), ("\r", "CR")]
EDITOR_MAX_BYTES = 5_000_000


def editor_decode(data):
    # Returns (text, encoding name). Understands BOMs, UTF-8, falls back to Windows-1251 / Latin-1.
    if data.startswith(b"\xef\xbb\xbf"): return data[3:].decode("utf-8", "surrogateescape"), "utf-8-sig"      # bad bytes are kept as they are, not replaced by "�"
    if data.startswith(b"\xff\xfe"):
        try: return data[2:].decode("utf-16-le"), "utf-16"
        except UnicodeDecodeError: pass
    if data.startswith(b"\xfe\xff"):
        try: return data[2:].decode("utf-16-be"), "utf-16be"                # big-endian stays big-endian when saved
        except UnicodeDecodeError: pass
    try: return data.decode("utf-8"), "utf-8"
    except UnicodeDecodeError: pass
    try:
        text = data.decode("cp1251")
        # Western text read as Windows-1251 shows Cyrillic letters glued to Latin ones ("cafй"); real Russian text has whole Cyrillic words.
        words = len(re.findall("[\u0400-\u04ff]{2,}", text)); glued = len(re.findall("[A-Za-z][\u0400-\u04ff]|[\u0400-\u04ff][A-Za-z]", text))
        if re.search("[\u0400-\u04ff]", text) and glued <= words: return text, "cp1251"
    except UnicodeDecodeError: pass
    return data.decode("latin-1"), "latin-1"


def editor_eol_counts(text):
    crlf = text.count("\r\n")
    return {"\n": text.count("\n") - crlf, "\r\n": crlf, "\r": text.count("\r") - crlf}


def editor_mixed_note(text):
    # "" for a file with one kind of line ending, otherwise a warning: the file is saved with the most common one.
    counts = editor_eol_counts(text); used = [(e, n) for e, n in counts.items() if n]
    if len(used) < 2: return ""
    names = dict(EDITOR_EOLS); best = max(used, key=lambda item: item[1])[0]
    return "Mixed line endings (" + ", ".join(f"{n} {names[e]}" for e, n in used) + f"): saving makes all of them {names[best]}"


def editor_split(text):
    # Returns (lines, line ending, ends with a newline). The line ending is the most common one in the file (LF, CRLF or old Mac CR).
    counts = editor_eol_counts(text)
    eol = max(("\n", "\r\n", "\r"), key=lambda e: counts[e])                 # a tie: LF, then CRLF
    normal = re.sub(r"\r\n|\r|\n", "\n", text)
    final = normal.endswith("\n")
    lines = normal.split("\n")
    if final: lines.pop()
    return (lines or [""]), eol, final


def editor_join(lines, eol, final, blank=False):
    # blank=True: the file that was opened was a single line break (not an empty file), so it is saved as it was.
    if lines == [""]: return eol if blank else ""
    return eol.join(lines) + (eol if final else "")


def editor_fmt_of(path):
    return path.suffix[1:].lower() if path.suffix else "txt"


def editor_write(path, text, encoding):
    if encoding == "utf-16": data = b"\xff\xfe" + text.encode("utf-16-le")           # the byte order is written explicitly (not the computer's own)
    elif encoding == "utf-16be": data = b"\xfe\xff" + text.encode("utf-16-be")
    else: data = text.encode(encoding, "surrogateescape")         # may raise UnicodeEncodeError: nothing is written then (bad bytes that were kept at opening are written back as they were)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink() or path.is_file() and not os.access(path.parent, os.W_OK):
        path.write_bytes(data); return
    temp = path.with_name("." + path.name + "." + secrets.token_hex(4) + ".vtos-tmp")      # unpredictable name
    try:
        descriptor = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o666)          # exclusive: never follows a planted link (umask applies)
        with os.fdopen(descriptor, "wb") as handle: handle.write(data)
        try: shutil.copymode(path, temp)
        except OSError: pass
        os.replace(temp, path)
    finally:
        try: temp.unlink()
        except OSError: pass


def editor_export_text(kind, lines, title):
    if kind == "html":
        paragraphs = []; current = []
        for line in lines + [""]:
            if line.strip(): current.append(html_module.escape(line))
            elif current: paragraphs.append("<p>" + "<br>\n".join(current) + "</p>"); current = []
        body = "\n".join(paragraphs)
        return ("<!DOCTYPE html>\n<html>\n<head>\n<meta charset=\"utf-8\">\n<title>" + html_module.escape(title) + "</title>\n</head>\n<body>\n" + body + "\n</body>\n</html>\n")
    if kind == "json": return json.dumps(lines, ensure_ascii=False, indent=2) + "\n"
    buffer = io.StringIO(); writer = csv.writer(buffer, lineterminator="\n")
    for line in lines: writer.writerow([line])
    return buffer.getvalue()


def editor_resolve_path(raw, fmt):
    path = Path(raw).expanduser()
    if not path.is_absolute(): path = Path.cwd() / path
    if not path.suffix: path = path.with_name(path.name + "." + fmt)
    return path


def editor_menu(win, st):
    # Esc menu. Returns an action name, or None to go back to editing.
    items = ["Save", "Save as…", "Set file path…", "Export as HTML", "Export as JSON (list of lines)", "Export as CSV (one line per row)",
             "Format", "Encoding", "Line endings", "Go to line…", "Close editor", "Back to editing"]
    selected = 0
    while True:
        win.erase(); h, w = win.getmaxyx(); safe_add(win, 0, 2, " TEXT EDITOR — menu ", accent())
        safe_add(win, 1, 2, str(st["path"]) if st["path"] else "(no file path yet — use Save as or Set file path)", 5)
        enc_label = dict(EDITOR_ENCODINGS).get(st["enc"], st["enc"]); eol_label = dict(EDITOR_EOLS)[st["eol"]]
        for i, name in enumerate(items):
            text = name
            if name == "Format": text = f"Format        : {st['fmt']}   (extension used when saving)"
            elif name == "Encoding": text = f"Encoding      : {enc_label}"
            elif name == "Line endings": text = f"Line endings  : {eol_label}"
            y = 3 + i
            if y >= h - 3: break
            pointer_line(win, y, 3, text, i == selected)
        hint_add(win, h - 2, 2, "↑↓ select │ ENTER choose │ ←→ change Format / Encoding / Line endings │ ESC back", 5)
        win.refresh(); win.timeout(-1)
        try: key = win.getch()
        except curses.error: continue
        name = items[selected]
        if key == 27: return None
        elif key == curses.KEY_UP: selected = (selected - 1) % len(items)
        elif key == curses.KEY_DOWN: selected = (selected + 1) % len(items)
        elif key in (curses.KEY_LEFT, curses.KEY_RIGHT) or (key in (10, 13, curses.KEY_ENTER) and name in ("Format", "Encoding", "Line endings")):
            step = -1 if key == curses.KEY_LEFT else 1
            if name == "Format":
                idx = EDITOR_FORMATS.index(st["fmt"]) if st["fmt"] in EDITOR_FORMATS else -1
                st["fmt"] = EDITOR_FORMATS[(idx + step) % len(EDITOR_FORMATS)]
                if st["path"] is not None:
                    st["path"] = st["path"].with_suffix("." + st["fmt"]); st["dirty"] = True
                    st["msg"] = (f"It will be saved as {st['path'].name} (the original file stays as it is)", 5)
            elif name == "Encoding":
                codes = [c for c, _ in EDITOR_ENCODINGS]; idx = codes.index(st["enc"]) if st["enc"] in codes else 0
                st["enc"] = codes[(idx + step) % len(codes)]; st["dirty"] = True
            elif name == "Line endings":
                codes = [e for e, _ in EDITOR_EOLS]; st["eol"] = codes[(codes.index(st["eol"]) + step) % len(codes)]; st["dirty"] = True
        elif key in (10, 13, curses.KEY_ENTER):
            return {"Save": "save", "Save as…": "saveas", "Set file path…": "setpath", "Export as HTML": "export-html",
                    "Export as JSON (list of lines)": "export-json", "Export as CSV (one line per row)": "export-csv",
                    "Go to line…": "goto", "Close editor": "close", "Back to editing": None}[name]


def editor_save(win, st, ask_path=False):
    # Returns True if the file was written. Shows the result in st["msg"].
    path = st["path"]
    if ask_path or path is None:
        initial = str(path) if path else str(Path.cwd() / ("untitled." + st["fmt"]))
        raw = prompt(win, "Save as (path; extension is added from Format if missing): ", initial).strip()
        if PROMPT_CANCELLED or not raw: st["msg"] = ("Save cancelled", 5); return False
        path = editor_resolve_path(raw, st["fmt"])
        if path.suffix[1:].lower() in EDITOR_FORMATS: st["fmt"] = path.suffix[1:].lower()
    if path.is_dir():
        st["msg"] = ("That path is a folder", 6); return False
    if path.exists() and path != st["origin"]:
        if prompt(win, f"{path.name} exists. Overwrite? y/N: ").strip().lower() != "y": st["msg"] = ("Save cancelled", 5); return False
    try:
        editor_write(path, editor_join(st["lines"], st["eol"], st["final"], st.get("blank", False)), st["enc"])
    except UnicodeEncodeError:
        st["msg"] = (f"Some characters cannot be stored in {st['enc']}: choose UTF-8 in the menu", 6); return False
    except Exception as error:
        st["msg"] = (f"Save error: {error}", 6); return False
    st["path"] = st["origin"] = path; st["dirty"] = False
    st["msg"] = (f"Saved: {path}", 4); return True


def editor_export(win, st, kind):
    base = st["path"].with_suffix("." + kind) if st["path"] else Path.cwd() / ("untitled." + kind)
    raw = prompt(win, f"Export {kind.upper()} to: ", str(base)).strip()
    if PROMPT_CANCELLED or not raw: st["msg"] = ("Export cancelled", 5); return
    path = editor_resolve_path(raw, kind)
    if path.is_dir(): st["msg"] = ("That path is a folder", 6); return
    if path.exists() and prompt(win, f"{path.name} exists. Overwrite? y/N: ").strip().lower() != "y": st["msg"] = ("Export cancelled", 5); return
    try:
        editor_write(path, editor_export_text(kind, st["lines"], path.stem), "utf-8")
        st["msg"] = (f"Exported: {path}", 4)
    except Exception as error:
        st["msg"] = (f"Export error: {error}", 6)


def editor_confirm_close(win, st):
    if not st["dirty"]: return True
    answer = prompt(win, "Unsaved changes. y = save, n = discard (Esc = keep editing): ").strip().lower()
    if PROMPT_CANCELLED: return False
    if answer == "y": return editor_save(win, st)
    return answer == "n"


def text_editor_app(win, preset=None):
    # preset: a path given by the file manager (no question is asked); None = ask for the path.
    try: win.keypad(True)
    except Exception: pass
    if preset is not None: raw = str(preset)
    else:
        raw = prompt(win, "File path (blank = new file): ").strip()
        if PROMPT_CANCELLED: return
    st = {"path": None, "origin": None, "lines": [""], "eol": "\n", "final": True, "enc": "utf-8", "fmt": "txt", "dirty": False,
          "cy": 0, "cx": 0, "top": 0, "left": 0, "msg": ("", 1)}
    if raw:
        path = Path(raw).expanduser()
        if not path.is_absolute(): path = Path.cwd() / path
        if path.is_dir():
            message_screen(win, ["That path is a folder"], 6, "TEXT EDITOR"); return
        st["path"] = st["origin"] = path; st["fmt"] = editor_fmt_of(path)
        if path.exists():
            try:
                if path.stat().st_size > EDITOR_MAX_BYTES: raise ValueError(f"File is larger than {EDITOR_MAX_BYTES // 1_000_000} MB")
                data = path.read_bytes()
                if b"\x00" in data and not data.startswith((b"\xff\xfe", b"\xfe\xff")): raise ValueError("Binary file: use Hex Viewer")      # the whole file is checked: saving a binary file as text would change it
                text, st["enc"] = editor_decode(data)
                st["lines"], st["eol"], st["final"] = editor_split(text)
                st["blank"] = text in ("\n", "\r\n", "\r")
                note = editor_mixed_note(text)
                if note: st["msg"] = (note, 6)
            except Exception as error:
                message_screen(win, [f"Cannot open: {error}"], 6, "TEXT EDITOR"); return
        else: st["msg"] = ("New file — it will be created when you save", 5)
    try:
        while True:
            win.erase(); h, w = win.getmaxyx(); lines = st["lines"]
            cy = st["cy"] = max(0, min(st["cy"], len(lines) - 1)); cx = st["cx"] = max(0, min(st["cx"], len(lines[cy])))
            name = st["path"].name if st["path"] else "untitled"
            safe_add(win, 0, 2, f" TEXT EDITOR — {name}{'*' if st['dirty'] else ''} ", accent())
            safe_add(win, 1, 2, str(st["path"]) if st["path"] else "(no file path yet — Esc menu → Save as)", 5)
            gutter = len(str(len(lines))) + 2; visible = max(1, h - 6 + hg(1)); text_w = max(1, w - gutter - 3)
            cx_disp = len(lines[cy][:cx].expandtabs(4))
            if cy < st["top"]: st["top"] = cy
            if cy >= st["top"] + visible: st["top"] = cy - visible + 1
            if cx_disp < st["left"]: st["left"] = cx_disp
            if cx_disp >= st["left"] + text_w: st["left"] = cx_disp - text_w + 1
            for i in range(visible):
                row = st["top"] + i
                if row >= len(lines): break
                shown = "".join(c if c.isprintable() else "·" for c in lines[row].expandtabs(4))[st["left"]:st["left"] + text_w]
                safe_add(win, 2 + i, 1, f"{row + 1:>{gutter - 1}} ", 4 if row == cy else 5)
                safe_add(win, 2 + i, gutter + 1, shown, 1)
            enc_label = dict(EDITOR_ENCODINGS).get(st["enc"], st["enc"]); eol_label = dict(EDITOR_EOLS)[st["eol"]]
            info = f"{st['fmt'].upper()} │ {enc_label} │ {eol_label} │ Ln {cy + 1}/{len(lines)}  Col {cx_disp + 1}"
            safe_add(win, h - 4 + hg(1), 2, info[:max(10, w - 4)], 3)
            if st["msg"][0]: safe_add(win, h - 3 + hg(1), 2, st["msg"][0][:max(10, w - 4)], st["msg"][1])
            hint_add(win, h - 2, 2, "ESC menu │ F2 / ^S save │ F3 save as │ ^Q close │ arrows, Home, End, PgUp, PgDn move"[:max(10, w - 4)], 5)
            try: curses.curs_set(1)
            except curses.error: pass
            try: win.move(2 + cy - st["top"], gutter + 1 + cx_disp - st["left"])
            except curses.error: pass
            win.refresh(); win.timeout(-1)
            try: ch = win.get_wch()
            except curses.error: continue
            st["msg"] = ("", 1); line = lines[cy]
            if isinstance(ch, str):
                if ch == "\x1b":
                    action = editor_menu(win, st)
                    if action == "save": editor_save(win, st)
                    elif action == "saveas": editor_save(win, st, True)
                    elif action == "setpath":
                        raw = prompt(win, "File path: ", str(st["path"]) if st["path"] else str(Path.cwd() / ("untitled." + st["fmt"]))).strip()
                        if raw and not PROMPT_CANCELLED:
                            st["path"] = editor_resolve_path(raw, st["fmt"]); st["dirty"] = True
                            if st["path"].suffix[1:].lower() in EDITOR_FORMATS: st["fmt"] = st["path"].suffix[1:].lower()
                            st["msg"] = ("Path set. Press F2 to save there", 4)
                    elif action in ("export-html", "export-json", "export-csv"): editor_export(win, st, action.split("-")[1])
                    elif action == "goto":
                        text = prompt(win, f"Go to line (1-{len(lines)}): ").strip()
                        if text.isdigit(): st["cy"] = max(0, min(len(lines) - 1, int(text) - 1)); st["cx"] = 0
                    elif action == "close" and editor_confirm_close(win, st): return
                elif ch in ("\n", "\r"):
                    lines[cy:cy + 1] = [line[:cx], line[cx:]]; st["cy"] += 1; st["cx"] = 0; st["dirty"] = True
                elif ch in ("\x7f", "\b"):
                    if cx > 0: lines[cy] = line[:cx - 1] + line[cx:]; st["cx"] -= 1; st["dirty"] = True
                    elif cy > 0: st["cx"] = len(lines[cy - 1]); lines[cy - 1] += line; del lines[cy]; st["cy"] -= 1; st["dirty"] = True
                elif ch == "\t": lines[cy] = line[:cx] + "    " + line[cx:]; st["cx"] += 4; st["dirty"] = True
                elif ch == "\x13": editor_save(win, st)
                elif ch == "\x11":
                    if editor_confirm_close(win, st): return
                elif ch.isprintable(): lines[cy] = line[:cx] + ch + line[cx:]; st["cx"] += 1; st["dirty"] = True
            else:
                if ch == curses.KEY_UP: st["cy"] -= 1
                elif ch == curses.KEY_DOWN: st["cy"] += 1
                elif ch == curses.KEY_LEFT:
                    if cx > 0: st["cx"] -= 1
                    elif cy > 0: st["cy"] -= 1; st["cx"] = len(lines[cy - 1])
                elif ch == curses.KEY_RIGHT:
                    if cx < len(line): st["cx"] += 1
                    elif cy + 1 < len(lines): st["cy"] += 1; st["cx"] = 0
                elif ch == curses.KEY_HOME: st["cx"] = 0
                elif ch == curses.KEY_END: st["cx"] = len(line)
                elif ch == curses.KEY_PPAGE: st["cy"] -= visible
                elif ch == curses.KEY_NPAGE: st["cy"] += visible
                elif ch == curses.KEY_BACKSPACE:
                    if cx > 0: lines[cy] = line[:cx - 1] + line[cx:]; st["cx"] -= 1; st["dirty"] = True
                    elif cy > 0: st["cx"] = len(lines[cy - 1]); lines[cy - 1] += line; del lines[cy]; st["cy"] -= 1; st["dirty"] = True
                elif ch == curses.KEY_DC:
                    if cx < len(line): lines[cy] = line[:cx] + line[cx + 1:]; st["dirty"] = True
                    elif cy + 1 < len(lines): lines[cy] += lines[cy + 1]; del lines[cy + 1]; st["dirty"] = True
                elif ch == curses.KEY_F2: editor_save(win, st)
                elif ch == curses.KEY_F3: editor_save(win, st, True)
    finally:
        try: curses.curs_set(0)
        except curses.error: pass


# ─────────────────────────────────────────────
# Main menu
# ─────────────────────────────────────────────

MENU_CATEGORIES = [
    ("SYSTEM", [
        ("⌂", "Desktop", dashboard),
        ("⏻", "Power", power_app),
        ("⚙", "Settings", settings_app),
    ]),
    ("SYSTEM TOOLS", [
        ("◉", "System Center", monitor_hub),
        ("◎", "Network", network_app),
        ("◈", "Security", security_app),
        ("⊕", "vt> Find", find_app),
        ("⌘", "Shell", shell_app),
        ("❯", "Terminal", terminal_app),
        ("▶", "Applications", apps_app),
    ]),
    ("FILES", [
        ("▤", "File Manager", file_manager),
        ("▥", "Hex Viewer", hex_viewer_app),
    ]),
    ("PRODUCTIVITY", [
        ("✎", "Notes", notes_app),
        ("☑", "To-Do", todo_app),
        ("▦", "Calendar", calendar_app),
        ("∑", "Calculator", calculator),
        ("⇄", "Unit Converter", converter_app),
    ]),
    ("TIME", [
        ("◷", "Stopwatch", stopwatch_app),
        ("⏲", "Timer", timer_app),
        ("◴", "World Clock", world_clock_app),
    ]),
    ("EXTRAS", [
        ("🎮", "Games", games_app),
        ("♪", "Player", player_app),
        ("◐", "Bad Apple", badapple_app),
        ("⚿", "Password Gen", password_app),
    ]),
]

# Flat list (selection works on this) + display rows (category headers and items).
MENU = [entry for _, entries in MENU_CATEGORIES for entry in entries]
MENU_ROWS = []
for _category, _entries in MENU_CATEGORIES:
    if MENU_ROWS:
        MENU_ROWS.append(("blank", None))   # gap between the previous app and the next category
    MENU_ROWS.append(("header", _category))
    for _ in _entries:
        MENU_ROWS.append(("item", sum(1 for kind, _v in MENU_ROWS if kind == "item")))


# ─────────────────────────────────────────────
# Screen wrapper (2.2): minimum terminal size everywhere, automatic sleep and lock after inactivity
# ─────────────────────────────────────────────

MIN_SCREEN_W, MIN_SCREEN_H = 70, 28
IDLE = {"last": time.monotonic(), "armed": False, "busy": 0}      # armed = after the boot screen and the first unlock


def idle_touch():
    IDLE["last"] = time.monotonic()


# After an external program (nano, ssh...) the terminal is given back to VTOS: that counts as activity.
_curses_reset_prog_mode = curses.reset_prog_mode
def _reset_prog_mode_touch():
    idle_touch()
    return _curses_reset_prog_mode()
curses.reset_prog_mode = _reset_prog_mode_touch


def sleep_screen(win, lock_in, getter=None):
    # The screen is "off": blank until a key is pressed. `win` is the real curses window.
    # The system locks while it sleeps: when the lock time arrives the screen simply stays off (nothing is drawn).
    # Returns ("key", key, locked) when a key woke it up, or ("alert", -1, locked) when an urgent note did. `locked` tells whether the lock time has passed: then the
    # lock screen is shown and the key is thrown away; otherwise the key is handed on to the app, so the first key
    # press after sleep is not lost. lock_in = seconds until the lock time (<= 0: already locked), None = never.
    getter = getter or win.getch
    started = time.monotonic()
    locked = lock_in is not None and lock_in <= 0
    NOTIFY["urgent"] = False
    try: curses.curs_set(0)
    except curses.error: pass
    while True:
        win.erase(); win.refresh()
        notifications_poll()
        if NOTIFY["urgent"]: NOTIFY["urgent"] = False; return ("alert", -1, locked)      # a timer ended / the battery is critical
        if not locked and lock_in is not None:
            remaining = lock_in - (time.monotonic() - started)
            if remaining <= 0: locked = True
        if locked or lock_in is None: win.timeout(1000)
        else: win.timeout(max(50, min(1000, int(remaining * 1000) + 20)))
        try: key = getter()
        except curses.error: key = -1
        finally: win.timeout(-1)
        if key not in (-1, curses.KEY_RESIZE): return ("key", key, locked)


def _no_key_wch():
    raise curses.error("no input")


class IdleBusy:
    # While active, automatic sleep / lock is paused (a long operation is running). Ending it restarts the idle clock.
    def __init__(self): self.on = False
    def begin(self):
        if not self.on: IDLE["busy"] += 1; self.on = True
    def end(self):
        if self.on: IDLE["busy"] = max(0, IDLE["busy"] - 1); self.on = False; idle_touch()


class VtosScreen:
    # Wraps the main curses window and gives every app the same rules:
    #  * the terminal may not be smaller than 70x28 (a message is shown instead of the app until it is big enough);
    #  * any key counts as activity; after the sleep time the screen goes blank, after the lock time the lock screen appears.
    # The boot screen is drawn on the plain window, so these rules do not apply to it.
    def __init__(self, real):
        self.real = real; self.tmo = -1; self.guard = 0

    def __getattr__(self, name):
        return getattr(self.real, name)

    def timeout(self, ms):
        self.tmo = ms; self.real.timeout(ms)

    def too_small(self):
        h, w = self.real.getmaxyx()
        return h < MIN_SCREEN_H or w < MIN_SCREEN_W

    def draw_small(self):
        real = self.real; real.erase(); h, w = real.getmaxyx()
        center(real, max(0, h // 2 - 1), f"VTOS needs at least {MIN_SCREEN_W}x{MIN_SCREEN_H} terminal size"[:max(1, w - 1)], 6)
        center(real, h // 2 + 1, f"Now {w}x{h}: resize your terminal"[:max(1, w - 1)], 5)
        real.refresh()

    def refresh(self):
        if self.too_small(): self.draw_small()
        else:
            self.real.refresh()
            if not NOTIFY["skip_overlay"]: overlay_notification(self.real)

    def idle_wait_ms(self):
        # Milliseconds until the next sleep / lock moment; None if both are Never or the check is suspended.
        # While a long operation (task, command, running timer) is in progress the screen does not go blank, but the
        # lock still engages after the lock time if a password is set (otherwise a command left running would keep
        # VTOS unlocked forever).
        if not IDLE["armed"] or self.guard: return None
        busy = IDLE["busy"] > 0
        if busy and not lock_file_present(): return None
        keys = (("lock_after", 10),) if busy else (("sleep_after", 5), ("lock_after", 10))
        limits = [SETTINGS.get(key, default) * 60 for key, default in keys if SETTINGS.get(key, default)]
        if not limits: return None
        return max(0, math.ceil((min(limits) - (time.monotonic() - IDLE["last"])) * 1000) + 5)    # rounded up: never wakes a hair too early

    def run_idle(self, getter):
        # Returns the key that woke VTOS up (to be handed to the app) or None.
        # Sleep comes first: the screen goes blank and, when the lock time arrives, the system locks while the screen
        # stays off. Any key wakes it; if it is locked the lock screen (with the clock, if enabled) appears then.
        # While a long operation runs the screen does not sleep, so the lock screen is shown directly.
        idle = time.monotonic() - IDLE["last"] + 0.05         # small tolerance for timer rounding
        sleep_s = SETTINGS.get("sleep_after", 5) * 60; lock_s = SETTINGS.get("lock_after", 10) * 60
        saved = self.tmo; self.guard += 1; acted = False; woke = None
        protect = _LockSignals() if lock_s and load_lock_record() is not None else None     # Ctrl+C must not skip a password
        if protect: protect.__enter__()
        try:
            go_lock = False
            if sleep_s and idle >= sleep_s and IDLE["busy"] <= 0:
                acted = True
                result = sleep_screen(self.real, (lock_s - idle) if lock_s else None, getter)
                if result[2]: go_lock = True                   # locked while asleep: the key only wakes the screen
                else: woke = result[1] if result[0] == "key" else None
            elif lock_s and idle >= lock_s:
                go_lock = True
            if go_lock:
                acted = True; woke = None; lock_screen(self)
        finally:
            if protect: protect.__exit__(None, None, None)
            self.guard -= 1; self.tmo = saved; self.real.timeout(saved)
            if acted:
                idle_touch()                                   # waking / unlocking is activity
                try: self.real.clear()                         # the app is drawn again from scratch
                except curses.error: pass
        return woke

    def _read(self, getter, no_key):
        while True:
            notifications_poll()                       # timer, battery ...
            if not NOTIFY["skip_overlay"] and not self.too_small(): overlay_sync(self.real)
            if self.too_small():
                self.draw_small(); self.real.timeout(300)
                try: getter()                       # keys are ignored while the terminal is too small
                except curses.error: pass
                finally: self.real.timeout(self.tmo)
                if self.too_small(): continue
                return no_key()                     # big enough again: the app redraws itself
            wait = self.tmo; idle = self.idle_wait_ms()
            fast = 300 if (MUSIC["player"] is not None and not MUSIC["attached"]) else 1000      # background music: the next track starts promptly
            if wait < 0: slice_ms = fast if idle is None else min(fast, idle)      # a blocking read still wakes up every second (notifications)
            else: slice_ms = wait if idle is None else min(wait, idle)
            self.real.timeout(slice_ms)
            try: key = getter(); got = True
            except curses.error: key = None; got = False
            finally: self.real.timeout(self.tmo)
            if got and key != -1:
                if key != curses.KEY_RESIZE: idle_touch()
                return key
            idle_left = self.idle_wait_ms()
            if idle_left is not None and idle_left <= 0:
                woke = self.run_idle(getter)
                return woke if woke is not None else no_key()
            if wait >= 0: return no_key()           # the caller's own timeout ran out
            # a blocking read that was cut short by the idle slice: wait again

    def getch(self):
        return self._read(self.real.getch, lambda: -1)

    def get_wch(self):
        return self._read(self.real.get_wch, _no_key_wch)


IDLE_CHOICES = (1, 2, 3, 5, 10, 15, 20, 0)      # minutes; 0 = Never


def idle_text(value):
    return "Never" if value == 0 else (f"{value:g} min")


def idle_rank(value):
    return float("inf") if value == 0 else value


def idle_cycle(name, direction):
    # Sleep time may not be longer than lock time (Never counts as the longest time), so the choices of one are limited by the other.
    other = SETTINGS.get("lock_after" if name == "sleep_after" else "sleep_after", 5)
    if name == "sleep_after": allowed = [v for v in IDLE_CHOICES if idle_rank(v) <= idle_rank(other)]
    else: allowed = [v for v in IDLE_CHOICES if idle_rank(v) >= idle_rank(other)]
    current = SETTINGS.get(name)
    index = allowed.index(current) if current in allowed else 0
    SETTINGS[name] = allowed[(index + direction) % len(allowed)]


def main(stdscr):
    curses.curs_set(0)
    curses.noecho()
    curses.cbreak()
    stdscr.keypad(True)
    stdscr.timeout(-1)

    init_colors()
    boot_sequence(stdscr)     # logo (1 s) + loading bar; also loads the settings (no size limit here)
    stdscr = VtosScreen(stdscr)   # from here on: minimum terminal size and automatic sleep / lock
    lock_screen(stdscr)       # password if one is set
    IDLE["armed"] = True; idle_touch()

    selected = 0
    menu_scroll = 0
    cpu_history=[]
    if psutil: psutil.cpu_percent(interval=None)

    while True:
        stdscr.erase()
        h, w = stdscr.getmaxyx()

        if h < MIN_SCREEN_H or w < MIN_SCREEN_W:
            center(stdscr, 2, "VTOS needs at least 70x28 terminal size", 6)
            center(stdscr, 4, "Resize your terminal and press any key", 5)
            stdscr.refresh()
            stdscr.getch()
            continue

        # Top bar appears only on the home screen (not inside launched applications).
        NOTIFY["skip_overlay"] = True                         # the home screen draws notifications itself
        notifications_poll()
        title = f" Vibecoded Terminal Operating System │ Version {VERSION} "
        speed_text = format_speed(net_speed()); link = link_text(); timer_text = " │ ".join(x for x in (music_top_text(), timer_top_text()) if x)
        note, note_count = notify_current()
        if note:                                               # the note sits in the middle; the bar keeps everything that still fits
            note_text = notification_text(note, note_count)
            title, right_text, free_a, free_b = top_bar_layout(w, [title, f" VTOS {VERSION} "], top_bar_options(speed_text, link, timer_text), len(note_text))
            safe_add(stdscr, 0, 2, title, accent())
            draw_top_right(stdscr, w, right_text, speed_text)
            draw_notification(stdscr, free_a, free_b)
        else:
            if speed_text.strip() not in top_bar_text(w, len(title) + 3, speed_text, link, timer_text):
                title = f" VTOS {VERSION} "                   # a short title on narrow terminals, so the speed still fits
            safe_add(stdscr, 0, 2, title, accent())
            draw_top_datetime(stdscr, w, left_end=len(title) + 3, speed_text=speed_text, wifi=link, extra=timer_text)

        draw_hline(stdscr, 1, 1, w - 2)

        # Left menu
        menu_width = 29

        safe_add(stdscr, 2, 3, "APPLICATIONS", accent())

        visible_rows = max(3, h - 6)
        sel_row = next(r for r, (kind, val) in enumerate(MENU_ROWS) if kind == "item" and val == selected)
        top_row = sel_row - 1 if MENU_ROWS[sel_row - 1][0] == "header" else sel_row
        if top_row < menu_scroll: menu_scroll = top_row
        if sel_row >= menu_scroll + visible_rows: menu_scroll = sel_row - visible_rows + 1
        menu_scroll = max(0, min(menu_scroll, max(0, len(MENU_ROWS) - visible_rows)))

        for r in range(menu_scroll, min(len(MENU_ROWS), menu_scroll + visible_rows)):
            y = 4 + r - menu_scroll
            kind, val = MENU_ROWS[r]

            if kind == "blank":
                continue

            if kind == "header":
                safe_add(stdscr, y, 3, f"─ {val}", accent())
                continue

            icon, name, _ = MENU[val]
            text = f" {icon}  {name}"

            if val == selected:
                safe_add(stdscr, y, 2, "▶", accent())
                safe_add(stdscr, y, 4, text, 2)
            else:
                safe_add(stdscr, y, 4, text, 1)

        draw_scrollbar(stdscr, 4, visible_rows, menu_scroll, visible_rows, len(MENU_ROWS), x=menu_width - 2)      # 2.3: the scroll block, as in the other apps

        draw_vline(stdscr, 2, menu_width, h - 4)

        # Right information panel
        panel_x = menu_width + 3
        reduced = h < 32                 # reduced terminal: every title sits right on its own information; the parts are separated by one blank line
        VALUE = 10                       # the information of Quick Status starts in the same column as in System Overview

        safe_add(stdscr, 2, panel_x, "SYSTEM OVERVIEW", accent())

        overview = [f"USER      {os.getenv('USER', 'user')}",
                    f"HOST      {platform.node()}",
                    f"OS        {platform.system()}",
                    f"RELEASE   {platform.release()}",
                    f"PYTHON    {platform.python_version()}"]
        oy = 3 if reduced else 4
        for i, line in enumerate(overview):
            safe_add(stdscr, oy + i, panel_x, line, 1)

        # Big clock under the date/time (right side); hidden if it would overlap the overview text.
        clock_x = w - CLOCK_WIDTH - 2
        if clock_x >= panel_x + max(len(line) for line in overview) + 2:
            draw_big_clock(stdscr, 2, clock_x)

        # Quick Status: CPU, RAM, BAT and DISK are separated by a blank line when the terminal is tall enough;
        # UPTIME, PROCESSES and THEME follow each other without blank lines.
        step = 1 if reduced else 2
        qt = oy + len(overview) + 1
        safe_add(stdscr, qt, panel_x, "QUICK STATUS", accent())
        qy = qt + (1 if reduced else 2)

        if psutil:
            cpu_now = psutil.cpu_percent(interval=None)
            cpu_history.append(cpu_now); cpu_history=cpu_history[-5:]
            cpu = sum(cpu_history)/len(cpu_history)
            mem = psutil.virtual_memory().percent

            safe_add(stdscr, qy, panel_x, f"{'CPU':<{VALUE}}{bar(cpu, 100, 16)} {cpu:5.1f}%", 4)
            qy += step
            safe_add(stdscr, qy, panel_x, f"{'RAM':<{VALUE}}{bar(mem, 100, 16)} {mem:5.1f}%", 3)
            qy += step

        state = battery_state()
        if state:
            batt_pct, plugged, _, batt_color = state          # charging: BAT, bar and "NN% AC" are all blue
            bar_text = bar(batt_pct, 100, 16)
            safe_add(stdscr, qy, panel_x, f"{'BAT':<{VALUE}}", batt_color)
            safe_add(stdscr, qy, panel_x + VALUE, bar_text, batt_color)
            safe_add(stdscr, qy, panel_x + VALUE + len(bar_text), f" {batt_pct:4.0f}%{' AC' if plugged else ''}", batt_color)
        else:
            safe_add(stdscr, qy, panel_x, f"{'BAT':<{VALUE}}", 6)         # no battery / no statistics: BAT in red
            safe_add(stdscr, qy, panel_x + VALUE, "NO DATA", 6)
        qy += step

        if psutil:
            try:
                disk=shutil.disk_usage('/')
                used_pct=disk.used/disk.total*100 if disk.total else 0
                safe_add(stdscr, qy, panel_x, f"{'DISK':<{VALUE}}{bar(used_pct,100,16)} {used_pct:4.0f}%", 5)
                qy += step
            except Exception:
                pass

            try:
                uptime_s=max(0,int(time.time()-psutil.boot_time()))
                up_d, rem=divmod(uptime_s,86400)
                up_h, up_m=divmod(rem//60,60)
                uptime_text=(f"{up_d}d {up_h}h {up_m}m" if up_d else f"{up_h}h {up_m}m")
                safe_add(stdscr, qy, panel_x, f"{'UPTIME':<{VALUE}}{uptime_text}", 1)
                qy += 1
                safe_add(stdscr, qy, panel_x, f"{'PROCESSES':<{VALUE}}{len(psutil.pids())}", 1)
                qy += 1
            except Exception:
                pass

        # Last line of Quick Status: selected theme, shown in its own color.
        safe_add(stdscr, qy, panel_x, f"{'THEME':<{VALUE}}", 1)
        safe_add(stdscr, qy, panel_x + VALUE, theme_name, accent())
        qy += 1

        # SHORTCUTS: one blank line from Quick Status; its own list sits right under the title on a reduced terminal.
        sy = qy + 1
        safe_add(stdscr, sy, panel_x, "SHORTCUTS", accent())
        ly = sy + (1 if reduced else 2)
        safe_add(stdscr, ly, panel_x, "↑ ↓ / J K   Navigate", 1)
        safe_add(stdscr, ly + 1, panel_x, "ENTER       Launch", 1)
        safe_add(stdscr, ly + 2, panel_x, "POWER       Shutdown", 1)

        stdscr.refresh()
        key = timed_key(stdscr)

        if key == 27:
            continue
        elif key == ord("q"):
            continue

        elif key in (curses.KEY_UP, ord("k")):
            selected = (selected - 1) % len(MENU)

        elif key in (curses.KEY_DOWN, ord("j")):
            selected = (selected + 1) % len(MENU)

        elif key in (10, 13, curses.KEY_ENTER):
            app = MENU[selected][2]

            NOTIFY["skip_overlay"] = False                  # inside an app notes appear in its top right corner
            result = app(stdscr)

            if result == "exit":
                shutdown_screen(stdscr)
                return
            elif result == "exit_system":
                return
            elif result == "lock":
                NOTIFY["skip_overlay"] = False
                lock_screen(stdscr)
            elif result == "reboot_vtos":
                shutdown_screen(stdscr)      # the same logo as when VTOS is shut down
                reboot_vtos(stdscr)



# ─────────────────────────────────────────────
# Entry point
# ─────────────────────────────────────────────

if __name__ == "__main__":
    try:
        main_screen = curses.wrapper(main)
    except KeyboardInterrupt:
        pass
    except Exception as error:
        print(f"\nVTOS error: {error}")
        print("Check terminal compatibility and Python installation.")
