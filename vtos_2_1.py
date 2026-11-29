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
import re
import csv
import io
import struct
import base64
import textwrap
import threading
import ipaddress
import html as html_module
import urllib.request
import urllib.parse
import urllib.error
from html.parser import HTMLParser
from pathlib import Path

try:
    import psutil
except ImportError:
    psutil = None

VERSION = "2.1"
HOME = Path.home()
CONFIG = HOME / ".config" / "vtos"
DATA = HOME / ".local" / "share" / "vtos"
NOTES = DATA / "notes.txt"
ORIGINAL_TZ = os.environ.get("TZ")   # TZ of the shell VTOS was started from
os.environ.setdefault("ESCDELAY", "50")   # Esc reacts quickly (default is 1 second)

CONFIG.mkdir(parents=True, exist_ok=True)
DATA.mkdir(parents=True, exist_ok=True)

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
            "find_color":"theme"}
DEFAULT_SETTINGS = dict(SETTINGS)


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


def accent():
    return 9

def refresh_theme_pairs():
    theme = THEMES.get(theme_name, THEMES["cyan"])
    try:
        curses.init_pair(2, curses.COLOR_BLACK, theme["accent"])
        curses.init_pair(9, theme["accent"], -1)
        curses.init_pair(10, theme["accent"], -1)
    except curses.error:
        pass


# ─────────────────────────────────────────────
# Helpers
# ─────────────────────────────────────────────

def safe_add(win, y, x, text, color=1):
    try:
        height, width = win.getmaxyx()
        if y < height and x < width:
            # A NUL character makes addstr raise ValueError (binary files in the viewer).
            win.addstr(y, x, str(text).replace("\x00", "·")[:max(0, width - x - 1)],
                       curses.color_pair(color))
    except (curses.error, ValueError):
        pass


def center(win, y, text, color=1):
    try:
        _, width = win.getmaxyx()
        x = max(0, (width - len(str(text))) // 2)
        safe_add(win, y, x, text, color)
    except Exception:
        pass


def box(win, title="", color=None):
    if color is None:
        color = accent()

    try:
        win.attron(curses.color_pair(color))
        win.border()
        if title:
            safe_add(win, 0, 2, f" {title} ", color)
        win.attroff(curses.color_pair(color))
    except curses.error:
        pass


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
        safe_add(win, h - 2, 2, "> ", 4)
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

        subprocess.run(command, shell=True, env=child_env())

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

NET_STATE = {"time": None, "bytes": None, "speed": 0.0}

def net_rx_bytes():
    # Total received bytes of all interfaces except loopback (Linux).
    total = 0
    try:
        for line in Path("/proc/net/dev").read_text().splitlines()[2:]:
            name, _, data = line.partition(":")
            if name.strip() == "lo" or not data.split(): continue
            total += int(data.split()[0])
    except Exception:
        return None
    return total

def net_speed():
    # Download speed in bytes/sec. It is re-measured once per refresh interval from Settings,
    # extra redraws (key presses) keep the last measured value.
    now = time.monotonic()
    interval = max(0.25, float(SETTINGS.get("refresh_rate", 1)))
    last = NET_STATE["time"]
    if last is None:
        NET_STATE.update(time=now, bytes=net_rx_bytes(), speed=0.0)
    elif now - last >= interval * 0.9:
        current = net_rx_bytes()
        if current is not None and NET_STATE["bytes"] is not None:
            NET_STATE["speed"] = max(0.0, (current - NET_STATE["bytes"]) / (now - last))
        NET_STATE.update(time=now, bytes=current)
    return NET_STATE["speed"]

def format_speed(bytes_per_sec):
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

def battery_charging(battery):
    try:
        for path in sorted(Path("/sys/class/power_supply").glob("BAT*")):
            status = (path / "status").read_text().strip().lower()
            if status: return status == "charging"
    except Exception:
        pass
    return bool(battery.power_plugged) and float(battery.percent) < 100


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

def draw_big_clock(win, y, x, color=None):
    # Big HH:MM clock in the theme color (also used on the lock screen).
    text, suffix = big_clock_time()
    for row, line in enumerate(big_clock_lines(text)):
        safe_add(win, y + row, x, line, accent() if color is None else color)
    if suffix:
        safe_add(win, y + CLOCK_HEIGHT, x + CLOCK_WIDTH - len(suffix), suffix, accent() if color is None else color)


def draw_top_datetime(win, width, left_end=54, speed_text="", wifi=""):   # wifi = link text: ETHERNET or the Wi-Fi circles
    # Right-aligned "speed  wifi  date  time" in the top bar. The time is always drawn;
    # when space is short, the speed, then the date, are shortened or dropped.
    clock = clock_text()
    free = width - 2 - left_end
    full, compact = date_text(), compact_date_text()
    with_speed = [p for p in (speed_text, wifi) if p]
    without_speed = [wifi] if wifi else []
    options = []
    for group in (with_speed, without_speed):
        for date in (full, compact):
            options.append(" | ".join(group + [date, clock]))
    options.append(" | ".join(without_speed + [clock]))
    options.append(clock)
    text = next((t for t in options if len(t) <= free), clock)
    safe_add(win, 0, max(0, width - len(text) - 2), text, accent())


def process_sort_key(info):
    mode = SETTINGS.get("process_sort", "memory")
    if mode == "cpu": return -(info.get("cpu_percent") or 0)
    if mode == "pid": return info.get("pid") or 0
    return -(info.get("memory_percent") or 0)

def timed_key(win):
    win.timeout(max(250, int(1000 * SETTINGS.get("refresh_rate", 1))))
    try: key = win.getch()
    finally: win.timeout(-1)
    return key

def status_bar(win):
    # No persistent bottom bar in VTOS 2.1; app-local hints are drawn by each app.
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
        center(win,h-5,f"Selected: {shown.replace(day=selected_day).strftime('%d.%m.%Y')} | Today: {today.strftime('%d.%m.%Y')}",4)
        center(win,h-3,"←/→ month  ↑/↓ week  t today  q exit",5)
        status_bar(win); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        if key in (curses.KEY_LEFT,ord('h')): shown=(shown-datetime_module.timedelta(days=1)).replace(day=1); selected_day=min(selected_day,calendar_module.monthrange(shown.year,shown.month)[1])
        elif key in (curses.KEY_RIGHT,ord('l')): shown=(shown+datetime_module.timedelta(days=32)).replace(day=1); selected_day=min(selected_day,calendar_module.monthrange(shown.year,shown.month)[1])
        elif key==ord('t'): shown=today.replace(day=1); selected_day=today.day
        elif key==curses.KEY_UP: selected_day=max(1,selected_day-7)
        elif key==curses.KEY_DOWN: selected_day=min(calendar_module.monthrange(shown.year,shown.month)[1],selected_day+7)

def process_manager(win):
    if not psutil:
        win.erase(); center(win,4,"Install python3-psutil",5); wait_key(win); return
    selected=0; offset=0
    while True:
        win.erase(); h,w=win.getmaxyx()
        safe_add(win,0,2," PROCESS MANAGER ",accent()); safe_add(win,1,2,"↑↓ select | k terminate | PgUp/PgDn scroll | q exit",5)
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


def disk_usage_app(win):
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
        visible=max(1,h-4); offset=max(0,min(offset,max(0,len(rows)-visible)))
        for i,row in enumerate(rows[offset:offset+visible]):
            line,_,row_color=row
            safe_add(win,2+i,2,line[:w-4],row_color)
        safe_add(win,h-1,2,"↑↓ scroll | PgUp/PgDn | r reload packages | q return",5); win.refresh(); key=timed_key(win)
        if key in (ord("q"),27): return
        elif key==ord("r"): package_rows=dpkg_package_rows()
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max(0,len(rows)-visible),offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max(0,len(rows)-visible),offset+visible)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-visible)


def text_editor(win):
    raw=prompt(win,"File path: ").strip()
    if not raw: return
    path=Path(raw).expanduser()
    if not path.is_absolute(): path=Path.cwd()/path
    try: lines=path.read_text(encoding="utf-8",errors="replace").splitlines() if path.exists() else [""]
    except Exception as e:
        win.erase(); center(win,4,f"Cannot open: {e}",6); wait_key(win); return
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2,f" TEXT EDITOR — {path.name} ",accent())
        for i,line in enumerate(lines[:max(1,h-5)]): safe_add(win,2+i,2,line[:w-4],1)
        safe_add(win,h-2,2,"a append line | s save | q exit",5); status_bar(win); win.refresh()
        key=timed_key(win)
        if key in (ord("q"),27): return
        elif key==ord("a"):
            text=prompt(win,"Text: ")
            if not PROMPT_CANCELLED: lines.append(text)
        elif key==ord("s"):
            try:
                path.parent.mkdir(parents=True,exist_ok=True); path.write_text("\n".join(lines)+"\n",encoding="utf-8")
                safe_add(win,h-2,2,"Saved.",4); win.refresh(); time.sleep(.5)
            except Exception as e: safe_add(win,h-2,2,f"Save error: {e}"[:w-4],6); win.refresh(); time.sleep(1)

def file_search(win):
    query=prompt(win,"Filename contains: ").strip()
    if not query: return
    found=[]
    for base,dirs,files in os.walk(Path.cwd()):
        dirs[:]=[d for d in dirs if d not in {".git","__pycache__",".cache"}]
        for name in dirs+files:
            if query.casefold() in name.casefold():
                found.append(str(Path(base)/name))
                if len(found)>=300: break
        if len(found)>=300: break
    text_viewer(win,"FILE SEARCH","\n".join(found) if found else "No matches found.")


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
        center(win,base+2,f"Vibecoded Terminal Operating System | Version {VERSION}",accent())
        try: win.hline(base+4,2,curses.ACS_HLINE,w-4)
        except curses.error: pass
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
            content += [f"CPU: {platform.processor() or 'Unknown'} | {psutil.cpu_count(logical=False) or '?'} physical / {psutil.cpu_count() or '?'} logical",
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
        safe_add(win,h-2,2,"↑↓ scroll | PgUp/PgDn | q / ESC return",5)
        win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max_offset,offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max_offset,offset+available)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-available)


# ─────────────────────────────────────────────
# File manager
# ─────────────────────────────────────────────

def file_manager(win):
    current = Path.cwd()
    selected = 0
    scroll = 0

    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " FILE MANAGER ", accent())
        safe_add(win, 1, 2, str(current), 5)

        try:
            items = sorted(
                current.iterdir(),
                key=lambda p: (not p.is_dir(), p.name.lower())
            )
        except (PermissionError, OSError):
            items = []

        if not SETTINGS.get("show_hidden", False):
            items = [p for p in items if not p.name.startswith(".")]

        entries = [Path("..")] + items
        selected = max(0, min(selected, len(entries) - 1))

        list_height = max(1, h - 5)

        if selected >= scroll + list_height:
            scroll = selected - list_height + 1
        if selected < scroll:
            scroll = selected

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
            safe_add(win, y, 2, name, color)

        safe_add(win, h - 2, 2,
                 "↑↓ Navigate  ENTER Open  BACKSPACE Up  q Exit", 5)

        status_bar(win)

        win.refresh()
        key = timed_key(win)

        if key == 27:
            return
        elif key == ord("q"):
            return None

        elif key in (curses.KEY_UP, ord("k")):
            selected = max(0, selected - 1)

        elif key in (curses.KEY_DOWN, ord("j")):
            selected = min(len(entries) - 1, selected + 1)

        elif key in (curses.KEY_BACKSPACE, 127, 8):
            current = current.parent
            selected = 0
            scroll = 0

        elif key in (10, 13, curses.KEY_ENTER):
            item = entries[selected]

            if item.name == "..":
                current = current.parent
                selected = 0
                scroll = 0
                continue

            target = current / item

            if target.is_dir():
                current = target
                selected = 0
                scroll = 0

            else:
                try:
                    if target.stat().st_size > 2_000_000:
                        run_external(win, f"less {shlex_quote(str(target))}")
                    else:
                        text = target.read_text(errors="replace")
                        text_viewer(win, target.name, text)
                except Exception as e:
                    win.erase()
                    center(win, 5, f"Cannot open file: {e}", 6)
                    wait_key(win)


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

        visible = max(1, h - 4)

        for i, line in enumerate(lines[offset:offset + visible]):
            safe_add(win, 2 + i, 1, line[:w - 2], 1)

        safe_add(win, h - 1, 2, "↑↓ Scroll  PgUp/PgDn  q Close", 5)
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
        safe_add(win, 1, 2, f"Refresh: {SETTINGS.get('refresh_rate', 1)} sec | ↑↓ scroll processes | q: exit", 5)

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
        safe_add(win,2,2,"←→ select module | ENTER open | q return",5)
        for i,(name,fn) in enumerate(modes):
            pointer_line(win,4+i,3,name,i==selected)
        status_bar(win); win.refresh()
        key=timed_key(win)
        if key in (ord("q"),27): return
        if key in (curses.KEY_LEFT,curses.KEY_UP): selected=(selected-1)%len(modes)
        elif key in (curses.KEY_RIGHT,curses.KEY_DOWN): selected=(selected+1)%len(modes)
        elif key in (10,13,curses.KEY_ENTER): modes[selected][1](win)

def games_app(win):
    try: win.keypad(True)
    except Exception: pass
    games=[("Snake",snake_app),("2048",game_2048)]
    selected=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," GAMES ",accent())
        safe_add(win,2,2,"↑↓ select | ENTER play | q return",5)
        for i,(name,fn) in enumerate(games): pointer_line(win,4+i,3,name,i==selected)
        safe_add(win,h-2,2,"VTOS Games",5); win.refresh(); key=timed_key(win)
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
            win.erase(); safe_add(win,0,2," SNAKE SETTINGS ",accent())
            opts=[("Field size",presets[field_idx][0]),("Speed",["Slow","Normal","Fast","Very fast"][speed_idx]),("Food count",str(food_counts[food_idx])),("Start game","ENTER")]
            for i,(label,value) in enumerate(opts): safe_add(win,4+i,3,f"{label:<16}: {value}",2 if i==selected else 1)
            safe_add(win,h-2,2,"↑↓ choose option | ←→ adjust | ENTER start | q games menu",5); win.refresh(); k=timed_key(win)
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
        while not gameover:
            win.erase(); safe_add(win,0,2," SNAKE ",accent()); safe_add(win,1,2,f"Score {score} | Record {record} | ←↑↓→ move | q quit",5)
            # Visible enclosure: + corners, - horizontal edges, | vertical edges.
            safe_add(win,3,3,"+"+"-"*(field_w-2)+"+",accent())
            safe_add(win,3+field_h-1,3,"+"+"-"*(field_w-2)+"+",accent())
            for yy in range(1,field_h-1):
                safe_add(win,3+yy,3,"|",accent())
                safe_add(win,3+yy,3+field_w-1,"|",accent())
            for yy,xx in snake: safe_add(win,3+yy,3+xx,"█",accent())
            for yy,xx in foods: safe_add(win,3+yy,3+xx,"●",5)
            win.refresh(); win.timeout(int(speeds[speed_idx]*(1.65 if direction[0] else 1.0))); k=win.getch(); win.timeout(-1)
            if k in (ord('q'),27): gameover=True; break
            dirs={curses.KEY_UP:(-1,0),curses.KEY_DOWN:(1,0),curses.KEY_LEFT:(0,-1),curses.KEY_RIGHT:(0,1)}
            if k in dirs and dirs[k]!=( -direction[0],-direction[1]): direction=dirs[k]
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
        win.erase(); center(win,4,"GAME OVER" if score else "GAME ENDED",6); center(win,6,f"Score: {score} | Record: {record}",5)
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
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," 2048 ",accent()); safe_add(win,1,2,f"Score {score} | Arrow keys move | q exit",5)
        for r in range(size):
            for c in range(size):
                val=board[r][c]; safe_add(win,4+r*3, max(2,(w-25)//2+c*7),f"{val or '.':^5}",accent() if val>=128 else 2 if val else 1)
        if over: safe_add(win,2,2,"GAME OVER: no moves left | ENTER restart | q exit",6)
        elif won: safe_add(win,2,2,"You reached 2048! Keep playing if you like",4)
        safe_add(win,h-2,2,"Merge identical tiles to reach 2048",5); win.refresh(); k=timed_key(win)
        if k in (ord('q'),27): return
        dirs={curses.KEY_LEFT:'left',curses.KEY_RIGHT:'right',curses.KEY_UP:'up',curses.KEY_DOWN:'down'}
        if over:
            if k in (10,13,curses.KEY_ENTER): new_game(); won=False
        elif k in dirs and move(dirs[k]): spawn()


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
        extra = (f" | {info['speed']} Mbit/s" if info["speed"] else "") + (f" | MTU {info['mtu']}" if info["mtu"] else "")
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
    offset = 0; follow = True
    try:
        while True:
            win.erase(); h, w = win.getmaxyx()
            safe_add(win, 0, 2, f" {title} ", accent())
            safe_add(win, 1, 2, ("$ " + " ".join(argv))[:max(10, w - 4)], 5)
            lines = list(state["lines"]); visible = max(1, h - 6); max_offset = max(0, len(lines) - visible)
            if follow: offset = max_offset
            offset = max(0, min(offset, max_offset))
            for i, line in enumerate(lines[offset:offset + visible]): safe_add(win, 3 + i, 2, line.expandtabs(4)[:max(10, w - 4)], 1)
            if state["done"]: safe_add(win, h - 3, 2, f"Finished (exit code {state['rc']})" if state["rc"] is not None else "Finished", 4 if state["rc"] == 0 else 6)
            else: safe_add(win, h - 3, 2, "Running… q / ESC stops", 5)
            safe_add(win, h - 2, 2, "↑↓ scroll | PgUp/PgDn | q / ESC close", 5)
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


NETWORK_OPTIONS = [
    ("Network overview (interfaces, gateway, DNS)", net_do_overview),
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
        link = "Ethernet" if ethernet_connected() else ("Wi-Fi" if wifi_level() > 0 else "no link")
        safe_add(win, 2, 3, f"Hostname: {host}", 4); safe_add(win, 3, 3, f"Local IP: {ip}", 3)
        safe_add(win, 4, 3, f"Link:     {link}", 1)
        visible = max(1, h - 9)
        if selected < offset: offset = selected
        if selected >= offset + visible: offset = selected - visible + 1
        for i, (name, _) in enumerate(NETWORK_OPTIONS[offset:offset + visible]): pointer_line(win, 6 + i, 3, name, i + offset == selected)
        if offset > 0: safe_add(win, 6, w - 4, "▲", accent())
        if offset + visible < len(NETWORK_OPTIONS): safe_add(win, 5 + visible, w - 4, "▼", accent())
        safe_add(win, h - 2, 2, "↑↓/←→ select | ENTER run (results open inside VTOS) | q return", 5)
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
            return op(left, right)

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
            return fn(*args)
        if isinstance(node, ast.Name) and node.id in ("pi","e"):
            return math.pi if node.id=="pi" else math.e
        raise ValueError("Invalid expression")

    return evaluate(tree)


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
    offset=0
    while True:
        win.erase()
        h, w = win.getmaxyx()

        safe_add(win, 0, 2, " VTOS NOTES ", accent())

        try:
            content = NOTES.read_text(errors="replace")
        except Exception:
            content = ""

        lines = content.splitlines()
        visible = max(1, h - 5)
        max_offset = max(0, len(lines) - visible)
        offset = max(0, min(offset, max_offset))

        for i, line in enumerate(lines[offset:offset + visible]):
            safe_add(win, 2 + i, 2, line[:w - 4], 1)

        if len(lines) > visible:
            safe_add(win, h - 3, 2, f"lines {offset + 1}-{min(len(lines), offset + visible)} of {len(lines)}", 4)

        safe_add(win, h - 2, 2,
                 "↑↓ scroll | a Add line | c Clear | q / ESC Exit", 5)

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
                with NOTES.open("a", encoding="utf-8") as f:
                    f.write(new_line + "\n")
                offset = len(lines) + 1   # jump to the new line (clamped on redraw)

        elif key == ord("c"):
            safe_add(win, h - 3, 2, "Clear notes? y/N", 6)
            status_bar(win)
            win.refresh()

            if win.getch() in (ord("y"), ord("Y")):
                NOTES.write_text("", encoding="utf-8")
                offset = 0


# ─────────────────────────────────────────────
# Application launcher
# ─────────────────────────────────────────────

APP_CONFIG=CONFIG/"apps.json"
DEFAULT_APPS=[("Firefox","firefox"),("Chromium","chromium"),("File manager","xdg-open ~"),("Text editor","xed"),("LibreOffice","libreoffice"),("VLC","vlc"),("Steam","steam"),("Terminal","x-terminal-emulator")]
def apps_app(win):
    try: options=json.loads(APP_CONFIG.read_text(encoding="utf8"))
    except Exception: options=[list(x) for x in DEFAULT_APPS]
    selected=0; offset=0
    while True:
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," APPLICATIONS ",accent()); safe_add(win,2,2,"↑↓ select | ENTER launch | a add | d delete | q return",5)
        visible=max(1,h-8); offset=max(0,min(offset, max(0,len(options)-visible)))
        for i,(name,cmd) in enumerate(options[offset:offset+visible]):
            idx=i+offset; pointer_line(win,4+i,2,name,idx==selected)
        safe_add(win,h-3,2,f"{len(options)} apps | {selected+1 if options else 0}/{len(options)}",4); status_bar(win); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        if key==curses.KEY_UP: selected=max(0,selected-1); offset=max(0,offset-1 if selected<offset else offset)
        elif key==curses.KEY_DOWN: selected=min(len(options)-1,selected+1) if options else 0; offset=selected if selected>=offset+visible else offset
        elif key in (10,13,curses.KEY_ENTER) and options: run_external(win,options[selected][1])
        elif key==ord('a'):
            name=prompt(win,"Application name: ").strip(); cmd="" if PROMPT_CANCELLED else prompt(win,"Command: ").strip()
            if name and cmd and not PROMPT_CANCELLED: options.append([name,cmd]); APP_CONFIG.write_text(json.dumps(options,indent=2),encoding="utf8"); selected=len(options)-1
        elif key==ord('d') and options:
            if prompt(win,f"Delete {options[selected][0]}? y/N: ").lower()=='y': options.pop(selected); selected=min(selected,max(0,len(options)-1)); APP_CONFIG.write_text(json.dumps(options,indent=2),encoding="utf8")

def stopwatch_app(win):
    try: win.keypad(True)
    except Exception: pass
    running=False; started=0.0; elapsed=0.0
    while True:
        win.erase(); h,w=win.getmaxyx(); now=time.monotonic()
        current=elapsed+(now-started if running else 0)
        hours=int(current//3600); mins=int((current%3600)//60); secs=int(current%60); millis=int((current-int(current))*1000)
        safe_add(win,0,2," STOPWATCH ",accent()); center(win,4,f"{hours:02d}:{mins:02d}:{secs:02d}.{millis:03d}",accent())
        center(win,7,"s start/stop | r reset | q return",5); win.refresh()
        win.timeout(30 if running else max(250,int(1000*SETTINGS.get("refresh_rate",1))))
        try: k=win.getch()
        finally: win.timeout(-1)
        if k in (ord('q'),27): return
        now=time.monotonic()   # fresh time: the one taken before waiting for the key is stale
        if k==ord('s'):
            if running: elapsed+=now-started; running=False
            else: started=now; running=True
        elif k==ord('r'): elapsed=0; started=now if running else 0


def shell_app(win):
    run_external(win, os.environ.get("SHELL", "/bin/bash"))


# ─────────────────────────────────────────────
# Settings
# ─────────────────────────────────────────────

SETTING_CATEGORIES=[
    ("CUSTOMISATION",[("Theme","theme"),("Clock face style","clock_style"),("Clock format","time_format"),("Show seconds","show_seconds"),("Date format","date_format"),("Calendar week starts","week_start"),("Desktop system details","dashboard_extra"),("File manager icons","file_icons")]),
    ("TIME & DATE",[("Timezone","timezone"),("System time","system_time")]),
    ("PERFORMANCE",[("Refresh interval","refresh_rate"),("Process sort","process_sort"),("Package list size","package_list")]),
    ("FILES",[("Show hidden files","show_hidden")]),
    ("SAFETY",[("Lock password","lock_password"),("Confirm external commands","confirm_external"),("Confirm process kill","confirm_kill")]),
    ("MAINTENANCE",[("Reset settings","reset")]),
]

SETTING_HELP={
    "theme":"Accent color for highlights, borders, bars and the clock.",
    "clock_style":"Big clock on the main menu and lock screen: Blocks (█) or Slashes ( _ - \\ / . | ).",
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
    "lock_password":"Password for the lock screen. ENTER creates one (typed twice) or removes it (asks for the current password).",
    "confirm_external":"Ask y/N before running external commands (apps, ping, shell).",
    "confirm_kill":"Ask y/N before terminating a process in Process Manager.",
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
                "week_start":"Sunday" if SETTINGS.get("week_start","monday")=="sunday" else "Monday","package_list":f'{SETTINGS.get("package_list",100)} packages',"reset":"ENTER to reset","lock_password":"Set" if lock_password_exists() else "Not set","clock_style":"Slashes" if SETTINGS.get("clock_style","blocks")=="slashes" else "Blocks"}
        visible=max(3,h-7)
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
        if scroll>0: safe_add(win,2,w-4,"▲",accent())
        if scroll+visible<len(rows): safe_add(win,3+visible,w-4,"▼",accent())
        safe_add(win,h-3,2,"↑↓ select | ←→ / Enter change | q return",5)
        if notice: safe_add(win,h-4,2,notice[0][:max(0,w-8)],notice[1])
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
        elif name=="refresh_rate": SETTINGS["refresh_rate"]=0.5 if SETTINGS["refresh_rate"]>=2 else round(SETTINGS["refresh_rate"]+0.5,1)
        elif name=="show_seconds": SETTINGS["show_seconds"]=not SETTINGS.get("show_seconds",True)
        elif name=="confirm_external": SETTINGS["confirm_external"]=not SETTINGS.get("confirm_external",True)
        elif name=="dashboard_extra": SETTINGS["dashboard_extra"]=not SETTINGS.get("dashboard_extra",True)
        elif name=="clock_style": SETTINGS["clock_style"]="slashes" if SETTINGS.get("clock_style","blocks")=="blocks" else "blocks"
        elif name=="show_hidden": SETTINGS["show_hidden"]=not SETTINGS.get("show_hidden",False)
        elif name=="file_icons": SETTINGS["file_icons"]=not SETTINGS.get("file_icons",True)
        elif name=="process_sort":
            vals=["memory","cpu","pid"]; idx=vals.index(SETTINGS["process_sort"]) if SETTINGS.get("process_sort") in vals else 0; SETTINGS["process_sort"]=vals[(idx+direction)%len(vals)]
        elif name=="confirm_kill": SETTINGS["confirm_kill"]=not SETTINGS.get("confirm_kill",True)
        elif name=="week_start": SETTINGS["week_start"]="sunday" if SETTINGS.get("week_start","monday")=="monday" else "monday"
        elif name=="package_list":
            vals=[50,100,200,500]; idx=vals.index(SETTINGS["package_list"]) if SETTINGS.get("package_list") in vals else 1; SETTINGS["package_list"]=vals[(idx+direction)%len(vals)]
        elif name=="reset":
            if key in (10,13,curses.KEY_ENTER):
                safe_add(win,h-3,2," "*max(0,w-4),1); safe_add(win,h-2,2," "*max(0,w-4),1)
                if prompt(win,"Reset all settings to default? y/N: ").strip().lower()=="y":
                    SETTINGS.update(DEFAULT_SETTINGS); theme_name=SETTINGS["theme"]; refresh_theme_pairs(); apply_timezone()
        elif name=="lock_password":
            if key in (10,13,curses.KEY_ENTER): notice=manage_lock_password(win)
        elif name=="system_time":
            value=prompt(win,"System time YYYY-MM-DD HH:MM:SS (blank cancels): ").strip()
            if value: run_external(win,"sudo timedatectl set-time "+shlex.quote(value))
        save_settings()


def save_settings():
    SETTINGS["theme"]=theme_name; curses.init_pair(2,curses.COLOR_BLACK,THEMES[theme_name]["accent"])
    (CONFIG/"settings.json").write_text(json.dumps(SETTINGS,indent=2),encoding="utf-8")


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
    if SETTINGS.get("clock_style") not in ("blocks","slashes"): SETTINGS["clock_style"]="blocks"
    if SETTINGS.get("package_list") not in (50,100,200,500): SETTINGS["package_list"]=100
    if SETTINGS.get("find_color") not in FIND_COLORS: SETTINGS["find_color"]="theme"
    theme_name=SETTINGS["theme"]; refresh_theme_pairs(); apply_timezone()


# ─────────────────────────────────────────────
# Power menu
# ─────────────────────────────────────────────

def power_app(win):
    options=[("Return to menu",None),("Lock screen","lock"),("Shutdown VTOS","exit"),("Reboot Linux","reboot"),("Shut down Linux","poweroff")]
    selected=0
    while True:
        win.erase(); h,w=win.getmaxyx(); center(win,3,"POWER OPTIONS",accent())
        for i,(label,_) in enumerate(options): center(win,6+i,label,2 if i==selected else 1)
        center(win,h-3,"↑↓ select | Enter confirm | q return",5); win.refresh(); key=timed_key(win)
        if key in (ord("q"),27): return None
        elif key==curses.KEY_UP: selected=(selected-1)%len(options)
        elif key==curses.KEY_DOWN: selected=(selected+1)%len(options)
        elif key in (10,13,curses.KEY_ENTER):
            action=options[selected][1]
            if action is None: return None
            if action in ("exit","lock"): return action
            center(win,12,"Confirm? y/N",6); win.refresh(); win.timeout(-1); confirm=win.getch()  # blocking: stays until a key is pressed
            if confirm in (ord("y"),ord("Y")):
                curses.endwin(); os.system("sudo reboot" if action=="reboot" else "sudo poweroff"); return "exit_system"


# ─────────────────────────────────────────────
# Additional applications (2.1)
# ─────────────────────────────────────────────

def timer_app(win):
    try: win.keypad(True)
    except Exception: pass
    presets=[("1 minute",60),("5 minutes",300),("10 minutes",600),("15 minutes",900),("25 minutes (focus)",1500),("Custom (minutes)",None)]
    selected=0; state="idle"; total=0; left=0.0; end_at=0.0
    while True:
        now=time.monotonic()
        if state=="running":
            left=max(0.0,end_at-now)
            if left<=0:
                state="finished"
                try: curses.beep()
                except curses.error: pass
        win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2," TIMER ",accent())
        if state=="idle":
            safe_add(win,2,2,"↑↓ select | ENTER start | q return",5)
            for i,(label,_) in enumerate(presets): pointer_line(win,4+i,3,label,i==selected)
        else:
            rem=int(left)+(1 if left>int(left) else 0)
            hh,rem=divmod(rem,3600); mm,ss=divmod(rem,60)
            center(win,4,f"{hh:02d}:{mm:02d}:{ss:02d}",accent())
            center(win,6,bar(total-left,total,30),accent())
            label,col={"running":("RUNNING",4),"paused":("PAUSED",5),"finished":("TIME IS UP!",6)}[state]
            center(win,8,label,col)
            hint="SPACE pause | r reset | q return" if state=="running" else ("SPACE resume | r reset | q return" if state=="paused" else "r / ENTER new timer | q return")
            center(win,11,hint,5)
        win.refresh()
        win.timeout(100 if state=="running" else max(250,int(1000*SETTINGS.get("refresh_rate",1))))
        try: k=win.getch()
        finally: win.timeout(-1)
        if k in (ord('q'),27): return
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
                total=secs; left=float(secs); end_at=time.monotonic()+secs; state="running"
        elif state=="running":
            if k==ord(' '): state="paused"
            elif k==ord('r'): state="idle"
        elif state=="paused":
            if k==ord(' '): end_at=time.monotonic()+left; state="running"
            elif k==ord('r'): state="idle"
        elif state=="finished":
            if k in (ord('r'),10,13,curses.KEY_ENTER): state="idle"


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
        visible=max(1,h-6); offset=max(0,min(offset,max(0,len(rows)-visible)))
        for i,(line,col) in enumerate(rows[offset:offset+visible]): safe_add(win,2+i,2,line[:w-4],col)
        safe_add(win,h-2,2,"↑↓ scroll | q return",5); win.refresh(); key=timed_key(win)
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
        safe_add(win,1,2,"↑↓ select | a add | SPACE/ENTER done | d delete | c clear done | q return",5)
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
        safe_add(win,2,2,"↑↓ select category | ENTER open | q return",5)
        for i,c in enumerate(cats): pointer_line(win,4+i,3,c,i==selected)
        win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: selected=(selected-1)%len(cats)
        elif key==curses.KEY_DOWN: selected=(selected+1)%len(cats)
        elif key in (10,13,curses.KEY_ENTER):
            cat=cats[selected]; units=UNIT_CATEGORIES[cat]; lookup={u.lower():u for u in units}; results=[]; message=""
            while True:
                win.erase(); h,w=win.getmaxyx(); safe_add(win,0,2,f" UNIT CONVERTER — {cat} ",accent())
                safe_add(win,2,2,"Units: "+", ".join(units),5); safe_add(win,3,2,"Enter a value and unit, e.g. 10 "+next(iter(units)),5)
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
        safe_add(win,2,2,"↑↓ select | ←→ change | g / ENTER generate | q return",5)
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


def hex_viewer_app(win):
    try: win.keypad(True)
    except Exception: pass
    raw=prompt(win,"File path: ").strip()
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
        total_rows=max(1,(len(data)+per-1)//per); visible=max(1,h-5); offset=max(0,min(offset,max(0,total_rows-visible)))
        for i in range(visible):
            r=offset+i
            if r>=total_rows: break
            chunk=data[r*per:(r+1)*per]
            hexpart=" ".join(f"{b:02x}" for b in chunk)
            ascii_part="".join(chr(b) if 32<=b<127 else "." for b in chunk)
            safe_add(win,3+i,2,f"{r*per:08x}  {hexpart:<{per*3-1}}  |{ascii_part}|",1)
        safe_add(win,h-1,2,"↑↓ scroll | PgUp/PgDn | Home/End | q return",5); win.refresh(); key=timed_key(win)
        if key in (ord('q'),27): return
        elif key==curses.KEY_UP: offset=max(0,offset-1)
        elif key==curses.KEY_DOWN: offset=min(max(0,total_rows-visible),offset+1)
        elif key==curses.KEY_NPAGE: offset=min(max(0,total_rows-visible),offset+visible)
        elif key==curses.KEY_PPAGE: offset=max(0,offset-visible)
        elif key==curses.KEY_HOME: offset=0
        elif key==curses.KEY_END: offset=max(0,total_rows-visible)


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
# Boot screen, lock screen, shutdown screen (2.1)
# ─────────────────────────────────────────────

LOCK_FILE = CONFIG / "lock.json"
LOCK_ITERATIONS = 200_000

def draw_logo(win, color=1):
    # System logo (same art as on Desktop), centered both ways. Returns the top row.
    h, w = win.getmaxyx()
    top = max(0, (h - len(LOGO_ART)) // 2)
    for row, art_line in enumerate(LOGO_ART):
        center(win, top + row, art_line, color)
    return top

def load_lock_record():
    # {"salt": ..., "hash": ...} or None when no (valid) password is set.
    try:
        data = json.loads(LOCK_FILE.read_text(encoding="utf-8"))
        if isinstance(data, dict) and data.get("salt") and data.get("hash"):
            return data
    except Exception:
        pass
    return None

def lock_password_exists():
    return load_lock_record() is not None

def _lock_hash(password, salt_hex, iterations):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt_hex), iterations).hex()

def set_lock_password(password):
    salt = secrets.token_hex(16)
    record = {"salt": salt, "iterations": LOCK_ITERATIONS, "hash": _lock_hash(password, salt, LOCK_ITERATIONS)}
    LOCK_FILE.write_text(json.dumps(record), encoding="utf-8")
    try: os.chmod(LOCK_FILE, 0o600)
    except OSError: pass

def check_lock_password(password, record=None):
    record = record or load_lock_record()
    if record is None: return True
    try:
        expected = _lock_hash(password, record["salt"], int(record.get("iterations", LOCK_ITERATIONS)))
        return hmac.compare_digest(expected, record["hash"])
    except Exception:
        return False

def remove_lock_password():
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
        safe_add(win, h - 2, 2, "> " + "*" * len(buffer), 4)
        win.refresh()
        try: ch = win.get_wch()
        except curses.error: continue
        if ch in ("\n", "\r") or ch == curses.KEY_ENTER: return buffer
        if ch == "\x1b": return None
        if ch in ("\x7f", "\b") or ch == curses.KEY_BACKSPACE: buffer = buffer[:-1]
        elif isinstance(ch, str) and ch.isprintable() and len(buffer) < 64: buffer += ch

def manage_lock_password(win):
    # Settings → Lock password. Returns (message, color).
    if load_lock_record() is None:
        first = prompt_secret(win, "New password (Esc cancels):")
        if not first: return ("Cancelled: password not set", 5)
        if " " in first: return ("Password cannot contain spaces (Space unlocks the screen)", 6)
        second = prompt_secret(win, "Confirm password:")
        if second is None: return ("Cancelled: password not set", 5)
        if second != first: return ("Passwords do not match: password not set", 6)
        set_lock_password(first)
        return ("Password created", 4)
    current = prompt_secret(win, "Enter the current password to remove it (Esc cancels):")
    if current is None: return ("Cancelled: password kept", 5)
    if check_lock_password(current):
        remove_lock_password()
        return ("Password removed", 4)
    return ("Wrong password: password kept", 6)

def boot_sequence(win):
    # 1) white logo exactly 1 second, centered; settings are loaded while it is on screen.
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
        lambda: (net_speed(), wifi_level(), ethernet_connected()),
        lambda: (shutil.disk_usage("/"), CONFIG.mkdir(parents=True, exist_ok=True), DATA.mkdir(parents=True, exist_ok=True)),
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

def lock_screen(win):
    # Clock and date (follow Settings) in the upper part; the password line is the exact screen center.
    # Enter or Space unlocks (with a password it has to be typed first).
    record = load_lock_record()
    typed = ""; wrong = False
    try: win.keypad(True)
    except Exception: pass
    while True:
        win.erase(); h, w = win.getmaxyx()
        clock_y = max(0, h // 2 - 10)
        draw_big_clock(win, clock_y, max(0, (w - CLOCK_WIDTH) // 2))
        center(win, clock_y + CLOCK_HEIGHT + 2, date_text(), accent())
        if record is not None:
            field_y = h // 2
            field_x = max(0, (w - len("> Enter password")) // 2)
            safe_add(win, field_y, field_x, ">", 4)
            if wrong: safe_add(win, field_y, field_x + 2, "Wrong password. Try again", 6)
            elif typed: safe_add(win, field_y, field_x + 2, "*" * len(typed), accent())
            else: safe_add(win, field_y, field_x + 2, "Enter password", 1)
        win.refresh()
        win.timeout(250)
        try: ch = win.get_wch()
        except curses.error: continue      # no key: just redraw (the clock keeps running)
        finally: win.timeout(-1)
        if ch in ("\n", "\r", " ") or ch == curses.KEY_ENTER:
            if record is None or check_lock_password(typed, record): return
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
# Shared helpers for network apps (2.1)
# ─────────────────────────────────────────────

FIND_UA = "Mozilla/5.0 (X11; Linux x86_64; rv:128.0) Gecko/20100101 Firefox/128.0 VTOS-Find/" + VERSION


def run_task(win, title, func, hint="Esc / q cancel"):
    # Runs func() in a background thread while a spinner is shown (the interface never freezes).
    # Returns ("ok", value), ("error", exception) or ("cancel", None).
    result = {}

    def worker():
        try: result["value"] = func()
        except BaseException as error: result["error"] = error

    thread = threading.Thread(target=worker, daemon=True)
    thread.start()
    frames = "|/-\\"; step = 0
    while thread.is_alive():
        win.erase(); h, w = win.getmaxyx()
        center(win, h // 2, f"{frames[step % 4]}  {title}"[:max(10, w - 4)], accent())
        center(win, h // 2 + 2, hint, 5)
        win.refresh()
        win.timeout(120)
        try: key = win.getch()
        finally: win.timeout(-1)
        if key in (27, ord("q")): return ("cancel", None)
        step += 1
    if "error" in result: return ("error", result["error"])
    return ("ok", result.get("value"))


def explain_error(error):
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
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", url): url = "https://" + url
    parts = urllib.parse.urlsplit(url)
    if parts.scheme.lower() not in ("http", "https"): raise ValueError("Only http:// and https:// addresses are supported")
    host = parts.hostname or ""
    if not host: raise ValueError("Address has no host name")
    try: host = host.encode("idna").decode("ascii")
    except UnicodeError: pass
    netloc = f"[{host}]" if ":" in host else host
    if parts.port: netloc += f":{parts.port}"
    path = urllib.parse.quote(parts.path, safe="/%:@!$&'()*+,;=~-._")
    query = urllib.parse.quote(parts.query, safe="=&%:@!$'()*+,;/?~-._")
    return urllib.parse.urlunsplit((parts.scheme.lower(), netloc, path, query, ""))


def http_get(url, timeout=8, limit=2_000_000, data=None, headers=None):
    request_headers = {"User-Agent": FIND_UA,
                       "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                       "Accept-Language": "en-US,en;q=0.8,ru;q=0.6",
                       "Accept-Encoding": "identity"}
    request_headers.update(headers or {})
    request = urllib.request.Request(url, data=data, headers=request_headers)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        body = response.read(limit)
        return {"url": response.geturl(), "type": response.headers.get("Content-Type", "") or "",
                "charset": response.headers.get_content_charset(), "body": body,
                "status": getattr(response, "status", 200)}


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
# vt> Find: search engine parsers (2.1)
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


def search_duckduckgo(query):
    data = urllib.parse.urlencode({"q": query, "b": "", "kl": "wt-wt"}).encode()
    response = http_get("https://html.duckduckgo.com/html/", timeout=10, data=data,
                        headers={"Content-Type": "application/x-www-form-urlencoded", "Referer": "https://html.duckduckgo.com/"})
    page = decode_body(response)
    results = parse_search_html(page, "ddg")
    if not results and ("anomaly" in page or response["status"] == 202): raise RuntimeError("DuckDuckGo asked for a captcha")
    return results


def search_bing(query):
    url = "https://www.bing.com/search?" + urllib.parse.urlencode({"q": query, "setlang": "en"})
    return parse_search_html(decode_body(http_get(url, timeout=10)), "bing")


SEARCH_ENGINES = [("DuckDuckGo", search_duckduckgo), ("Bing", search_bing)]


def web_search(query):
    # Tries the engines one after another. Returns (engine name, results). Raises RuntimeError if all fail.
    problems = []
    for name, engine in SEARCH_ENGINES:
        try:
            results = engine(query)
            if results: return name, results[:40]
            problems.append(f"{name}: no results")
        except Exception as error:
            problems.append(f"{name}: {explain_error(error)}")
    raise RuntimeError("; ".join(problems))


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

class _PageParser(HTMLParser):
    SKIP = {"script", "style", "noscript", "template", "svg", "iframe", "object", "canvas", "select", "datalist"}
    VOID = {"br", "hr", "img", "input", "meta", "link", "area", "base", "col", "embed", "source", "track", "wbr"}
    FLUSH = {"p", "div", "section", "article", "header", "footer", "nav", "main", "aside", "ul", "ol", "table", "thead",
             "tbody", "tfoot", "tr", "form", "blockquote", "dl", "dt", "dd", "figure", "figcaption", "details", "summary",
             "address", "body", "fieldset", "caption"}
    HEADINGS = {"h1", "h2", "h3", "h4", "h5", "h6"}

    def __init__(self, base):
        super().__init__(convert_charrefs=True)
        self.base = base; self.title = ""; self.in_title = False; self.skip = 0
        self.blocks = []; self.buf = []; self.kind = "p"; self.in_pre = 0
        self.links = []; self.open = []

    def flush(self):
        text = "".join(self.buf); self.buf = []
        if self.in_pre: text = text.strip("\n")
        else: text = re.sub(r"\s*\u2502\s*$", "", " ".join(text.split()))
        if text.strip(): self.blocks.append({"t": "pre" if self.in_pre else self.kind, "text": text})

    def _add(self, text):
        self.buf.append(text)
        for anchor in self.open: anchor["text"] += text

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in self.SKIP:
            self.skip += 1; return
        if self.skip: return
        if tag == "title": self.in_title = True
        elif tag == "br": self.flush()
        elif tag == "hr": self.flush(); self.blocks.append({"t": "hr", "text": ""})
        elif tag in self.HEADINGS: self.flush(); self.kind = "h"
        elif tag == "li": self.flush(); self.kind = "li"
        elif tag == "pre": self.flush(); self.in_pre += 1
        elif tag in self.FLUSH: self.flush()
        elif tag == "a":
            href = (a.get("href") or "").strip(); url = None
            if href and not href.startswith("#") and not href.lower().startswith(("javascript:", "mailto:", "tel:")):
                url = urllib.parse.urljoin(self.base, href)
                if not url.lower().startswith(("http://", "https://")): url = None
            self.open.append({"url": url, "text": ""})
        elif tag == "img" and self.open and a.get("alt"): self._add(" " + a["alt"].strip() + " ")

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            self.skip = max(0, self.skip - 1); return
        if self.skip: return
        if tag == "title": self.in_title = False
        elif tag in self.HEADINGS or tag == "li": self.flush(); self.kind = "p"
        elif tag == "pre": self.flush(); self.in_pre = max(0, self.in_pre - 1)
        elif tag in ("td", "th") and not self.in_pre: self.buf.append(" \u2502 ")
        elif tag in self.FLUSH: self.flush()
        elif tag == "a" and self.open:
            anchor = self.open.pop(); label = " ".join(anchor["text"].split())
            if anchor["url"] and label and len(self.links) < 500:
                self.links.append({"text": label, "url": anchor["url"]})
                self.buf.append(f"[{len(self.links)}]")

    def handle_data(self, data):
        if self.in_title: self.title += data
        elif not self.skip: self._add(data)

    def close(self):
        super().close(); self.flush()


def html_to_blocks(page, base_url):
    parser = _PageParser(base_url)
    parser.feed(page); parser.close()
    return " ".join(parser.title.split()), parser.blocks, parser.links


def load_page(url):
    url = normalize_url(url)
    try: response = http_get(url, timeout=12, limit=3_000_000)
    except urllib.error.HTTPError as error: raise RuntimeError(f"HTTP {error.code} {error.reason}")
    ctype = response["type"].lower(); final = response["url"]
    if "html" in ctype or not ctype:
        title, blocks, links = html_to_blocks(decode_body(response), final)
    elif ctype.startswith("text/") or any(x in ctype for x in ("json", "xml", "javascript")):
        title, blocks, links = final, [{"t": "pre", "text": decode_body(response)}], []
    else:
        title, links = final, []
        blocks = [{"t": "p", "text": f"This content ({ctype.split(';')[0]}) cannot be shown as text. Press o to open it in your external browser."}]
    if not blocks: blocks = [{"t": "p", "text": "(This page has no readable text.)"}]
    return {"url": final, "title": title or final, "blocks": blocks, "links": links}


def render_page_lines(doc, width):
    # Wraps the page to the current terminal width. Returns [(text, kind)], kind: "h" heading, "n" normal.
    width = max(20, width); lines = []; blocks = doc["blocks"]
    for index, block in enumerate(blocks):
        kind, text = block["t"], block["text"]
        following = blocks[index + 1]["t"] if index + 1 < len(blocks) else None
        if kind == "hr": lines.append(("─" * width, "n")); continue
        if kind == "pre":
            lines += [(line.expandtabs(4)[:width], "n") for line in text.split("\n")]
        elif kind == "li":
            lines += [(line, "n") for line in textwrap.wrap(text, width, initial_indent="• ", subsequent_indent="  ") or ["•"]]
            if following == "li": continue
        else:
            lines += [(line, "h" if kind == "h" else "n") for line in textwrap.wrap(text, width) or [""]]
        lines.append(("", "n"))
    return lines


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


def find_open_external(win, url):
    try:
        if shutil.which("xdg-open") is None: raise RuntimeError("xdg-open is not installed")
        subprocess.Popen(["xdg-open", url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, env=child_env())
        return ("Opened in the external browser", 4)
    except Exception as error:
        return (f"Cannot open: {error}", 6)


def find_link_picker(win, doc):
    links = doc["links"]
    if not links: return None
    selected = 0; offset = 0
    while True:
        fg, hl = find_pairs()
        win.erase(); h, w = win.getmaxyx()
        safe_add(win, 0, 2, " vt> Find — links ", fg)
        safe_add(win, 1, 2, "↑↓ select | ENTER follow | q / ESC back", 5)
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
        safe_add(win, h - 2, 2, f"{selected + 1}/{len(links)}", 4)
        win.refresh(); key = timed_key(win)
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(len(links) - 1, selected + 1)
        elif key == curses.KEY_PPAGE: selected = max(0, selected - visible)
        elif key == curses.KEY_NPAGE: selected = min(len(links) - 1, selected + visible)
        elif key in (10, 13, curses.KEY_ENTER): return links[selected]["url"]


def find_browser(win, start_url):
    # Text browser: scroll, follow numbered links [n], back, reload, go to address, open externally.
    try: win.keypad(True)
    except Exception: pass
    doc = None; history = []; scroll = 0; pending = start_url; push = True; notice = None; cache = {}
    while True:
        if pending:
            target, pending = pending, None
            status, value = run_task(win, "Loading " + target[:60], lambda u=target: load_page(u))
            if status == "ok":
                if doc is not None and push: history.append((doc, scroll))
                doc = value; scroll = 0; cache = {}
            else:
                if status == "error":
                    message_screen(win, [f"Cannot open the page: {explain_error(value)}", target[:70]], 6, "vt> Find")
                if doc is None: return
            push = True
            continue
        fg, hl = find_pairs()
        win.erase(); h, w = win.getmaxyx()
        if cache.get("w") != w: cache = {"w": w, "lines": render_page_lines(doc, w - 4)}
        lines = cache["lines"]
        visible = max(1, h - 5); max_scroll = max(0, len(lines) - visible); scroll = max(0, min(scroll, max_scroll))
        safe_add(win, 0, 2, f" vt> Find — {doc['title']} "[:max(10, w - 4)], fg)
        safe_add(win, 1, 2, doc["url"][:max(10, w - 4)], 5)
        for i, (text, kind) in enumerate(lines[scroll:scroll + visible]):
            safe_add(win, 3 + i, 2, text, fg if kind == "h" else 1)
        percent = 100 if max_scroll == 0 else int(scroll * 100 / max_scroll)
        if scroll > 0: safe_add(win, 3, w - 3, "▲", fg)
        if scroll < max_scroll: safe_add(win, 3 + visible - 1, w - 3, "▼", fg)
        if notice: safe_add(win, h - 3, 2, notice[0][:max(0, w - 8)], notice[1])
        safe_add(win, h - 2, 2, f"↑↓ scroll | l links({len(doc['links'])}) | g go | b back | r reload | o external | q close   {percent}%"[:max(10, w - 4)], 5)
        win.refresh(); key = timed_key(win)
        if key != -1: notice = None
        if key in (ord("q"), 27): return
        elif key in (curses.KEY_UP, ord("k")): scroll -= 1
        elif key in (curses.KEY_DOWN, ord("j")): scroll += 1
        elif key in (curses.KEY_NPAGE, ord(" ")): scroll += visible
        elif key == curses.KEY_PPAGE: scroll -= visible
        elif key == curses.KEY_HOME: scroll = 0
        elif key == curses.KEY_END: scroll = max_scroll
        elif key == ord("l"):
            if not doc["links"]: notice = ("This page has no links", 5)
            else:
                url = find_link_picker(win, doc)
                if url: pending = url
        elif key == ord("g"):
            text = prompt(win, "Address (URL): ", doc["url"]).strip()
            if text and not PROMPT_CANCELLED:
                try: pending = normalize_url(text)
                except ValueError as error: notice = (str(error), 6)
        elif key in (ord("b"), curses.KEY_BACKSPACE, 127, 8):
            if history: doc, scroll = history.pop(); cache = {}
            else: notice = ("No previous page", 5)
        elif key == ord("r"): pending = doc["url"]; push = False
        elif key == ord("o"): notice = find_open_external(win, doc["url"])


FIND_GLYPHS = {
    "v": ["██╗   ██╗", "██║   ██║", "██║   ██║", "╚██╗ ██╔╝", " ╚████╔╝ ", "  ╚═══╝  "],
    "t": ["████████╗", "╚══██╔══╝", "   ██║   ", "   ██║   ", "   ██║   ", "   ╚═╝   "],
    ">": ["██╗   ", "╚██╗  ", " ╚██╗ ", " ██╔╝ ", "██╔╝  ", "╚═╝   "],
    " ": ["  "] * 6,
    "F": ["███████╗", "██╔════╝", "█████╗  ", "██╔══╝  ", "██║     ", "╚═╝     "],
    "i": ["██╗", "╚═╝", "██║", "██║", "██║", "╚═╝"],
    "n": ["███╗   ██╗", "████╗  ██║", "██╔██╗ ██║", "██║╚██╗██║", "██║ ╚████║", "╚═╝  ╚═══╝"],
    "d": ["██████╗ ", "██╔══██╗", "██║  ██║", "██║  ██║", "██████╔╝", "╚═════╝ "],
}

def find_logo_lines():
    rows = [""] * 6
    for char in "vt> Find":
        rows = [row + part for row, part in zip(rows, FIND_GLYPHS[char])]
    return rows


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


def find_results_view(win, query, engine, results):
    # Returns ("search", new query) or None. One result = 6 lines: name, link, short text, 2 lines of long text, "-" separator.
    try: win.keypad(True)
    except Exception: pass
    selected = 0; first = 0; meta = {}; busy = {"url": None}; since = [time.monotonic(), 0]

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
        safe_add(win, 0, 2, " vt> Find ", fg)
        safe_add(win, 1, 2, f'"{query}" — {len(results)} results via {engine}'[:max(10, w - 4)], 1)
        per_page = max(1, (h - 5) // 6)
        if selected < first: first = selected
        if selected >= first + per_page: first = selected - per_page + 1
        if since[1] != selected: since[:] = [time.monotonic(), selected]
        current = results[selected]
        # The bigger description of the selected result is read from the site itself (after a short pause).
        if current["url"] not in meta and busy["url"] is None and time.monotonic() - since[0] > 0.4:
            busy["url"] = current["url"]
            threading.Thread(target=fetch_meta, args=(current["url"],), daemon=True).start()
        for n, result in enumerate(results[first:first + per_page]):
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
            safe_add(win, y + 5, 2, "-" * max(1, w - 6), 1)
        if first > 0: safe_add(win, 3, w - 3, "▲", fg)
        if first + per_page < len(results): safe_add(win, 3 + per_page * 6 - 1, w - 3, "▼", fg)
        safe_add(win, h - 2, 2, f"↑↓ select | ENTER open | s new search | g url | o external | q back   {selected + 1}/{len(results)}"[:max(10, w - 4)], 5)
        win.refresh()
        win.timeout(200)      # short wait: the bigger description appears as soon as it is loaded
        try: key = win.getch()
        finally: win.timeout(-1)
        if key in (ord("q"), 27): return None
        elif key in (curses.KEY_UP, ord("k")): selected = max(0, selected - 1)
        elif key in (curses.KEY_DOWN, ord("j")): selected = min(len(results) - 1, selected + 1)
        elif key == curses.KEY_NPAGE: selected = min(len(results) - 1, selected + per_page)
        elif key == curses.KEY_PPAGE: selected = max(0, selected - per_page)
        elif key == curses.KEY_HOME: selected = 0
        elif key == curses.KEY_END: selected = len(results) - 1
        elif key in (10, 13, curses.KEY_ENTER): find_browser(win, current["url"])
        elif key == ord("o"): find_open_external(win, current["url"])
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
        status, value = run_task(win, f"Searching: {query}"[:70], lambda q=query: web_search(q))
        if status == "cancel": return
        if status == "error":
            message_screen(win, ["Search failed", str(value)[:200], "Check your internet connection (Network app)."], 6, "vt> Find"); return
        action = find_results_view(win, query, value[0], value[1])
        if action and action[0] == "search": query = action[1]; continue
        return


def find_submit(win, text):
    try:
        url = find_url_from_input(text)
        if url: find_browser(win, url)
        else: find_search(win, text)
    except ValueError as error:
        message_screen(win, [str(error)], 6, "vt> Find")


def find_app(win):
    try: win.keypad(True)
    except Exception: pass
    names = list(FIND_COLORS)
    swatch = {"theme": None, "cyan": 3, "green": 4, "amber": 5, "red": 6, "magenta": 7, "blue": 8, "white": 1}
    logo = find_logo_lines()
    text = ""; pos = 0; focus = 0     # focus 0 = search / URL field, 1 = color row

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
            if w >= len(logo[0]) + 2:
                for i, row in enumerate(logo): center(win, top + i, row, fg)
            else: center(win, top + 2, "vt> Find", fg)
            center(win, top + 7, "search the web or open a site from the terminal", 1)
            bw = max(20, min(w - 8, 66)); bx = max(0, (w - bw) // 2); by = top + 9
            border = fg if focus == 0 else 1
            safe_add(win, by, bx, "┌" + "─" * (bw - 2) + "┐", border)
            safe_add(win, by + 1, bx, "│", border); safe_add(win, by + 1, bx + bw - 1, "│", border)
            safe_add(win, by + 2, bx, "└" + "─" * (bw - 2) + "┘", border)
            inner = max(1, bw - 6); start = 0 if pos < inner else pos - inner + 1
            safe_add(win, by + 1, bx + 2, ">", fg)
            if text: safe_add(win, by + 1, bx + 4, text[start:start + inner], 1)
            else: safe_add(win, by + 1, bx + 4, "Search or type a URL, then press Enter"[:inner], 5)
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
            center(win, row_y + 2, "ENTER search / open | ↓ color, ←→ change (or TAB) | ^U clear | ESC exit", 5)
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
            if ch == "\x1b": return          # Esc leaves the app (Ctrl+U clears the field)
            elif ch in ("\n", "\r") or ch == curses.KEY_ENTER:
                if focus == 0 and text.strip():
                    try: curses.curs_set(0)
                    except curses.error: pass
                    find_submit(win, text.strip())
                else: focus = 0
            elif ch == "\t": change_color(1)
            elif ch == curses.KEY_BTAB: change_color(-1)
            elif ch == curses.KEY_DOWN: focus = 1
            elif ch == curses.KEY_UP: focus = 0
            elif ch == curses.KEY_LEFT:
                if focus == 1: change_color(-1)
                else: pos = max(0, pos - 1)
            elif ch == curses.KEY_RIGHT:
                if focus == 1: change_color(1)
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
# Text editor (2.1): any path, several formats / encodings / line endings
# ─────────────────────────────────────────────

EDITOR_FORMATS = ["txt", "md", "json", "csv", "html", "xml", "yaml", "ini", "conf", "log", "py", "sh"]
EDITOR_ENCODINGS = [("utf-8", "UTF-8"), ("utf-8-sig", "UTF-8 + BOM"), ("utf-16", "UTF-16"), ("cp1251", "Windows-1251"), ("latin-1", "Latin-1")]
EDITOR_EOLS = [("\n", "LF"), ("\r\n", "CRLF")]
EDITOR_MAX_BYTES = 5_000_000


def editor_decode(data):
    # Returns (text, encoding name). Understands BOMs, UTF-8, falls back to Windows-1251 / Latin-1.
    if data.startswith(b"\xef\xbb\xbf"): return data[3:].decode("utf-8", "replace"), "utf-8-sig"
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        try: return data.decode("utf-16"), "utf-16"
        except UnicodeDecodeError: pass
    try: return data.decode("utf-8"), "utf-8"
    except UnicodeDecodeError: pass
    try: return data.decode("cp1251"), "cp1251"
    except UnicodeDecodeError: return data.decode("latin-1"), "latin-1"


def editor_split(text):
    # Returns (lines, line ending, ends with a newline).
    eol = "\r\n" if "\r\n" in text else "\n"
    normal = text.replace("\r\n", "\n").replace("\r", "\n")
    final = normal.endswith("\n")
    lines = normal.split("\n")
    if final: lines.pop()
    return (lines or [""]), eol, final


def editor_join(lines, eol, final):
    if lines == [""]: return ""
    return eol.join(lines) + (eol if final else "")


def editor_fmt_of(path):
    return path.suffix[1:].lower() if path.suffix else "txt"


def editor_write(path, text, encoding):
    data = text.encode(encoding)         # may raise UnicodeEncodeError: nothing is written then
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink() or path.is_file() and not os.access(path.parent, os.W_OK):
        path.write_bytes(data); return
    temp = path.with_name(path.name + ".vtos-tmp")
    try:
        temp.write_bytes(data)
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
        safe_add(win, h - 2, 2, "↑↓ select | ENTER choose | ←→ change Format / Encoding / Line endings | ESC back", 5)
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
                if st["path"] is not None: st["path"] = st["path"].with_suffix("." + st["fmt"]); st["dirty"] = True
            elif name == "Encoding":
                codes = [c for c, _ in EDITOR_ENCODINGS]; idx = codes.index(st["enc"]) if st["enc"] in codes else 0
                st["enc"] = codes[(idx + step) % len(codes)]; st["dirty"] = True
            elif name == "Line endings":
                st["eol"] = "\r\n" if st["eol"] == "\n" else "\n"; st["dirty"] = True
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
        editor_write(path, editor_join(st["lines"], st["eol"], st["final"]), st["enc"])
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


def text_editor_app(win):
    try: win.keypad(True)
    except Exception: pass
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
                if b"\x00" in data[:8192] and not data.startswith((b"\xff\xfe", b"\xfe\xff")): raise ValueError("Binary file: use Hex Viewer")
                text, st["enc"] = editor_decode(data)
                st["lines"], st["eol"], st["final"] = editor_split(text)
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
            gutter = len(str(len(lines))) + 2; visible = max(1, h - 6); text_w = max(1, w - gutter - 3)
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
            info = f"{st['fmt'].upper()} | {enc_label} | {eol_label} | Ln {cy + 1}/{len(lines)}  Col {cx_disp + 1}"
            safe_add(win, h - 4, 2, info[:max(10, w - 4)], 3)
            if st["msg"][0]: safe_add(win, h - 3, 2, st["msg"][0][:max(10, w - 4)], st["msg"][1])
            safe_add(win, h - 2, 2, "ESC menu | F2 / ^S save | F3 save as | ^Q close | arrows, Home, End, PgUp, PgDn move"[:max(10, w - 4)], 5)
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
        ("⊕", "vt> Find", find_app),
        ("⌘", "Shell", shell_app),
        ("▶", "Applications", apps_app),
    ]),
    ("FILES", [
        ("▤", "File Manager", file_manager),
        ("⌕", "File Search", file_search),
        ("✎", "Text Editor", text_editor_app),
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


def main(stdscr):
    global theme_name

    curses.curs_set(0)
    curses.noecho()
    curses.cbreak()
    stdscr.keypad(True)
    stdscr.timeout(-1)

    init_colors()
    boot_sequence(stdscr)     # logo (1 s) + loading bar; also loads the settings
    lock_screen(stdscr)       # password if one is set

    selected = 0
    menu_scroll = 0
    cpu_history=[]
    if psutil: psutil.cpu_percent(interval=None)

    while True:
        stdscr.erase()
        h, w = stdscr.getmaxyx()

        if h < 28 or w < 70:
            center(stdscr, 2, "VTOS needs at least 70x28 terminal size", 6)
            center(stdscr, 4, "Resize your terminal and press any key", 5)
            stdscr.refresh()
            stdscr.getch()
            continue

        # Top bar appears only on the home screen (not inside launched applications).
        safe_add(stdscr, 0, 2, f" Vibecoded Terminal Operating System | Version {VERSION} ", accent())
        draw_top_datetime(stdscr, w, speed_text=format_speed(net_speed()), wifi="ETHERNET" if ethernet_connected() else wifi_text(wifi_level()))

        try:
            stdscr.hline(1, 1, curses.ACS_HLINE, w - 2)
        except curses.error:
            pass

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

        if menu_scroll > 0:
            safe_add(stdscr, 3, menu_width - 3, "▲", accent())
        if menu_scroll + visible_rows < len(MENU_ROWS):
            safe_add(stdscr, 4 + visible_rows, menu_width - 3, "▼", accent())

        try:
            stdscr.vline(2, menu_width, curses.ACS_VLINE, h - 4)
        except curses.error:
            pass

        # Right information panel
        panel_x = menu_width + 3

        safe_add(stdscr, 2, panel_x, "SYSTEM OVERVIEW", accent())

        overview = [f"USER      {os.getenv('USER', 'user')}",
                    f"HOST      {platform.node()}",
                    f"OS        {platform.system()}",
                    f"RELEASE   {platform.release()}",
                    f"PYTHON    {platform.python_version()}"]
        for i, line in enumerate(overview):
            safe_add(stdscr, 4 + i, panel_x, line, 1)

        # Big clock under the date/time (right side); hidden if it would overlap the overview text.
        clock_x = w - CLOCK_WIDTH - 2
        if clock_x >= panel_x + max(len(line) for line in overview) + 2:
            draw_big_clock(stdscr, 2, clock_x)

        # Quick Status rows are separated by one blank line when the terminal is tall enough.
        step = 2 if h >= 32 else 1
        qy = 10 + step

        safe_add(stdscr, 10, panel_x, "QUICK STATUS", accent())

        if psutil:
            cpu_now = psutil.cpu_percent(interval=None)
            cpu_history.append(cpu_now); cpu_history=cpu_history[-5:]
            cpu = sum(cpu_history)/len(cpu_history)
            mem = psutil.virtual_memory().percent

            safe_add(stdscr, qy, panel_x,
                     f"CPU   {bar(cpu, 100, 16)} {cpu:5.1f}%", 4)
            qy += step
            safe_add(stdscr, qy, panel_x,
                     f"RAM   {bar(mem, 100, 16)} {mem:5.1f}%", 3)
            qy += step

            try:
                battery=psutil.sensors_battery()
            except Exception:
                battery=None
            if battery:
                batt_pct=max(0,min(100,float(battery.percent)))
                batt_color=4 if batt_pct>50 else (5 if batt_pct>=20 else 6)
                plug=" AC" if battery.power_plugged else ""
                if battery_charging(battery): batt_color=8   # charging: BAT, bar and "NN% AC" are all blue
                bar_text=bar(batt_pct,100,16)
                safe_add(stdscr, qy, panel_x, "BAT   ", batt_color)
                safe_add(stdscr, qy, panel_x + 6, bar_text, batt_color)
                safe_add(stdscr, qy, panel_x + 6 + len(bar_text), f" {batt_pct:4.0f}%{plug}", batt_color)
            else:
                safe_add(stdscr, qy, panel_x, "BAT", 6)         # no battery: BAT in red
                safe_add(stdscr, qy, panel_x + 6, "no data", 6)
            qy += step

            try:
                disk=shutil.disk_usage('/')
                used_pct=disk.used/disk.total*100 if disk.total else 0
                safe_add(stdscr, qy, panel_x,
                         f"DISK  {bar(used_pct,100,16)} {used_pct:4.0f}%", 5)
                qy += step
            except Exception:
                pass

            try:
                uptime_s=max(0,int(time.time()-psutil.boot_time()))
                up_d, rem=divmod(uptime_s,86400)
                up_h, up_m=divmod(rem//60,60)
                uptime_text=(f"{up_d}d {up_h}h {up_m}m" if up_d else f"{up_h}h {up_m}m")
                safe_add(stdscr, qy, panel_x, f"UPTIME  {uptime_text}", 1)
                qy += step
                safe_add(stdscr, qy, panel_x, f"PROCESSES {len(psutil.pids())}", 1)
                qy += step
            except Exception:
                pass

        # Last line of Quick Status: selected theme, shown in its own color.
        safe_add(stdscr, qy, panel_x, "THEME   ", 1)
        safe_add(stdscr, qy, panel_x + 8, theme_name, accent())
        qy += step

        # SHORTCUTS: one blank line between the title and the list.
        safe_add(stdscr, qy, panel_x, "SHORTCUTS", accent())
        safe_add(stdscr, qy + 2, panel_x, "↑ ↓ / J K   Navigate", 1)
        safe_add(stdscr, qy + 3, panel_x, "ENTER       Launch", 1)
        safe_add(stdscr, qy + 4, panel_x, "POWER       Shutdown", 1)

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

            result = app(stdscr)

            if result == "exit":
                shutdown_screen(stdscr)
                return
            elif result == "exit_system":
                return
            elif result == "lock":
                lock_screen(stdscr)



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