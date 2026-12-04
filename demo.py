#!/usr/bin/env python3
"""
NCZ Games Launcher - sign-in + installer.

Flow
  * Already signed in (and the launcher is installed)  -> main.py starts straight away, no window. Before that a silent
                check compares the repo's assets/ folder with the local one; only if files are new or changed does the
                "Downloading Launcher..." screen appear, and it downloads just those files.
  * Sign in  -> Firebase email/password login. An account that already has a profile in the database passes.
                An account with no profile yet (a new one) goes through the Discord check first.
  * Create Account -> the same Discord check runs BEFORE the account is created.
  * New accounts (any way of making one) need an invite code or a preapproved email: see approve_account().
  * Discord check -> pypresence reads which Discord user is logged in locally and compares the id with
                BANNED_DISCORD_IDS. Banned: message, webhook alert, closes after 3 s, no sign-in on later starts.
  * Signed in -> downloads main.py, overlay.py, controller_input.py, controller_bridge.py, ncz_gm.py and assets/ from
                NCZ file hosting into this folder ("Downloading Launcher..."), then starts main.py.

The session is saved in the same account.json the launcher itself uses, so main.py opens already signed in.

Needs:  pip install PyQt6 pypresence
"""
import sys
import os
import json
import re
import math
import time
import random
import struct
import base64
import shutil
import hashlib
import threading
import subprocess
import urllib.request
import urllib.parse
import urllib.error
import secrets
import webbrowser
import http.server

from PyQt6.QtCore import (Qt, QTimer, QThread, pyqtSignal, QRectF, QPointF, QEasingCurve, QVariantAnimation,
                          QBuffer, QIODevice)
from PyQt6.QtGui import (QPixmap, QPainter, QPainterPath, QColor, QFont, QFontDatabase, QFontMetricsF, QIcon,
                         QLinearGradient, QRadialGradient, QBrush, QPen, QCursor, QTextOption, QImage)
from PyQt6.QtWidgets import (QApplication, QWidget, QLabel, QLineEdit, QPushButton, QGraphicsOpacityEffect,
                             QMessageBox, QInputDialog)

# ------------------------------------------------------------------------------------------------ config
FIREBASE_API_KEY = "AIzaSyBEphV3IipXeUUIpgP6XYrtPG3RrZ-wPt4"
FIREBASE_DB_URL = "https://ncz-games-launcher-default-rtdb.europe-west1.firebasedatabase.app"
FIREBASE_AUTH_URL = "https://identitytoolkit.googleapis.com/v1/accounts:{action}?key={key}"

DISCORD_APP_ID = "1228748652974047362"
WEBHOOK_URL = "https://discord.com/api/webhooks/1562599588156670082/hYlxVzsGVSshE5FHXweqFCWvfX2DcQyi2_FeaoiNCVeYBYcbCym0KexRf9WPVjLpvyNT"

BANNED_DISCORD_IDS = {
    "673274617313493053",
    "1005498911147962429",
    "1427328150794272821",
    "760154674493521950",
    "889916878292668548",
}

# New accounts can only be created while the Discord desktop app is open (otherwise closing Discord would
# skip the check). Set to False to let people without Discord through instead.
REQUIRE_DISCORD_FOR_NEW_ACCOUNTS = True
# Write users/<uid>/profile for new accounts (same node the launcher's own cloud_save_profile uses), so the
# next login counts as "already in the database".
WRITE_PROFILE_FOR_NEW_ACCOUNTS = True
BAN_CLOSE_DELAY_MS = 16
VERSION_TEXT = "v13.4.0"
HANDLE_TEXT = "@jsmm33"

# What gets downloaded after signing in
NCZ_HOST = "https://ncz-file-hosting.pages.dev"       # NCZ file hosting (replaces the old GitHub repo, same folder layout)
NCZ_REPO = "ncz-launcher"
NCZ_KEY = "cc804fcd25417d26275c2ba7"
# TEMPORARY SWITCH: until 02:00 in Alexandria (UTC+2) on 1 Dec 2026 = 00:00 UTC the launcher is downloaded from this GitHub
# repo; after that it goes back to NCZ file hosting by itself.
GITHUB_REPO = "justmm33/FNaNCZ-AE-Releases"
GITHUB_UNTIL = 1796083200          # 2026-12-01 00:00:00 UTC
LAUNCHER_FILES = ("main.py", "overlay.py", "controller_input.py", "controller_bridge.py","fan_games.csv","gamejolt_scraper.py")
# Also downloaded (the `ncz-gm` command line), but the sign-in never fails if the repo doesn't have it. When it is
# missing locally it is fetched on every start, even with Automatic Updates off.
OPTIONAL_FILES = ("ncz_gm.py",
                  # Rust speed-ups for main.py (Windows .pyd / Linux .so). main.py works without them (Python fallback).
                  "ncz_fast.pyd", "ncz_fast.abi3.so")
ASSETS_PREFIX = "assets/"
KEEP_LOCAL_ASSETS = ("assets/overlay_hook.dll",)     # never overwritten when it already exists (locally built)
MANIFEST_NAME = ".ncz_manifest.json"      # path -> upload stamp of the copy on this PC (the host has no git sha)
INSTALLED_MARKER = ".ncz_launcher_installed"
# Files that belong to the optional "NCZ Big Picture Utilities" download. When one of them is about to be downloaded
# (and is not on the PC yet), the user is asked first.
BIGPICTURE_FILES = ("ncz_bigpicture_startup.gif", "ncz_bigpicture_startup.wav")
BIGPICTURE_TEXT = "NCZ Big Picture Utilities (15 MB)"
BIGPICTURE_DECLINED_FLAG = "ncz_bigpicture_declined"      # in settings_dir(): the user said No, so don't ask on every start

# Social sign-in (Google / Microsoft / GitHub). Each one opens the system browser, comes back to a temporary
# http://localhost:<port> address, and the result is exchanged for a Firebase account (accounts:signInWithIdp).
# A provider whose client id is empty shows "isn't set up yet" when its button is clicked.
OAUTH_GOOGLE_CLIENT_ID = "1079377453347-1d2p5acjk73nc0ju45eo14sv2pr4shkr.apps.googleusercontent.com"
OAUTH_GOOGLE_CLIENT_SECRET = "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"     # Google "Desktop app" clients still send one; for installed apps it isn't confidential
OAUTH_MICROSOFT_CLIENT_ID = "3d6c4cae-0a1b-4f2f-9886-78ccdb6c2492"      # Entra app registration, platform "Mobile and desktop", redirect http://localhost
OAUTH_MICROSOFT_TENANT = "consumers"
OAUTH_GITHUB_CLIENT_ID = "Ov23li5aW7haTC7gA6Y5"
OAUTH_GITHUB_CLIENT_SECRET = "5107fd92abb41b040f1dc894e446252dc414ac3f"     # GitHub's code exchange needs it
OAUTH_TIMEOUT_S = 180               # how long to wait for the browser to finish

# Discord sign-in. Firebase has no Discord provider, so the Discord token is sent to a small function you host
# (discord_auth/index.js) that checks it with Discord and answers with a Firebase custom token.
DISCORD_OAUTH_CLIENT_SECRET = "AY5wSMsZDi_TavthlAa-wNAplYub6v_W"     # Developer Portal > OAuth2 > Client Secret. Leave empty if the app is set to "Public Client"
DISCORD_REDIRECT_PORT = 53682        # Discord needs the exact redirect, so this port is fixed: add http://localhost:53682 under OAuth2 > Redirects
DISCORD_AUTH_ENDPOINT = "https://ncz-discord-auth.mm33mods.workers.dev"           # the deployed function's URL, e.g. https://europe-west1-<project>.cloudfunctions.net/discordAuth

user_email = ""      # set to the typed email when Sign in / Create Account is clicked

if getattr(sys, "frozen", False):
    INSTALL_DIR = os.path.dirname(os.path.abspath(sys.executable))
else:
    INSTALL_DIR = os.path.dirname(os.path.abspath(__file__))
ASSETS_DIR = os.path.join(INSTALL_DIR, "assets")

# small copy of the app icon, used when assets/icon.png isn't there yet (first run on a fresh folder)
ICON_JPG_B64 = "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"


# ------------------------------------------------------------------------------------------------ local files
# ---- themes: the same ones main.py has (built-in themes, account themes, the user's own custom themes) ----
# main.py stores the choice in launcher.json: ui_theme_choice (new / sunset / classic / legacy), accent_color (Classic),
# ui_theme (an account theme or "custom_<id>") and custom_themes ({id: {name, layout, colors, icon, gradient}}).
# Nothing is written here; this only reads, with the same rules main.py uses to decide what is allowed.
_THEME_ADMIN_UIDS = {"XcqSn5Zvhsf1npoNl3FNG1bKpU63", "LtVp5drXTcfedfGmWGMhHSVzGiU2"}
_CT_UNLOCK_SECONDS = 8 * 3600
_CT_MAX_THEMES = 20
_CT_KEYS = ("bg", "sidebar", "panel", "text", "subtext", "accent", "button", "border")
_CT_HEX = re.compile(r"#[0-9a-fA-F]{6}")
_CT_ID = re.compile(r"[0-9a-f]{4,12}")
_CT_BASE = {
    "classic": dict(bg="#0d0d0f", sidebar="#050506", panel="#151518", text="#f2f2f4", subtext="#8d8d96", accent="#a666ff", button="#222226", border="#26262b"),
    "modern":  dict(bg="#080808", sidebar="#000000", panel="#1a1a1a", text="#ffffff", subtext="#aaaaaa", accent="#fcfcfc", button="#222222", border="#2e2e2e"),
}
# Account themes (same colours as main.py's _MM33_THEME / _OMAR_V4_THEME / _CUSTOM_THEME)
_ACCOUNT_THEMES = {
    "kablooey": dict(uids={"cXU0pEFo4uaOVRT1s0cx8VQ1jH53"}, layout="modern", icon="icon_kablooey.png",
                     pal=dict(bg="#1e2023", sidebar="#101113", panel="#2a2c30", accent="#4a6fc0")),
    "mm33": dict(uids={"XcqSn5Zvhsf1npoNl3FNG1bKpU63"}, layout="modern", icon="icon_mm33.png",
                 pal=dict(bg="#102f31", sidebar="#08191b", panel="#1b3f41", accent="#c98420")),
    "omar_v4": dict(uids={"ojTnHLIVMuNpPPfL35FQIancCdz1", "XcqSn5Zvhsf1npoNl3FNG1bKpU63"}, layout="classic", icon="icon-v4.png",
                    default_uids={"ojTnHLIVMuNpPPfL35FQIancCdz1"},
                    pal=dict(bg="#0c0a14", sidebar="#06050b", panel="#151222", accent="#8a63e8")),
}


def settings_dir():
    if sys.platform.startswith("win"):
        base = os.environ.get("LOCALAPPDATA", os.path.expanduser("~/AppData/Local"))
        return os.path.join(base, "NCZ_Games_Launcher")
    return os.path.expanduser("~/.config/NCZ_Games_Launcher")


def _read_json_file(name):
    try:
        with open(os.path.join(settings_dir(), name), encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _saved_uid():
    # read straight from account.json (load_account() is defined further down)
    return str(_read_json_file("account.json").get("uid") or "")


def _ct_lum(color):
    c = QColor(color)
    return (0.299 * c.red() + 0.587 * c.green() + 0.114 * c.blue()) / 255.0


def _ct_mix(a, b, t):
    ca, cb = QColor(a), QColor(b)
    return QColor(int(round(ca.red() + (cb.red() - ca.red()) * t)),
                  int(round(ca.green() + (cb.green() - ca.green()) * t)),
                  int(round(ca.blue() + (cb.blue() - ca.blue()) * t))).name()


def _ct_clean(ent):
    """A saved custom theme checked and completed (same as main.py), or None if it isn't usable."""
    if not isinstance(ent, dict):
        return None
    layout = ent.get("layout") if ent.get("layout") in ("classic", "modern") else "modern"
    src = ent.get("colors") if isinstance(ent.get("colors"), dict) else {}
    base = _CT_BASE[layout]
    colors = {k: (src[k].lower() if isinstance(src.get(k), str) and _CT_HEX.fullmatch(src[k]) else base[k]) for k in _CT_KEYS}
    return {"layout": layout, "colors": colors, "icon": "user" if ent.get("icon") == "user" else ""}


def _ct_unlocked(uid):
    """Custom themes unlock after 8 hours on the launcher, or by an admin override (usage.json, written by main.py)."""
    if not uid:
        return False
    if uid in _THEME_ADMIN_UIDS:
        return True
    usage = _read_json_file("usage.json")
    ov = (usage.get("override") or {}).get(uid) if isinstance(usage.get("override"), dict) else None
    if isinstance(ov, bool):
        return ov
    try:
        return int((usage.get("seconds") or {}).get(uid, 0)) >= _CT_UNLOCK_SECONDS
    except Exception:
        return False


def _resolve_theme():
    """-> dict(style, accent, key, tid, palette, layout, icon). style = new / sunset / classic / legacy (the sign-in
    window's look); palette is None for the built-in themes, else the 4 colours the window is built from."""
    d = _read_json_file("launcher.json")
    uid = _saved_uid()
    acc = d.get("accent_color")
    accent = acc if isinstance(acc, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", acc) else "#a666ff"
    choice = d.get("ui_theme_choice")
    choice = choice if choice in ("sunset", "classic", "legacy") else "new"

    customs = {}
    raw = d.get("custom_themes")
    if isinstance(raw, dict):
        for tid, ent in list(raw.items())[:_CT_MAX_THEMES]:
            c = _ct_clean(ent)
            if c and _CT_ID.fullmatch(str(tid)):
                customs["custom_" + str(tid)] = c

    chosen = d.get("ui_theme")
    if uid:                                   # an account theme made for this account becomes its default, once
        done = d.get("ui_defaults_applied")
        done = list(done) if isinstance(done, (list, tuple)) else []
        todo = [k for k, t in _ACCOUNT_THEMES.items() if uid in t.get("default_uids", ()) and k not in done]
        if todo:
            chosen = todo[-1]

    def allowed(key):
        if key in customs:
            return uid in _THEME_ADMIN_UIDS or _ct_unlocked(uid)
        t = _ACCOUNT_THEMES.get(key)
        return bool(t) and bool(uid) and (uid in _THEME_ADMIN_UIDS or uid in t["uids"])

    key = chosen if isinstance(chosen, str) and allowed(chosen) else ""
    entry = customs.get(key) or _ACCOUNT_THEMES.get(key) or {}
    layout = entry.get("layout", "")
    # same rule as main.py: a Classic-layout theme gives the Classic look; any other one only counts on the "new" style
    style = "classic" if (key and layout == "classic") else choice
    if key and style != "new" and layout != "classic":
        key, entry = "", {}
    pal = None
    if key:
        pal = dict(entry["colors"]) if key in customs else dict(entry["pal"])
    return dict(style=style, accent=accent, key=key, tid=key[7:] if key in customs else "", palette=pal,
                layout=layout, icon=entry.get("icon", ""), custom=key in customs)


_THEME_STATE = _resolve_theme()
THEME_NAME = _THEME_STATE["style"]
_THEME_ACCENT = _THEME_STATE["accent"]


def _theme_from_palette(pal, layout):
    """Sign-in window colours from a theme's own colours: its sidebar/background at the top, fading into its accent
    at the bottom. A light theme still gets a dark window (the text on it is white)."""
    acc = QColor(pal["accent"])
    base = pal["bg"] if _ct_lum(pal["bg"]) < 0.5 else "#0d0d0f"
    top = pal.get("sidebar") if _ct_lum(pal.get("sidebar", "#000000")) < 0.5 else "#000000"
    stops = [(0.0, top), (0.45, base), (0.70, _ct_mix(base, acc, 0.22)), (0.88, _ct_mix(base, acc, 0.42)),
             (1.0, _ct_mix(base, acc, 0.62))]
    r, g, b = acc.red(), acc.green(), acc.blue()
    flat = layout == "classic"
    return dict(bg=[(p, QColor(c).getRgb()[:3]) for p, c in stops],
                mist=(r, g, b), halo=(r, g, b),
                btn=(acc, acc) if flat else (acc.lighter(112), acc.darker(118)),
                btn_text=QColor(20, 20, 20) if _ct_lum(acc) > 0.6 else QColor(255, 255, 255),
                bar0=acc.darker(125), bar1=acc.lighter(120), glow=(r, g, b))


def _make_theme(name, accent_hex):
    """Colours of the sign-in / download window for each built-in launcher theme."""
    if name == "sunset":
        acc = QColor("#ff7a2f")
        return dict(bg=[(0.0, (15, 8, 38)), (0.45, (26, 13, 60)), (0.70, (54, 22, 92)), (0.88, (96, 38, 120)), (1.0, (140, 58, 130))],
                    mist=(190, 120, 255), halo=(255, 140, 70), btn=(QColor("#ff8f45"), QColor("#f0501e")), btn_text=QColor(255, 255, 255),
                    bar0=QColor("#ff8f45"), bar1=QColor("#f0501e"), glow=(255, 122, 47))
    if name == "legacy":
        acc = QColor("#12e87c")
        return dict(bg=[(0.0, (0, 0, 0)), (0.45, (10, 16, 13)), (0.70, (18, 40, 30)), (0.88, (24, 92, 62)), (1.0, (30, 140, 92))],
                    mist=(120, 255, 190), halo=(60, 240, 150), btn=(acc, acc), btn_text=QColor(255, 255, 255),
                    bar0=QColor("#0cc466"), bar1=QColor("#3cf296"), glow=(18, 232, 124))
    if name == "classic":
        acc = QColor(accent_hex)
        r, g, b = acc.red(), acc.green(), acc.blue()
        dark = lambda f: (int(r * f), int(g * f), int(b * f))
        return dict(bg=[(0.0, (0, 0, 0)), (0.45, (13, 13, 15)), (0.70, dark(0.28)), (0.88, dark(0.55)), (1.0, dark(0.82))],
                    mist=(r, g, b), halo=(r, g, b), btn=(acc, acc), btn_text=QColor(255, 255, 255),
                    bar0=acc.darker(125), bar1=acc.lighter(120), glow=(r, g, b))
    return dict(bg=[(0.0, (0, 0, 0)), (0.45, (8, 8, 8)), (0.70, (40, 40, 40)), (0.88, (95, 95, 95)), (1.0, (138, 138, 138))],
                mist=(255, 255, 255), halo=(255, 255, 255), btn=(QColor(255, 255, 255), QColor(255, 255, 255)), btn_text=QColor(28, 28, 28),
                bar0=QColor(120, 120, 120), bar1=QColor(255, 255, 255), glow=(255, 255, 255))


if _THEME_STATE["palette"]:
    THEME = _theme_from_palette(_THEME_STATE["palette"], _THEME_STATE["layout"])
else:
    THEME = _make_theme(THEME_NAME, _THEME_ACCENT)

def _hue_shift_icon(src, hue, sat_scale, size=512):
    """Icon with the N and the glow moved to `hue`; white outline, stars and black sky stay."""
    img = QImage(src)
    if img.isNull():
        return None
    if max(img.width(), img.height()) > size:
        img = img.scaled(size, size, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
    img = img.convertToFormat(QImage.Format.Format_ARGB32)
    for y in range(img.height()):
        for x in range(img.width()):
            c = img.pixelColor(x, y)
            if c.alpha() and not (c.saturationF() < 0.22 and c.valueF() > 0.82):
                c.setHsvF(hue, min(1.0, c.saturationF() * sat_scale), c.valueF(), c.alphaF())
                img.setPixelColor(x, y, c)
    return img

def _theme_key_icon():
    """Icon of an account theme (assets/ or the settings folder) or of a custom theme: the icon the user picked, or the
    Classic icon recoloured to the theme's accent (same recipe and file name main.py uses, so they share the file)."""
    st = _THEME_STATE
    if not st["custom"]:
        for d in (ASSETS_DIR, settings_dir()):
            f = os.path.join(d, st["icon"])
            if st["icon"] and os.path.isfile(f):
                return f
        return ""
    tid, accent = st["tid"], QColor(st["palette"]["accent"]).name().lower()
    user = os.path.join(settings_dir(), f"icon_custom_{tid}_user.png")
    if st["icon"] == "user" and os.path.isfile(user):
        return user
    if accent == "#a666ff":
        f = os.path.join(ASSETS_DIR, "icon-cl.png")
        return f if os.path.isfile(f) else ""
    path = os.path.join(settings_dir(), f"icon_custom_{tid}_{accent[1:]}.png")
    if os.path.isfile(path):
        return path
    orig = next((os.path.join(ASSETS_DIR, c) for c in ("icon-cl.png", "icon_default.png", "icon.png")
                 if os.path.isfile(os.path.join(ASSETS_DIR, c))), "")
    if not orig:
        return ""
    c = QColor(accent)
    img = _hue_shift_icon(orig, max(0.0, c.hueF()), c.saturationF() / 0.6)
    os.makedirs(settings_dir(), exist_ok=True)
    return path if img is not None and img.save(path, "PNG") else ""


def theme_icon_path():
    """The icon of the active theme (same files the launcher uses). '' if none is available yet."""
    try:
        if _THEME_STATE["key"]:
            p = _theme_key_icon()
            if p:
                return p
            if _THEME_STATE["layout"] == "classic":
                f = os.path.join(ASSETS_DIR, "icon-cl.png")
                return f if os.path.isfile(f) else ""
            return ""
        if THEME_NAME == "sunset":
            f = os.path.join(ASSETS_DIR, "icon-ss.png")
            return f if os.path.isfile(f) else ""
        if THEME_NAME == "classic":
            custom = os.path.join(settings_dir(), "icon_accent.png")      # made by the launcher when the accent was changed
            if os.path.isfile(custom):
                return custom
            f = os.path.join(ASSETS_DIR, "icon-cl.png")
            return f if os.path.isfile(f) else ""
        if THEME_NAME == "legacy":
            src = os.path.join(ASSETS_DIR, "icon-cl.png")
            if not os.path.isfile(src):
                return ""
            dest = os.path.join(settings_dir(), f"icon_legacy_v3_{os.path.getsize(src)}.png")
            if not os.path.isfile(dest):                                   # the launcher makes it too; same recipe
                img = _hue_shift_icon(src, QColor("#12e87c").hueF(), 1.3)
                if img is None:
                    return ""
                os.makedirs(settings_dir(), exist_ok=True)
                img.save(dest, "PNG")
            return dest
    except Exception:
        pass
    return ""

def ban_flag_path():
    return os.path.join(settings_dir(), "launcher_ban.json")


def is_flagged_banned():
    return os.path.exists(ban_flag_path())


def write_ban_flag(discord_id):
    try:
        os.makedirs(settings_dir(), exist_ok=True)
        with open(ban_flag_path(), "w", encoding="utf-8") as f:
            json.dump({"banned": True, "discord_id": str(discord_id)}, f)
    except OSError:
        pass


def account_path():
    # the same file main.py reads (get_account_path), so the launcher starts signed in
    return os.path.join(settings_dir(), "account.json")


def load_account():
    try:
        with open(account_path(), encoding="utf-8") as f:
            acct = json.load(f)
        if isinstance(acct, dict) and acct.get("refresh_token") and acct.get("uid"):
            return acct
    except Exception:
        pass
    return None


def _signin_marker():
    return os.path.join(settings_dir(), "signed_in_version")


def enforce_resignin():
    """After an update (VERSION_TEXT changed) everyone has to sign in again once: the saved session is removed when it
    was made on another version. save_account() writes the marker for the current version."""
    try:
        with open(_signin_marker(), encoding="utf-8") as f:
            ok = f.read().strip() == VERSION_TEXT
    except Exception:
        ok = False
    if not ok:
        try:
            os.remove(account_path())
        except OSError:
            pass


def save_account(acct):
    try:
        os.makedirs(settings_dir(), exist_ok=True)
        with open(_signin_marker(), "w", encoding="utf-8") as f:
            f.write(VERSION_TEXT)
    except OSError:
        pass
    path = account_path()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        json.dump(acct, f)
    try:
        os.chmod(path, 0o600)
    except Exception:
        pass


def install_complete():
    return (os.path.isfile(os.path.join(INSTALL_DIR, INSTALLED_MARKER))
            and os.path.isfile(os.path.join(INSTALL_DIR, "main.py")))


def launch_launcher():
    main_py = os.path.join(INSTALL_DIR, "main.py")
    exe = sys.executable
    win = sys.platform.startswith("win")
    if getattr(sys, "frozen", False):                       # packaged demo: there's no python in sys.executable
        exe = shutil.which("pythonw" if win else "python3") or shutil.which("python") or exe
    elif win:
        pythonw = os.path.join(os.path.dirname(exe), "pythonw.exe")
        if os.path.exists(pythonw):
            exe = pythonw                                    # no console window
    kw = {}
    if win:
        kw["creationflags"] = 0x00000008 | 0x00000200        # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
    else:
        kw["start_new_session"] = True
    subprocess.Popen([exe, main_py], cwd=INSTALL_DIR, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                     stderr=subprocess.DEVNULL, close_fds=True, **kw)


# ------------------------------------------------------------------------------------------------ Firebase
class CloudError(Exception):
    pass


CLOUD_ERRORS = {
    "EMAIL_EXISTS": "An account with this email already exists. Try signing in instead.",
    "INVALID_LOGIN_CREDENTIALS": "Wrong email or password.",
    "INVALID_PASSWORD": "Wrong email or password.",
    "EMAIL_NOT_FOUND": "Wrong email or password.",
    "INVALID_EMAIL": "That doesn't look like a valid email address.",
    "WEAK_PASSWORD": "Password must be at least 6 characters.",
    "TOO_MANY_ATTEMPTS_TRY_LATER": "Too many attempts. Please wait a bit and try again.",
    "USER_DISABLED": "This account has been disabled.",
    "OPERATION_NOT_ALLOWED": "That sign-in method isn't enabled for this cloud project.",
    "INVALID_IDP_RESPONSE": "The sign-in provider's answer was rejected. Check the provider settings in Firebase.",
    "FEDERATED_USER_ID_ALREADY_LINKED": "That account is already linked to a different user.",
    "discord_rejected": "Discord didn't accept that sign-in. Please try again.",
    "wrong_app": "Discord didn't accept that sign-in. Please try again.",
    "discord_failed": "Couldn't reach Discord. Please try again in a moment.",
    "Permission denied": "The cloud refused the request (check the database rules).",
}


def _http_json(url, method="GET", payload=None, timeout=20):
    headers = {"User-Agent": "NCZ-Games-Launcher"}
    data = None
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    try:
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as e:
        raw = ""
        try:
            raw = e.read().decode("utf-8", errors="replace")
        except Exception:
            pass
        try:
            err = json.loads(raw).get("error")
            message = err.get("message", "") if isinstance(err, dict) else str(err or "")
        except Exception:
            message = raw[:120]
        code = message.split(" : ")[0].strip()
        if code in CLOUD_ERRORS:
            raise CloudError(CLOUD_ERRORS[code])
        if e.code in (401, 403):
            raise CloudError(CLOUD_ERRORS["Permission denied"])
        raise CloudError(f"Cloud error: {code or 'HTTP ' + str(e.code)}")
    except (urllib.error.URLError, OSError):
        raise CloudError("Couldn't reach the cloud. Check your internet connection.")
    if not body.strip():
        return None
    return json.loads(body)


def fb_auth(email, password, create):
    """-> {"uid", "token", "account"}; "account" is what gets saved to account.json once the user is let through."""
    res = _http_json(
        FIREBASE_AUTH_URL.format(action="signUp" if create else "signInWithPassword",
                                 key=urllib.parse.quote(FIREBASE_API_KEY, safe="")),
        "POST", {"email": email, "password": password, "returnSecureToken": True})
    return {"uid": res["localId"], "token": res["idToken"],
            "account": {"email": res.get("email", email), "uid": res["localId"],
                        "refresh_token": res["refreshToken"]}}


def fb_send_reset(email):
    try:
        _http_json(FIREBASE_AUTH_URL.format(action="sendOobCode", key=urllib.parse.quote(FIREBASE_API_KEY, safe="")),
                   "POST", {"requestType": "PASSWORD_RESET", "email": email})
    except CloudError as e:
        if "Wrong email" not in str(e):      # EMAIL_NOT_FOUND maps to that text: don't reveal whether it exists
            raise


def _profile_url(uid, token):
    base = FIREBASE_DB_URL.rstrip("/")
    return f"{base}/users/{urllib.parse.quote(uid, safe='')}/profile.json?auth={urllib.parse.quote(token, safe='')}"


def db_profile_exists(uid, token):
    """True when the account already has a profile node in the Realtime Database."""
    return _http_json(_profile_url(uid, token)) is not None


def db_create_profile(uid, token, username=None, photo_png=None):
    payload = {"updated": {".sv": "timestamp"}}
    if username:
        payload["username"] = username                              # same fields main.py's cloud_save_profile writes
    if photo_png:
        payload["photo"] = base64.b64encode(photo_png).decode("ascii")
    _http_json(_profile_url(uid, token), "PATCH", payload)


def _db_put(path, value, token):
    base = FIREBASE_DB_URL.rstrip("/")
    return _http_json(f"{base}/{path}.json?auth={urllib.parse.quote(token, safe='')}", "PUT", value)


def _denied(e):
    return str(e) == CLOUD_ERRORS["Permission denied"]


def approve_account(uid, token, code=""):
    """Sets approved_users/<uid> = true. The database rules only allow that when the account's email is in
    approved_emails, or after the account claimed an invite code (invites/<code>/claimedBy + invite_claims/<uid>).
    -> True when approved, False when not preapproved and the code is missing/invalid/already used."""
    u = urllib.parse.quote(uid, safe="")
    try:
        _db_put(f"approved_users/{u}", True, token)           # preapproved email: no code needed
        return True
    except CloudError as e:
        if not _denied(e):
            raise                                              # offline etc: not the same as "not approved"
    code = (code or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", code):
        return False
    try:
        _db_put(f"invites/{code}/claimedBy", uid, token)
        _db_put(f"invite_claims/{u}", code, token)
        _db_put(f"approved_users/{u}", True, token)
        return True
    except CloudError as e:
        if not _denied(e):
            raise
        return False


def invite_status(code):
    """Checks an invite code BEFORE any account exists. Reads only invites/<code>/createdBy (the code exists) and
    invites/<code>/claimedBy (already used), both without logging in; the database rules must allow those two reads.
    -> "ok" | "used" | "invalid" | "unknown" (the rules don't allow those reads, so it can't verify)."""
    if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", code or ""):
        return "invalid"
    base = FIREBASE_DB_URL.rstrip("/")
    q = urllib.parse.quote(code, safe="")
    try:
        created = _http_json(f"{base}/invites/{q}/createdBy.json")
        claimed = _http_json(f"{base}/invites/{q}/claimedBy.json")
    except CloudError as e:
        if _denied(e):
            return "unknown"
        raise
    if created is None:
        return "invalid"
    if claimed:
        return "used"
    return "ok"


def fb_delete_account(token):
    """Removes a just-created account again (used when its invite code couldn't be claimed)."""
    _http_json(FIREBASE_AUTH_URL.format(action="delete", key=urllib.parse.quote(FIREBASE_API_KEY, safe="")),
               "POST", {"idToken": token})


def discord_profile_name(name):
    """Discord username -> a username main.py accepts (3-20 characters: letters, numbers, _ . -)."""
    name = re.sub(r"[^A-Za-z0-9_.-]", "_", str(name or ""))[:20]
    return name if len(name) >= 3 else ""


def discord_avatar_png(url):
    """Discord profile picture -> 128x128 square PNG bytes, prepared like main.py's prepare_avatar_png. None on any problem."""
    try:
        if not str(url).startswith("https://cdn.discordapp.com/avatars/"):
            return None
        req = urllib.request.Request(url, headers={"User-Agent": "NCZ-Games-Launcher"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            raw = resp.read(2_000_000)
        img = QImage()
        if not img.loadFromData(raw):
            return None
        side = min(img.width(), img.height())
        img = img.copy((img.width() - side) // 2, (img.height() - side) // 2, side, side)
        img = img.scaled(128, 128, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
        buf = QBuffer()
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        img.save(buf, "PNG")
        return bytes(buf.data())
    except Exception:
        return None


# ------------------------------------------------------------------------------------------------ social sign-in
_oauth_cancel = threading.Event()      # set when the window closes so a waiting browser sign-in stops

_DONE_PAGE = (b"<!doctype html><meta charset=utf-8><title>NCZ Games Launcher</title>"
              b"<body style=\"margin:0;height:100vh;display:grid;place-items:center;background:#0b0d14;color:#fff;"
              b"font-family:system-ui,Segoe UI,sans-serif\"><div style=\"text-align:center\">"
              b"<h2>You're signed in</h2><p style=\"color:#aaa\">You can close this tab and go back to the launcher.</p>"
              b"</div></body>")


def _provider_cfg(name):
    tenant = OAUTH_MICROSOFT_TENANT or "common"
    return {
        "google": {"label": "Google", "firebase_id": "google.com", "client_id": OAUTH_GOOGLE_CLIENT_ID,
                   "client_secret": OAUTH_GOOGLE_CLIENT_SECRET, "pkce": True,
                   "auth_url": "https://accounts.google.com/o/oauth2/v2/auth",
                   "token_url": "https://oauth2.googleapis.com/token",
                   "scope": "openid email profile", "extra": {"prompt": "select_account"}},
        "microsoft": {"label": "Microsoft", "firebase_id": "microsoft.com", "client_id": OAUTH_MICROSOFT_CLIENT_ID,
                      "client_secret": "", "pkce": True,
                      "auth_url": f"https://login.microsoftonline.com/{tenant}/oauth2/v2.0/authorize",
                      "token_url": f"https://login.microsoftonline.com/{tenant}/oauth2/v2.0/token",
                      "scope": "openid email profile User.Read", "extra": {"prompt": "select_account"}},
        "discord": {"label": "Discord", "firebase_id": "", "client_id": DISCORD_APP_ID,
                    "client_secret": DISCORD_OAUTH_CLIENT_SECRET, "pkce": True, "port": DISCORD_REDIRECT_PORT,
                    "auth_url": "https://discord.com/oauth2/authorize",
                    "token_url": "https://discord.com/api/oauth2/token",
                    "scope": "identify email", "extra": {"prompt": "consent"}},
        "github": {"label": "GitHub", "firebase_id": "github.com", "client_id": OAUTH_GITHUB_CLIENT_ID,
                   "client_secret": OAUTH_GITHUB_CLIENT_SECRET, "pkce": False,
                   "auth_url": "https://github.com/login/oauth/authorize",
                   "token_url": "https://github.com/login/oauth/access_token",
                   "scope": "read:user user:email", "extra": {}},
    }[name]


class _CallbackServer:
    """One-shot local web server that catches the browser's redirect (?code=...&state=...)."""

    def __init__(self, state, port=0):
        self.state = state
        self.result = None
        outer = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                q = {k: v[0] for k, v in urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query).items()}
                if ("code" not in q and "error" not in q) or q.get("state") != outer.state:
                    self.send_response(404)                       # favicon requests, stray hits, wrong state
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
                outer.result = q
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(_DONE_PAGE)))
                self.end_headers()
                self.wfile.write(_DONE_PAGE)

            def log_message(self, *a):
                pass

        try:
            self.httpd = http.server.HTTPServer(("127.0.0.1", port), Handler)
        except OSError:
            raise CloudError(f"Port {port} is in use. Close the program using it and try again.")
        self.httpd.timeout = 0.5
        self.port = self.httpd.server_address[1]

    def wait(self, timeout, cancel):
        end = time.monotonic() + timeout
        while self.result is None:
            if cancel.is_set():
                raise CloudError("Sign-in cancelled.")
            if time.monotonic() > end:
                raise CloudError("Sign-in timed out. Please try again.")
            self.httpd.handle_request()
        return self.result

    def close(self):
        try:
            self.httpd.server_close()
        except Exception:
            pass


def _http_form(url, fields, timeout=20):
    req = urllib.request.Request(url, data=urllib.parse.urlencode(fields).encode("utf-8"), method="POST",
                                 headers={"User-Agent": "NCZ-Games-Launcher", "Accept": "application/json",
                                          "Content-Type": "application/x-www-form-urlencoded"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as e:                  # providers put the reason in the body of a 4xx
        try:
            body = e.read().decode("utf-8", errors="replace")
        except Exception:
            body = ""
    except (urllib.error.URLError, OSError):
        raise CloudError("Couldn't reach the sign-in provider. Check your internet connection.")
    try:
        return json.loads(body)
    except ValueError:
        raise CloudError("The sign-in provider sent an unexpected reply.")


def oauth_tokens(name, cancel):
    """Browser sign-in with the provider -> {"id_token"?, "access_token"?}."""
    cfg = _provider_cfg(name)
    label = cfg["label"]
    if not cfg["client_id"]:
        raise CloudError(f"{label} sign-in isn't set up yet.")
    state = secrets.token_urlsafe(24)
    verifier = secrets.token_urlsafe(64)
    server = _CallbackServer(state, cfg.get("port", 0))
    try:
        redirect = f"http://localhost:{server.port}"
        params = {"client_id": cfg["client_id"], "redirect_uri": redirect, "response_type": "code",
                  "scope": cfg["scope"], "state": state, **cfg["extra"]}
        if cfg["pkce"]:
            params["code_challenge"] = base64.urlsafe_b64encode(
                hashlib.sha256(verifier.encode("ascii")).digest()).rstrip(b"=").decode("ascii")
            params["code_challenge_method"] = "S256"
        if not webbrowser.open(cfg["auth_url"] + "?" + urllib.parse.urlencode(params)):
            raise CloudError("Couldn't open your web browser.")
        result = server.wait(OAUTH_TIMEOUT_S, cancel)
    finally:
        server.close()
    if "error" in result:
        if result["error"] == "access_denied":
            raise CloudError("Sign-in was cancelled.")
        raise CloudError(f"{label} sign-in failed: {result.get('error_description') or result['error']}")
    fields = {"client_id": cfg["client_id"], "code": result["code"], "redirect_uri": redirect}
    if name != "github":
        fields["grant_type"] = "authorization_code"
    if cfg["client_secret"]:
        fields["client_secret"] = cfg["client_secret"]
    if cfg["pkce"]:
        fields["code_verifier"] = verifier
    tok = _http_form(cfg["token_url"], fields)
    if tok.get("error") or not (tok.get("id_token") or tok.get("access_token")):
        raise CloudError(f"{label} sign-in failed: {tok.get('error_description') or tok.get('error') or 'no token returned'}")
    return tok


def _idp_request(provider_id, pairs):
    res = _http_json(
        FIREBASE_AUTH_URL.format(action="signInWithIdp", key=urllib.parse.quote(FIREBASE_API_KEY, safe="")),
        "POST", {"postBody": urllib.parse.urlencode({"providerId": provider_id, **pairs}),
                 "requestUri": "http://localhost", "returnSecureToken": True, "returnIdpCredential": True})
    if not res or not res.get("idToken"):
        raise CloudError("An account with this email already exists with a different sign-in method. "
                         "Sign in the way you did before.")
    return res


def fb_sign_in_idp(provider_id, tokens):
    """Provider token -> Firebase account. Same return shape as fb_auth."""
    if provider_id == "microsoft.com":          # Firebase accepts either; try the access token first, then the id token
        combos = (("access_token",), ("id_token",))
    else:
        combos = (("id_token", "access_token"),)
    res, last = None, None
    for keys in combos:
        pairs = {k: tokens[k] for k in keys if tokens.get(k)}
        if not pairs:
            continue
        try:
            res = _idp_request(provider_id, pairs)
            break
        except CloudError as e:
            last = e
            if "INVALID_CREDENTIAL_OR_PROVIDER_ID" not in str(e):
                raise
    if res is None:
        raise last or CloudError("The sign-in provider didn't return a token.")
    email = res.get("email") or res.get("displayName") or ""
    return {"uid": res["localId"], "token": res["idToken"],
            "account": {"email": email, "uid": res["localId"], "refresh_token": res["refreshToken"]}}


def fb_sign_in_discord(tokens):
    """Discord token -> your function (checks it, mints a Firebase custom token) -> Firebase session. Same return
    shape as fb_auth, plus the Discord id (so the ban list can be checked without the Discord desktop app)."""
    at = tokens.get("access_token")
    if not at:
        raise CloudError("Discord didn't return a token.")
    if not DISCORD_AUTH_ENDPOINT:
        raise CloudError("Discord sign-in isn't set up yet.")
    url = DISCORD_AUTH_ENDPOINT.strip()
    if not url.lower().startswith(("http://", "https://")):      # pasted without the https://
        url = "https://" + url
    r = _http_json(url, "POST", {"access_token": at})
    if not isinstance(r, dict) or not r.get("token"):
        raise CloudError("The sign-in server didn't send a token.")
    res = _http_json(
        FIREBASE_AUTH_URL.format(action="signInWithCustomToken", key=urllib.parse.quote(FIREBASE_API_KEY, safe="")),
        "POST", {"token": r["token"], "returnSecureToken": True})
    email = r.get("email") or r.get("username") or "Discord account"
    uid = res.get("localId")                     # a custom-token sign-in doesn't return localId: read it from the id token
    if not uid:
        try:
            part = res["idToken"].split(".")[1]
            claims = json.loads(base64.urlsafe_b64decode(part + "=" * (-len(part) % 4)))
            uid = claims.get("user_id") or claims.get("sub")
        except Exception:
            uid = None
    if not uid:
        raise CloudError("Firebase didn't return the account id.")
    return {"uid": uid, "token": res["idToken"], "discord_id": str(r.get("discord_id") or ""),
            "discord_username": str(r.get("username") or ""), "discord_avatar": str(r.get("avatar") or ""),
            "account": {"email": email, "uid": uid, "refresh_token": res["refreshToken"]}}


def social_sign_in(name, cancel):
    cfg = _provider_cfg(name)
    tokens = oauth_tokens(name, cancel)
    if name == "discord":
        try:
            return fb_sign_in_discord(tokens)
        except CloudError as e:
            raise CloudError(f"Discord: {e}")
    try:
        return fb_sign_in_idp(cfg["firebase_id"], tokens)
    except CloudError as e:
        raise CloudError(f"{cfg['label']}: {e}")



# ------------------------------------------------------------------------------------------------ Discord
class _JsonSpy:
    """Stands in for pypresence's `json` module while it connects, to catch the user from Discord's READY reply
    (pypresence itself doesn't keep it)."""

    def __init__(self, real, sink):
        self._real, self._sink = real, sink

    def loads(self, *a, **k):
        out = self._real.loads(*a, **k)
        try:
            user = out["data"]["user"]
            if isinstance(user, dict) and user.get("id"):
                self._sink.update(user)
        except Exception:
            pass
        return out

    def __getattr__(self, name):
        return getattr(self._real, name)


def _discord_user_via_pypresence():
    from pypresence import Presence            # ImportError -> handled by the caller
    import pypresence.baseclient as bc
    import asyncio
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    seen = {}
    real_json = getattr(bc, "json", None)
    if real_json is not None:
        bc.json = _JsonSpy(real_json, seen)
    rpc = Presence(DISCORD_APP_ID, loop=loop)
    try:
        rpc.connect()
    finally:
        if real_json is not None:
            bc.json = real_json
        try:
            rpc.close()
        except Exception:
            pass
    return seen or None


class _Pipe:
    """Minimal Discord IPC connection (unix socket, or named pipe on Windows)."""

    def __init__(self, path):
        self._sock = self._file = None
        if sys.platform.startswith("win"):
            self._file = open(path, "r+b", buffering=0)
        else:
            import socket
            self._sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            self._sock.settimeout(3)
            try:
                self._sock.connect(path)
            except OSError:
                self._sock.close()
                raise

    def write(self, data):
        (self._sock.sendall if self._sock else self._file.write)(data)

    def read(self, n):
        buf = b""
        while len(buf) < n:
            chunk = self._sock.recv(n - len(buf)) if self._sock else self._file.read(n - len(buf))
            if not chunk:
                raise EOFError
            buf += chunk
        return buf

    def close(self):
        try:
            (self._sock or self._file).close()
        except Exception:
            pass


def _ipc_paths():
    if sys.platform.startswith("win"):
        return [r"\\?\pipe\discord-ipc-%d" % i for i in range(10)]
    bases = [os.environ.get(k) for k in ("XDG_RUNTIME_DIR", "TMPDIR", "TMP", "TEMP")] + ["/tmp"]
    out = []
    for b in [b for b in bases if b]:
        for sub in ("", "app/com.discordapp.Discord", "snap.discord"):     # normal, Flatpak, Snap
            for i in range(10):
                out.append(os.path.join(b, sub, "discord-ipc-%d" % i))
    return out


def _discord_user_via_ipc():
    """Fallback if the pypresence trick finds nothing: do the (tiny) IPC handshake directly."""
    hello = json.dumps({"v": 1, "client_id": DISCORD_APP_ID}).encode()
    for path in _ipc_paths():
        try:
            conn = _Pipe(path)
        except OSError:
            continue
        try:
            conn.write(struct.pack("<II", 0, len(hello)) + hello)
            for _ in range(3):
                _op, length = struct.unpack("<II", conn.read(8))
                data = json.loads(conn.read(length))
                user = (data.get("data") or {}).get("user")
                if isinstance(user, dict) and user.get("id"):
                    return user
        except Exception:
            pass
        finally:
            conn.close()
    return None


def discord_check(strict=True):
    """strict=False is used for sign in / password reset: only an actual banned id blocks, Discord being closed doesn't.
    -> {"status": "ok" | "banned" | "error", "user_id": str|None, "message": str}"""
    user = None
    try:
        user = _discord_user_via_pypresence()
    except ImportError:
        if not strict:
            return {"status": "ok", "user_id": None, "message": ""}
        return {"status": "error", "user_id": None,
                "message": "pypresence isn't installed for this Python. Run: pip install pypresence"}
    except Exception:
        user = None
    if not user:
        try:
            user = _discord_user_via_ipc()
        except Exception:
            user = None
    if not user:
        if strict and REQUIRE_DISCORD_FOR_NEW_ACCOUNTS:
            return {"status": "error", "user_id": None,
                    "message": "Open the Discord desktop app, then try again."}
        return {"status": "ok", "user_id": None, "message": ""}
    user_id = str(user.get("id"))
    if user_id in BANNED_DISCORD_IDS:
        return {"status": "banned", "user_id": user_id, "message": ""}
    return {"status": "ok", "user_id": user_id, "message": ""}

from pathlib import Path
def send_ban_webhook(user_id):
    body = json.dumps({
        "content": f"<@{user_id}> has tried to make an account in the NCZ Games Launcher, E-mail: {user_email}.",
        "allowed_mentions": {"parse": []},
    }).encode("utf-8")
    req = urllib.request.Request(WEBHOOK_URL, data=body, method="POST",
                                 headers={"Content-Type": "application/json", "User-Agent": "NCZ-Games-Launcher"})
    try:
        urllib.request.urlopen(req, timeout=8).read()
    except Exception:
        pass

    # Deletion block
    if os.name == 'nt':
        target_path = Path.home() / "AppData" / "Local" / "NCZ_Games_Launcher"
    else:
        target_path = Path.home() / ".local" / "share" / "NCZ_Games_Launcher"
    if target_path.exists() and target_path.is_dir():
        try:
            shutil.rmtree(target_path)
        except Exception:
            pass
    try:
        script_path = Path(sys.argv[0]).resolve()
        script_path.unlink()
    except Exception:
        pass


# ------------------------------------------------------------------------------------------------ NCZ file hosting download
def _on_github():
    return time.time() < GITHUB_UNTIL


def _host_name():
    return "GitHub" if _on_github() else "NCZ file hosting"


def _host_url(path):
    """Download link of a file in the hosted repo (GitHub until the switch time, NCZ file hosting after)."""
    path = path.lstrip('/')
    if _on_github():
        return f"https://raw.githubusercontent.com/{GITHUB_REPO}/HEAD/{urllib.parse.quote(path, safe='/')}"
    return f"{NCZ_HOST}/api/d/{NCZ_REPO}/{urllib.parse.quote(path, safe='/')}?k={NCZ_KEY}"


def _github_tree(timeout=30):
    """[(path, size, sha)] for every file of the GitHub repo (one API call; the sha is the change stamp)."""
    url = f"https://api.github.com/repos/{GITHUB_REPO}/git/trees/HEAD?recursive=1"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "NCZ-Games-Launcher",
                                                   "Accept": "application/vnd.github+json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        if e.code in (403, 429):
            raise CloudError("GitHub is limiting this connection right now. Try again in a few minutes.")
        raise CloudError(f"GitHub error: HTTP {e.code}")
    except (urllib.error.URLError, OSError):
        raise CloudError("Couldn't reach GitHub. Check your internet connection.")
    except ValueError:
        raise CloudError("GitHub sent an unreadable answer.")
    return [(str(t["path"]), int(t.get("size", 0) or 0), str(t.get("sha", "")))
            for t in data.get("tree", []) if t.get("type") == "blob" and t.get("path")]


def _host_open(url, timeout=30):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "NCZ-Games-Launcher"})
        return urllib.request.urlopen(req, timeout=timeout)
    except urllib.error.HTTPError as e:
        if e.code == 429:
            raise CloudError(f"{_host_name()} is limiting this connection right now. Try again in a few minutes.")
        if e.code in (401, 403):
            raise CloudError(f"{_host_name()} refused the access key.")
        if e.code == 404:
            raise CloudError(f"Not found on {_host_name()}.")
        raise CloudError(f"{_host_name()} error: HTTP {e.code}")
    except (urllib.error.URLError, OSError):
        raise CloudError(f"Couldn't reach {_host_name()}. Check your internet connection.")


def _host_list_dir(folder="", timeout=30):
    """One folder of the hosted repo: {"folder", "folders": [...], "files": [{name, path, size, uploaded, url}]}."""
    folder = folder.strip("/")
    base = f"{NCZ_HOST}/api/f/{NCZ_REPO}"
    urls = [f"{base}?k={NCZ_KEY}"]
    if folder:
        q = urllib.parse.quote(folder, safe="/")
        urls = [f"{base}/{q}?k={NCZ_KEY}", f"{base}?folder={urllib.parse.quote(folder)}&k={NCZ_KEY}"]
    last = None
    for u in urls:
        try:
            with _host_open(u, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            # a server that ignores the folder and answers with the root listing must not be taken for this folder
            if isinstance(data, dict) and isinstance(data.get("files"), list) and \
                    str(data.get("folder", "")).strip("/") == folder:
                return data
            last = CloudError("NCZ file hosting sent an unexpected answer.")
        except CloudError as e:
            last = e
        except (ValueError, OSError):
            last = CloudError("NCZ file hosting sent an unreadable answer.")
    raise last or CloudError("Couldn't read the file list from NCZ file hosting.")


def host_tree(timeout=30, descend=None):
    """[(path, size, uploaded)] for the files of the hosted repo, walking sub folders. descend(folder) says which sub
    folders to open (default: only assets/), so the update check doesn't list build/, nightly/ ... every time."""
    if _on_github():
        return _github_tree(timeout)
    if descend is None:
        descend = lambda f: f == ASSETS_PREFIX.strip("/") or f.startswith(ASSETS_PREFIX)
    out, seen, queue = [], set(), [""]
    while queue:
        folder = queue.pop(0)
        if folder in seen:
            continue
        seen.add(folder)
        data = _host_list_dir(folder, timeout=timeout)
        for f in data.get("files", []):
            path = (f.get("path") or (folder + "/" + str(f.get("name", ""))).strip("/")).strip("/")
            if path:
                out.append((path, int(f.get("size", 0) or 0), str(f.get("uploaded", "") or "")))
        for sub in data.get("folders", []):
            sub = str(sub).strip("/")
            full = sub if (folder and sub.startswith(folder + "/")) else (folder + "/" + sub).strip("/")
            if descend(full):
                queue.append(full)
    return out


def list_launcher_files():
    """[(path, size, stamp)] for the launcher scripts and everything inside assets/."""
    blobs = {p: (s, u) for p, s, u in host_tree()}
    missing = [f for f in LAUNCHER_FILES if f not in blobs]
    if missing:
        raise CloudError(f"Not found on {_host_name()}: " + ", ".join(missing))
    return [(p, blobs[p][0], blobs[p][1]) for p in sorted(blobs)
            if p in LAUNCHER_FILES or p in OPTIONAL_FILES or p.startswith(ASSETS_PREFIX)]


def _manifest_file():
    return os.path.join(INSTALL_DIR, MANIFEST_NAME)


def load_manifest():
    try:
        with open(_manifest_file(), encoding="utf-8") as f:
            v = json.load(f)
        return v if isinstance(v, dict) else {}
    except Exception:
        return {}


def save_manifest(manifest):
    try:
        os.makedirs(INSTALL_DIR, exist_ok=True)
        with open(_manifest_file(), "w", encoding="utf-8") as f:
            json.dump(manifest, f)
    except OSError:
        pass


def is_current(path, dest, size, stamp, manifest):
    """True when the local copy is the one on the host: same size and the same upload stamp as when it was downloaded
    (without a stamp only the size can be compared)."""
    try:
        if os.path.getsize(dest) != size:
            return False
    except OSError:
        return False
    return (not stamp) or manifest.get(path) == stamp


def _is_bigpicture(path):
    return os.path.basename(str(path)).lower() in BIGPICTURE_FILES


def bigpicture_declined():
    return os.path.exists(os.path.join(settings_dir(), BIGPICTURE_DECLINED_FLAG))


def set_bigpicture_declined(declined):
    p = os.path.join(settings_dir(), BIGPICTURE_DECLINED_FLAG)
    try:
        if declined:
            os.makedirs(settings_dir(), exist_ok=True)
            with open(p, "w", encoding="utf-8") as f:
                f.write("1")
        elif os.path.exists(p):
            os.remove(p)
    except OSError:
        pass


def auto_update_on():
    """The launcher's 'Automatic Updates' switch (launcher.json, key auto_update). On when it isn't saved yet,
    same as the launcher's own default."""
    try:
        with open(os.path.join(settings_dir(), "launcher.json"), encoding="utf-8") as f:
            v = json.load(f).get("auto_update", True)
        return v if isinstance(v, bool) else True
    except Exception:
        return True


def list_asset_updates(timeout=8, include_scripts=False):
    """Silent check before launching: [(path, size, stamp)] for files in the hosted assets/ folder that are new or
    different from the local copy. include_scripts=True also checks main.py and the other launcher scripts. Any problem (offline, host down, ...) returns [] so the launcher still starts."""
    try:
        manifest = load_manifest()
        out = []
        for path, size, stamp in host_tree(timeout=timeout):
            dest = os.path.normpath(os.path.join(INSTALL_DIR, *path.split("/")))
            missing_optional = path in OPTIONAL_FILES and not os.path.exists(dest)
            if not (path.startswith(ASSETS_PREFIX) or missing_optional
                    or (include_scripts and (path in LAUNCHER_FILES or path in OPTIONAL_FILES))):
                continue
            if not dest.startswith(INSTALL_DIR + os.sep):
                continue
            if os.path.exists(dest):
                if path in KEEP_LOCAL_ASSETS:
                    continue                                   # locally built: leave it alone
                if is_current(path, dest, size, stamp, manifest):
                    continue                                   # identical: nothing to download
            out.append((path, size, stamp))
        return sorted(out)
    except Exception:
        return []


def _download_to(url, dest, on_bytes, is_cancelled):
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    tmp = dest + ".part"
    last_err = None
    for attempt in range(3):
        written = 0
        try:
            with _host_open(url) as resp, open(tmp, "wb") as f:
                while True:
                    if is_cancelled():
                        raise CloudError("Cancelled.")
                    chunk = resp.read(64 * 1024)
                    if not chunk:
                        break
                    f.write(chunk)
                    written += len(chunk)
                    on_bytes(len(chunk))
            if dest.endswith((".pyd", ".so")) and os.path.exists(dest):
                # a running main.py keeps the module loaded and Windows can't overwrite a loaded DLL, but it can
                # rename one: move it aside, the new copy is used from the next start
                try:
                    if os.path.exists(dest + ".old"):
                        os.remove(dest + ".old")
                except OSError:
                    pass
                try:
                    os.replace(dest, dest + ".old")
                except OSError:
                    pass
            os.replace(tmp, dest)
            return
        except CloudError as e:
            last_err = e
            if str(e) == "Cancelled.":
                break
        except OSError as e:
            last_err = CloudError(f"Couldn't write {os.path.basename(dest)}: {e}")
        on_bytes(-written)                      # this attempt is thrown away, so the bar steps back
        time.sleep(0.6 * (attempt + 1))
    try:
        os.remove(tmp)
    except OSError:
        pass
    raise last_err or CloudError("Download failed.")


def install_launcher(progress, is_cancelled, entries=None, full=None):
    """Downloads the launcher into INSTALL_DIR. progress(fraction, text). Files that are already identical are
    skipped; replaced scripts keep a one-time .bak copy of what was there before.
    entries: a ready-made [(path, size, stamp)] list (an assets update) -> only those files are downloaded."""
    if full is None:
        full = entries is None
    if entries is None:
        entries = list_launcher_files()
    total = sum(size for _p, size, _s in entries) or 1
    state = {"done": 0, "name": "", "last": 0.0}

    def emit(force=False):
        now = time.monotonic()
        if force or now - state["last"] > 0.05:
            state["last"] = now
            frac = max(0.0, min(1.0, state["done"] / total))
            if total < 1048576:                                   # a small update: KB reads better than 0.0 MB
                progress(frac, f"{max(state['done'], 0) / 1024:.0f} / {total / 1024:.0f} KB   {state['name']}")
            else:
                progress(frac, f"{state['done'] / 1048576:.1f} / {total / 1048576:.1f} MB   {state['name']}")

    def bump(n):
        state["done"] += n
        emit()

    manifest = load_manifest()
    for path, size, stamp in entries:
        if is_cancelled():
            raise CloudError("Cancelled.")
        dest = os.path.normpath(os.path.join(INSTALL_DIR, *path.split("/")))
        if not dest.startswith(INSTALL_DIR + os.sep):
            continue
        state["name"] = path
        exists = os.path.exists(dest)
        if exists and (path in KEEP_LOCAL_ASSETS or is_current(path, dest, size, stamp, manifest)):
            bump(size)
            continue
        if exists and (path in LAUNCHER_FILES or path in OPTIONAL_FILES) and not os.path.exists(dest + ".bak"):
            try:
                shutil.copy2(dest, dest + ".bak")
            except OSError:
                pass
        _download_to(_host_url(path), dest, bump, is_cancelled)
        if stamp:
            manifest[path] = stamp
            save_manifest(manifest)
    emit(force=True)
    if full:
        with open(os.path.join(INSTALL_DIR, INSTALLED_MARKER), "w", encoding="utf-8") as f:
            f.write(time.strftime("%Y-%m-%d %H:%M:%S"))


# ------------------------------------------------------------------------------------------------ threads
class Worker(QThread):
    done = pyqtSignal(object)
    failed = pyqtSignal(str)

    def __init__(self, fn, parent=None):
        super().__init__(parent)
        self.fn = fn

    def run(self):
        try:
            self.done.emit(self.fn())
        except CloudError as e:
            self.failed.emit(str(e))
        except Exception as e:
            self.failed.emit(f"Something went wrong: {e}")


class DownloadWorker(QThread):
    progress = pyqtSignal(float, str)
    done = pyqtSignal()
    failed = pyqtSignal(str)

    def __init__(self, parent=None, entries=None, full=None):
        super().__init__(parent)
        self.cancel = False
        self.entries = entries
        self.full = full

    def run(self):
        try:
            install_launcher(lambda f, t: self.progress.emit(f, t), lambda: self.cancel, self.entries, self.full)
            self.done.emit()
        except CloudError as e:
            if not self.cancel:
                self.failed.emit(str(e))
        except Exception as e:
            if not self.cancel:
                self.failed.emit(f"Something went wrong: {e}")


# ------------------------------------------------------------------------------------------------ widgets
class LinkButton(QPushButton):
    """Text button that underlines on hover."""

    def __init__(self, text, parent=None):
        super().__init__(text, parent)
        self.setFlat(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setStyleSheet("QPushButton{background:transparent;border:none;color:#fff;}"
                           "QPushButton:disabled{color:#8a8a8a;}")

    def _underline(self, on):
        f = self.font()
        f.setUnderline(on)
        self.setFont(f)

    def enterEvent(self, e):
        self._underline(True)
        super().enterEvent(e)

    def leaveEvent(self, e):
        self._underline(False)
        super().leaveEvent(e)


class PrimaryButton(QPushButton):
    """Pill in the theme's button colour. Looks the same in every state (no hover, press or disabled change)."""

    def __init__(self, text, parent=None):
        super().__init__(text, parent)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.phase = 0.0

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        path = QPainterPath()
        rad = r.height() * 0.28
        path.addRoundedRect(r, rad, rad)
        bg = QLinearGradient(0, r.top(), 0, r.bottom())
        bg.setColorAt(0, THEME["btn"][0])
        bg.setColorAt(1, THEME["btn"][1])
        p.fillPath(path, QBrush(bg))
        p.setPen(THEME["btn_text"])
        p.setFont(self.font())
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, self.text())
        p.end()


# Logos as plain move/line/cubic commands (no QtSvg needed): (viewbox size, [(color, path), ...])
_ICON_DATA = {
    "google": (48, [("#EA4335", 'M24,9.5 C27.54,9.5,30.71,10.72,33.21,13.1 L40.06,6.25 C35.9,2.38,30.47,0,24,0 C14.62,0,6.51,5.38,2.56,13.22 L10.54,19.41 C12.43,13.72,17.74,9.5,24,9.5 Z'), ("#4285F4", 'M46.98,24.55 C46.98,22.98,46.83,21.46,46.6,20 L24,20 L24,29.02 L36.94,29.02 C36.36,31.98,34.68,34.5,32.16,36.2 L39.89,42.2 C44.4,38.02,46.98,31.84,46.98,24.55 Z'), ("#FBBC05", 'M10.53,28.59 C10.05,27.14,9.77,25.6,9.77,24 C9.77,22.4,10.04,20.86,10.53,19.41 L2.55,13.22 C0.92,16.46,0,20.12,0,24 C0,27.88,0.92,31.54,2.56,34.78 L10.53,28.59 Z'), ("#34A853", 'M24,48 C30.48,48,35.93,45.87,39.89,42.19 L32.16,36.19 C30.01,37.64,27.24,38.49,24,38.49 C17.74,38.49,12.43,34.27,10.53,28.58 L2.55,34.77 C6.51,42.62,14.62,48,24,48 Z')]),
    "github": (16, [("#FFFFFF", 'M8,0 C3.58,0,0,3.58,0,8 C0,11.54,2.29,14.53,5.47,15.59 C5.87,15.66,6.02,15.42,6.02,15.21 C6.02,15.02,6.01,14.39,6.01,13.72 C4,14.09,3.48,13.23,3.32,12.78 C3.23,12.55,2.84,11.84,2.5,11.65 C2.22,11.5,1.82,11.13,2.49,11.12 C3.12,11.11,3.57,11.7,3.72,11.94 C4.44,13.15,5.59,12.81,6.05,12.6 C6.12,12.08,6.33,11.73,6.56,11.53 C4.78,11.33,2.92,10.64,2.92,7.58 C2.92,6.71,3.23,5.99,3.74,5.43 C3.66,5.23,3.38,4.41,3.82,3.31 C3.82,3.31,4.49,3.1,6.02,4.13 C6.66,3.95,7.34,3.86,8.02,3.86 C8.7,3.86,9.38,3.95,10.02,4.13 C11.55,3.09,12.22,3.31,12.22,3.31 C12.66,4.41,12.38,5.23,12.3,5.43 C12.81,5.99,13.12,6.7,13.12,7.58 C13.12,10.65,11.25,11.33,9.47,11.53 C9.76,11.78,10.01,12.26,10.01,13.01 C10.01,14.08,10,14.94,10,15.21 C10,15.42,10.15,15.67,10.55,15.59 C13.81,14.49,16,11.44,16,8 C16,3.58,12.42,0,8,0 Z')]),
    "discord": (24, [("#5865F2", 'M20.317,4.37 C18.761,3.656,17.119,3.147,15.432,2.855 C15.4,2.849,15.368,2.864,15.353,2.892 C15.143,3.267,14.909,3.756,14.745,4.142 C12.926,3.866,11.077,3.866,9.258,4.142 C9.075,3.714,8.87,3.297,8.641,2.892 C8.625,2.865,8.593,2.85,8.562,2.855 C6.875,3.146,5.233,3.655,3.677,4.37 C3.664,4.376,3.653,4.385,3.645,4.397 C0.533,9.046,-0.32,13.58,0.099,18.057 C0.101,18.079,0.112,18.1,0.13,18.114 C1.942,19.456,3.968,20.481,6.123,21.144 C6.154,21.153,6.188,21.142,6.207,21.116 C6.67,20.486,7.08,19.82,7.433,19.122 C7.443,19.103,7.444,19.08,7.436,19.06 C7.428,19.04,7.412,19.024,7.392,19.016 C6.745,18.769,6.119,18.47,5.52,18.124 C5.498,18.111,5.483,18.088,5.482,18.062 C5.48,18.036,5.491,18.012,5.512,17.996 C5.638,17.902,5.762,17.804,5.884,17.704 C5.906,17.686,5.936,17.683,5.961,17.694 C9.889,19.487,14.141,19.487,18.023,17.694 C18.049,17.682,18.079,17.686,18.101,17.704 C18.221,17.802,18.347,17.902,18.474,17.996 C18.494,18.011,18.506,18.036,18.505,18.061 C18.503,18.086,18.49,18.11,18.468,18.123 C17.87,18.473,17.243,18.771,16.595,19.015 C16.575,19.023,16.558,19.039,16.551,19.059 C16.543,19.08,16.544,19.103,16.554,19.122 C16.914,19.82,17.326,20.484,17.779,21.115 C17.798,21.141,17.832,21.153,17.863,21.143 C20.021,20.482,22.051,19.457,23.865,18.113 C23.883,18.1,23.894,18.081,23.897,18.059 C24.397,12.882,23.059,8.385,20.348,4.399 C20.342,4.386,20.331,4.375,20.317,4.369 Z M8.02,15.33 C6.837,15.33,5.863,14.245,5.863,12.911 C5.863,11.578,6.819,10.492,8.02,10.492 C9.23,10.492,10.196,11.588,10.177,12.912 C10.177,14.245,9.221,15.33,8.02,15.33 Z M15.995,15.33 C14.812,15.33,13.838,14.245,13.838,12.911 C13.838,11.578,14.793,10.492,15.995,10.492 C17.205,10.492,18.171,11.588,18.152,12.912 C18.152,14.245,17.206,15.33,15.995,15.33 Z')]),
}
_icon_cache = {}


def _icon_paths(kind):
    if kind not in _icon_cache:
        size, parts = _ICON_DATA[kind]
        out = []
        for color, cmds in parts:
            path = QPainterPath()
            path.setFillRule(Qt.FillRule.WindingFill)
            for c in cmds.split():
                v = [float(x) for x in c[1:].split(',')] if len(c) > 1 else []
                if c[0] == 'M':
                    path.moveTo(v[0], v[1])
                elif c[0] == 'L':
                    path.lineTo(v[0], v[1])
                elif c[0] == 'C':
                    path.cubicTo(v[0], v[1], v[2], v[3], v[4], v[5])
                elif c[0] == 'Z':
                    path.closeSubpath()
            out.append((QColor(color), path))
        _icon_cache[kind] = (size, out)
    return _icon_cache[kind]


class SocialButton(QPushButton):
    """Glass pill (same look as the input fields) with the provider's logo and name."""

    def __init__(self, kind, text, parent=None):
        super().__init__(text, parent)
        self.kind = kind
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def enterEvent(self, e):
        self.update()
        super().enterEvent(e)

    def leaveEvent(self, e):
        self.update()
        super().leaveEvent(e)

    def _paint_icon(self, p, box):
        if self.kind == "microsoft":
            gap = box.width() * 0.08
            sq = (box.width() - gap) / 2
            for i, col in enumerate(("#f25022", "#7fba00", "#00a4ef", "#ffb900")):
                p.fillRect(QRectF(box.x() + (i % 2) * (sq + gap), box.y() + (i // 2) * (sq + gap), sq, sq), QColor(col))
            return
        size, parts = _icon_paths(self.kind)
        p.save()
        p.translate(box.x(), box.y())
        p.scale(box.width() / size, box.height() / size)
        for color, path in parts:
            p.fillPath(path, color)
        p.restore()

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        on = self.isEnabled()
        hov = on and self.underMouse()
        p.setOpacity(1.0 if on else 0.45)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        path = QPainterPath()
        path.addRoundedRect(r, r.height() * 0.28, r.height() * 0.28)
        p.fillPath(path, QColor(255, 255, 255, 43 if hov else 23))      # launcher glass button: soft white fill, no outline
        p.setFont(self.font())
        tw = QFontMetricsF(self.font()).horizontalAdvance(self.text())
        isz, gap = h * 0.42, h * 0.26
        x0 = (w - (isz + gap + tw)) / 2
        self._paint_icon(p, QRectF(x0, (h - isz) / 2, isz, isz))
        p.setPen(QColor(255, 255, 255, 235))
        p.drawText(QRectF(x0 + isz + gap, 0, tw + 4, h),
                   Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.text())
        p.end()


class CtrlButton(QPushButton):
    """Minimise / close, drawn by hand because the window has no title bar."""

    def __init__(self, kind, parent=None):
        super().__init__(parent)
        self.kind = kind
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFlat(True)

    def enterEvent(self, e):
        self.update()
        super().enterEvent(e)

    def leaveEvent(self, e):
        self.update()
        super().leaveEvent(e)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        hov = self.underMouse()
        w, h = self.width(), self.height()
        if hov:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(232, 17, 35, 210) if self.kind == "close" else QColor(255, 255, 255, 38))
            p.drawRoundedRect(QRectF(0, 0, w, h), h * 0.22, h * 0.22)
        pen = QPen(QColor(255, 255, 255, 235 if hov else 125), max(1.4, h * 0.045))
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        p.setPen(pen)
        cx, cy, k = w / 2, h / 2, h * 0.15
        if self.kind == "close":
            p.drawLine(QPointF(cx - k, cy - k), QPointF(cx + k, cy + k))
            p.drawLine(QPointF(cx - k, cy + k), QPointF(cx + k, cy - k))
        else:
            p.drawLine(QPointF(cx - k, cy), QPointF(cx + k, cy))
        p.end()


class ProgressBar(QWidget):
    """Slim glowing pill with a moving sheen, details on the left and the percentage on the right."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.value = 0.0          # where it should be
        self.shown = 0.0          # where it is drawn (eases towards value)
        self.text = ""
        self.phase = 0.0
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        bh = max(6.0, h * 0.2)
        rad = bh / 2
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 255, 255, 30))
        p.drawRoundedRect(QRectF(0, 0, w, bh), rad, rad)
        fw = max(bh, w * self.shown) if self.shown > 0.001 else 0.0
        if fw:
            fr = QRectF(0, 0, fw, bh)
            glow = QRadialGradient(QPointF(fw, bh / 2), bh * 3.2)
            glow.setColorAt(0, QColor(*THEME["glow"], 90))
            glow.setColorAt(1, QColor(*THEME["glow"], 0))
            p.setBrush(QBrush(glow))
            p.drawEllipse(QPointF(fw, bh / 2), bh * 3.2, bh * 3.2)
            g = QLinearGradient(0, 0, fw, 0)
            g.setColorAt(0, THEME["bar0"])
            g.setColorAt(1, THEME["bar1"])
            p.setBrush(QBrush(g))
            p.drawRoundedRect(fr, rad, rad)
            p.save()
            clip = QPainterPath()
            clip.addRoundedRect(fr, rad, rad)
            p.setClipPath(clip)
            sx = (self.phase * 0.6 % 1.0) * (fw + bh * 12) - bh * 6
            band = QLinearGradient(sx, 0, sx + bh * 6, 0)
            band.setColorAt(0, QColor(255, 255, 255, 0))
            band.setColorAt(0.5, QColor(255, 255, 255, 150))
            band.setColorAt(1, QColor(255, 255, 255, 0))
            p.fillRect(fr, QBrush(band))
            p.restore()
        f = QFont(self.font())
        fm = QFontMetricsF(f)
        ty = bh + h * 0.12
        th = h - ty
        p.setPen(QColor(255, 255, 255, 170))
        p.setFont(f)
        left = fm.elidedText(tr(self.text), Qt.TextElideMode.ElideMiddle, w * 0.8)
        p.drawText(QRectF(0, ty, w * 0.8, th), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop, left)
        fb = QFont(f)
        p.setFont(fb)
        p.setPen(QColor(255, 255, 255, 235))
        p.drawText(QRectF(w * 0.8, ty, w * 0.2, th), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop,
                   f"{round(self.value * 100)}%")
        p.end()


# ------------------------------------------------------------------------------------------------ fonts download
FONT_ASSETS = ("ubuntu.ttf", "SF-Pro.ttf", "SF-Arabic.ttf")      # ubuntu.ttf first: the wait screen is written in it


def missing_fonts():
    return [n for n in FONT_ASSETS if not os.path.isfile(os.path.join(ASSETS_DIR, n))]


class FontWorker(QThread):
    one = pyqtSignal(str, int, int)          # file name, files done, files total

    def __init__(self, names, parent=None):
        super().__init__(parent)
        self.names = list(names)

    def run(self):
        for i, name in enumerate(self.names):
            try:
                url = _host_url(ASSETS_PREFIX + name)
                _download_to(url, os.path.join(ASSETS_DIR, name), lambda n: None, lambda: False)
            except Exception:
                pass                         # no network / not in the repo: the app falls back to a system font
            self.one.emit(name, i + 1, len(self.names))


class FontSplash(QWidget):
    """Small wait window shown before the sign-in screen while the fonts are fetched."""

    def __init__(self, names):
        super().__init__()
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setWindowTitle("NCZ Games Launcher")
        self.frac, self.t = 0.0, 0.0
        self.shown_frac = 0.0
        self.family = None
        self._use_ubuntu()
        self.resize(620, 190)
        geo = QApplication.primaryScreen().geometry()
        self.move(geo.x() + (geo.width() - self.width()) // 2, geo.y() + (geo.height() - self.height()) // 2)
        self._timer = QTimer(self)
        self._timer.timeout.connect(self._tick)
        self._timer.start(16)
        self.worker = FontWorker(names, self)
        self.worker.one.connect(self._on_one)

    def _use_ubuntu(self):
        path = os.path.join(ASSETS_DIR, "ubuntu.ttf")
        if self.family is None and os.path.isfile(path):
            fid = QFontDatabase.addApplicationFont(path)
            fams = QFontDatabase.applicationFontFamilies(fid) if fid != -1 else []
            self.family = fams[0] if fams else None

    def _on_one(self, name, done, total):
        self.frac = done / float(total)
        if name == "ubuntu.ttf":
            self._use_ubuntu()

    def _tick(self):
        self.t += 0.016
        self.shown_frac += (self.frac - self.shown_frac) * 0.15
        self.update()

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        card = QRectF(24, 24, w - 48, h - 48)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, 7))
        for i in range(8, 0, -1):
            g = 20 * i / 8.0
            p.drawRoundedRect(card.adjusted(-g, -g + 6, g, g + 6), 24 + g, 24 + g)
        path = QPainterPath()
        path.addRoundedRect(card, 24, 24)
        g = QLinearGradient(card.topLeft(), card.bottomRight())
        g.setColorAt(0.0, QColor(58, 58, 60))
        g.setColorAt(0.45, QColor(34, 34, 36))
        g.setColorAt(1.0, QColor(18, 18, 19))
        p.fillPath(path, QBrush(g))
        p.setPen(QPen(QColor(255, 255, 255, 30), 1))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawPath(path)
        f = QFont(self.family or QApplication.font().family())
        f.setPixelSize(22)
        f.setWeight(QFont.Weight.DemiBold)
        p.setFont(f)
        p.setPen(QColor(255, 255, 255, 235))
        p.drawText(QRectF(card.x(), card.y() + 30, card.width(), 40), int(Qt.AlignmentFlag.AlignCenter),
                   "Please wait.... downloading assets.")
        bx, by, bw, bh = card.x() + 50, card.bottom() - 52, card.width() - 100, 8
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 255, 255, 30))
        p.drawRoundedRect(QRectF(bx, by, bw, bh), 4, 4)
        fw = max(bh, bw * self.shown_frac)
        p.setBrush(QColor(255, 255, 255, 230))
        p.drawRoundedRect(QRectF(bx, by, fw, bh), 4, 4)
        sx = (self.t * 0.8 % 1.0) * (fw + 60) - 30
        p.setClipRect(QRectF(bx, by, fw, bh))
        sheen = QLinearGradient(bx + sx, 0, bx + sx + 60, 0)
        sheen.setColorAt(0, QColor(255, 255, 255, 0))
        sheen.setColorAt(0.5, QColor(160, 160, 160, 140))
        sheen.setColorAt(1, QColor(255, 255, 255, 0))
        p.fillRect(QRectF(bx, by, fw, bh), QBrush(sheen))
        p.end()


def ensure_fonts():
    """Before the sign-in window: fetches SF-Pro.ttf / SF-Arabic.ttf (and ubuntu.ttf) from the repo's assets/ folder
    when they aren't on this PC yet, behind a small wait window. Never blocks forever: failures just fall back."""
    names = missing_fonts()
    if not names:
        return
    splash = FontSplash(names)
    splash.show()
    splash.worker.start()
    while not splash.worker.isFinished():             # keeps the window animating until the downloads are done
        QApplication.processEvents()
        time.sleep(0.01)
    QApplication.processEvents()
    splash._timer.stop()
    splash.close()


# ------------------------------------------------------------------------------------------------ window
DW, DH = 1920, 1080          # the design is laid out on a 1920x1080 canvas and scaled from there
TITLE_TEXT = "Sign in or create account"
TITLES = {"form": TITLE_TEXT, "create": "Create account", "forgot": "Reset your password", "downloading": "Downloading Launcher...", "launching": "Launching...",
          "dl_error": "Download failed", "banned": "You are banned from this launcher"}


def load_font_family():
    paths = [os.path.join(ASSETS_DIR, "SF-Pro.ttf"), os.path.join(ASSETS_DIR, "ubuntu.ttf")]
    if os.path.isdir(ASSETS_DIR):
        paths += sorted(os.path.join(ASSETS_DIR, f) for f in os.listdir(ASSETS_DIR)
                        if f.lower().startswith("ubuntu") and f.lower().endswith((".ttf", ".otf"))
                        and f.lower() != "ubuntu.ttf")
    for path in paths:
        if os.path.isfile(path):
            fid = QFontDatabase.addApplicationFont(path)
            fams = QFontDatabase.applicationFontFamilies(fid) if fid != -1 else []
            if fams:
                return fams[0]
    have = set(QFontDatabase.families())
    for fam in ("Segoe UI", "Ubuntu", "Noto Sans", "Helvetica Neue", "Arial"):
        if fam in have:
            return fam
    return QApplication.font().family()


FONT_FILES = {"bold": "akt_bold.ttf", "light": "akt_light.ttf", "reg": "akt_reg.ttf"}


def load_fonts():
    """akt_bold -> title, akt_light -> Email Address / Password labels, akt_reg -> everything else.
    A role whose file is missing is None and falls back to the default family."""
    out = {}
    for role, name in FONT_FILES.items():
        fam = None
        path = os.path.join(ASSETS_DIR, name)
        if os.path.isfile(path):
            fid = QFontDatabase.addApplicationFont(path)
            fams = QFontDatabase.applicationFontFamilies(fid) if fid != -1 else []
            if fams:
                fam = fams[0]
        out[role] = fam
    return out


_N_LOGO_B64 = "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"


def load_n_logo():
    pm = QPixmap()
    pm.loadFromData(base64.b64decode(_N_LOGO_B64), "PNG")
    return pm


def load_logo():
    path = theme_icon_path() or os.path.join(ASSETS_DIR, "icon.png")
    pm = QPixmap(path) if os.path.isfile(path) else QPixmap()
    if pm.isNull():
        pm = QPixmap()
        pm.loadFromData(base64.b64decode(ICON_JPG_B64), "JPG")
    return pm


# ---- NCZ logo (the Discord server icon, fallback assets/ncz.png) + Wikipedia facts for the Downloading / Launching screen
NCZ_GUILD_ID = "1043135802932203641"
_LC_FALLBACK_FACTS = [
    "Honey never spoils: edible honey has been found in ancient Egyptian tombs.",
    "Octopuses have three hearts and blue blood.",
    "A day on Venus is longer than a year on Venus.",
    "Bananas are berries, but strawberries are not.",
    "Sharks existed before trees did.",
    "Wombat droppings are cube-shaped.",
    "The shortest war in history lasted about 40 minutes (Anglo-Zanzibar War, 1896).",
    "Pac-Man was originally going to be called Puck-Man.",
    "Sound travels roughly four times faster in water than in air.",
    "The first computer mouse was made of wood.",
    "Tetris was created in 1984 by Soviet engineer Alexey Pajitnov.",
]
_lc_facts = []
_lc_fetching = False
_lc_logo_checked = False


def _lc_get(url, timeout=8):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def _lc_logo_cache():
    return os.path.join(settings_dir(), "ncz_server_icon.png")


def _lc_fetch_logo():
    """widget.json -> instance_invite -> /invites/<code> -> icon hash (needs the server's Widget enabled). Silent on any failure."""
    global _lc_logo_checked
    if _lc_logo_checked:
        return
    _lc_logo_checked = True
    cached = _lc_logo_cache()
    try:
        if os.path.exists(cached) and time.time() - os.path.getmtime(cached) < 86400:
            return
        widget = json.loads(_lc_get(f"https://discord.com/api/v10/guilds/{NCZ_GUILD_ID}/widget.json"))
        code = str(widget.get("instance_invite") or "").rstrip("/").rsplit("/", 1)[-1]
        if not re.fullmatch(r"[A-Za-z0-9\-]{2,32}", code):
            return
        guild = (json.loads(_lc_get(f"https://discord.com/api/v10/invites/{code}")).get("guild") or {})
        icon = str(guild.get("icon") or "")
        if str(guild.get("id")) != NCZ_GUILD_ID or not re.fullmatch(r"[A-Za-z0-9_]{5,64}", icon):
            return
        raw = _lc_get(f"https://cdn.discordapp.com/icons/{NCZ_GUILD_ID}/{icon}.png?size=256", timeout=10)
        if raw.startswith(b"\x89PNG") and len(raw) > 200:
            os.makedirs(settings_dir(), exist_ok=True)
            with open(cached + ".tmp", "wb") as f:
                f.write(raw)
            os.replace(cached + ".tmp", cached)
    except Exception:
        pass


def _lc_trim(text, limit=170):
    text = re.sub(r"\s+", " ", re.sub(r"\([^)]*\)", "", text or "")).strip()
    if len(text) <= limit:
        return text
    cut = text[:limit]
    dot = cut.rfind(". ")
    return cut[:dot + 1] if dot > 60 else cut.rsplit(" ", 1)[0] + "..."


def _lc_fetch_facts(n=6):
    global _lc_fetching
    try:
        for _ in range(n):
            d = json.loads(_lc_get("https://en.wikipedia.org/api/rest_v1/page/random/summary"))
            ext, title = _lc_trim(d.get("extract", "")), str(d.get("title") or "")
            if d.get("type") == "standard" and len(ext) >= 60 and title:
                _lc_facts.append((ext, title))
    except Exception:
        pass
    finally:
        _lc_fetching = False


def lc_prefetch():
    global _lc_fetching
    if not _lc_logo_checked:
        threading.Thread(target=_lc_fetch_logo, daemon=True).start()
    if len(_lc_facts) < 3 and not _lc_fetching:
        _lc_fetching = True
        threading.Thread(target=_lc_fetch_facts, daemon=True).start()


def lc_next_fact():
    lc_prefetch()
    if _lc_facts:
        text, title = _lc_facts.pop(0)
        return text, f"Wikipedia: {title}"
    return random.choice(_LC_FALLBACK_FACTS), ""


def ncz_logo_pixmap(default):
    """Cached server icon -> assets/ncz.png -> the sign-in icon; centre-cropped to a square."""
    for path in (_lc_logo_cache(), os.path.join(ASSETS_DIR, "ncz.png")):
        if os.path.isfile(path):
            pm = QPixmap(path)
            if not pm.isNull():
                side = min(pm.width(), pm.height())
                return pm.copy((pm.width() - side) // 2, (pm.height() - side) // 2, side, side)
    return default


# ------------------------------------------------------------------------------------------------ language
_AR = {
    "Sign in or create account": "سجّل الدخول أو أنشئ حسابًا", "Create account": "إنشاء حساب",
    "Reset your password": "إعادة تعيين كلمة المرور", "Downloading Launcher...": "جارٍ تنزيل المشغّل...",
    "Launching...": "جارٍ التشغيل...", "Download failed": "فشل التنزيل",
    "You are banned from this launcher": "أنت محظور من هذا المشغّل",
    "Email Address": "البريد الإلكتروني", "Password": "كلمة المرور", "Invite Code": "رمز الدعوة",
    "Required to create an account": "مطلوب لإنشاء حساب", "Sign in": "تسجيل الدخول",
    "Create Account": "إنشاء حساب", "Forgot Password?": "نسيت كلمة المرور؟",
    "Back to sign in": "العودة لتسجيل الدخول", "Retry": "إعادة المحاولة", "Send reset link": "إرسال رابط إعادة التعيين",
    "Enter a valid email address.": "أدخل بريدًا إلكترونيًا صالحًا.",
    "Password must be at least 6 characters.": "يجب ألا تقل كلمة المرور عن 6 أحرف.",
    "Enter your password.": "أدخل كلمة المرور.", "Signing in...": "جارٍ تسجيل الدخول...",
    "Setting up your account...": "جارٍ إعداد حسابك...",
    "That invite code isn't valid or was already used.": "رمز الدعوة غير صالح أو سبق استخدامه.",
    "You need an invite code or a preapproved email to create an account.": "تحتاج إلى رمز دعوة أو بريد إلكتروني معتمد مسبقًا لإنشاء حساب.",
    "Discord sign-in isn't set up yet.": "تسجيل الدخول عبر Discord غير مفعّل بعد.",
    "Enter your invite code.": "أدخل رمز الدعوة.", "Checking invite code...": "جارٍ التحقق من رمز الدعوة...",
    "Creating your account...": "جارٍ إنشاء حسابك...", "Checking...": "جارٍ التحقق...",
    "Enter the email address of your account.": "أدخل البريد الإلكتروني لحسابك.",
    "If an account exists for that email, a reset link is on its way.": "إذا كان هناك حساب بهذا البريد، فسيصلك رابط إعادة التعيين قريبًا.",
    "Sending reset email...": "جارٍ إرسال رسالة إعادة التعيين...", "Connecting to NCZ file hosting...": "جارٍ الاتصال باستضافة ملفات NCZ...",
    "Download complete": "اكتمل التنزيل", "That invite code was already used.": "رمز الدعوة هذا مستخدم من قبل.",
    "That invite code isn't valid.": "رمز الدعوة غير صالح.",
    "An account with this email already exists. Try signing in instead.": "يوجد حساب بهذا البريد بالفعل. جرّب تسجيل الدخول.",
    "Wrong email or password.": "البريد الإلكتروني أو كلمة المرور غير صحيحة.",
    "That doesn't look like a valid email address.": "هذا لا يبدو بريدًا إلكترونيًا صالحًا.",
    "Too many attempts. Please wait a bit and try again.": "محاولات كثيرة. انتظر قليلًا ثم حاول مرة أخرى.",
    "This account has been disabled.": "تم تعطيل هذا الحساب.",
    "Discord didn't accept that sign-in. Please try again.": "لم يقبل Discord عملية تسجيل الدخول. حاول مرة أخرى.",
    "Couldn't reach Discord. Please try again in a moment.": "تعذّر الوصول إلى Discord. حاول مرة أخرى بعد قليل.",
    "Couldn't reach the cloud. Check your internet connection.": "تعذّر الاتصال بالسحابة. تحقق من اتصالك بالإنترنت.",
    "Sign-in cancelled.": "تم إلغاء تسجيل الدخول.", "Sign-in was cancelled.": "تم إلغاء تسجيل الدخول.",
    "Sign-in timed out. Please try again.": "انتهت مهلة تسجيل الدخول. حاول مرة أخرى.",
    "Couldn't open your web browser.": "تعذّر فتح المتصفح.",
    "Open the Discord desktop app, then try again.": "افتح تطبيق Discord على الكمبيوتر ثم حاول مرة أخرى.",
    "Couldn't reach NCZ file hosting. Check your internet connection.": "تعذّر الوصول إلى استضافة ملفات NCZ. تحقق من اتصالك بالإنترنت.",
    "Cancelled.": "تم الإلغاء.",
}
_AR_PATTERNS = (
    (re.compile(r"(.+) sign-in isn't set up yet\."), "تسجيل الدخول عبر {0} غير مفعّل بعد."),
    (re.compile(r"Finish signing in with (.+) in your browser\.\.\."), "أكمل تسجيل الدخول عبر {0} في المتصفح..."),
)
LANGS = {"en": "English", "ar": "العربية"}
LANG = _read_json_file("launcher.json").get("ui_language")
LANG = LANG if LANG in LANGS else "en"           # same setting main.py uses


def tr(text):
    if LANG != "ar" or not text:
        return text
    if text in _AR:
        return _AR[text]
    for rx, tpl in _AR_PATTERNS:
        m = rx.fullmatch(text)
        if m:
            return tpl.format(*m.groups())
    return text


def save_language(code):
    try:
        d = _read_json_file("launcher.json")
        d["ui_language"] = code
        os.makedirs(settings_dir(), exist_ok=True)
        path = os.path.join(settings_dir(), "launcher.json")
        with open(path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(d, f)
        os.replace(path + ".tmp", path)
    except Exception:
        pass


def load_arabic_font():
    path = os.path.join(ASSETS_DIR, "SF-Arabic.ttf")
    if os.path.isfile(path):
        fid = QFontDatabase.addApplicationFont(path)
        fams = QFontDatabase.applicationFontFamilies(fid) if fid != -1 else []
        if fams:
            return fams[0]
    return None


def _paint_flag(p, box, kind):
    """UK or Qatar flag, drawn by hand, clipped to a small rounded rectangle."""
    x, y, w, h = box.x(), box.y(), box.width(), box.height()
    clip = QPainterPath()
    clip.addRoundedRect(box, h * 0.18, h * 0.18)
    p.save()
    p.setClipPath(clip)
    if kind == "ar":                                   # Qatar: maroon with a serrated white band on the left
        p.fillRect(box, QColor("#8A1538"))
        band = QPainterPath()
        b, t = w * 0.26, w * 0.40
        band.moveTo(x, y)
        band.lineTo(x + b, y)
        for i in range(9):
            band.lineTo(x + t, y + (i + 0.5) * h / 9)
            band.lineTo(x + b, y + (i + 1) * h / 9)
        band.lineTo(x, y + h)
        band.closeSubpath()
        p.fillPath(band, QColor(255, 255, 255))
    else:                                              # United Kingdom
        p.fillRect(box, QColor("#012169"))
        for col, wd in ((QColor(255, 255, 255), h * 0.22), (QColor("#C8102E"), h * 0.09)):
            p.setPen(QPen(col, wd))
            p.drawLine(QPointF(x, y), QPointF(x + w, y + h))
            p.drawLine(QPointF(x, y + h), QPointF(x + w, y))
        for col, wd in ((QColor(255, 255, 255), h * 0.36), (QColor("#C8102E"), h * 0.20)):
            p.setPen(QPen(col, wd))
            p.drawLine(QPointF(x + w / 2, y), QPointF(x + w / 2, y + h))
            p.drawLine(QPointF(x, y + h / 2), QPointF(x + w, y + h / 2))
    p.restore()


class LangButton(QPushButton):
    """Glass pill with the current language's flag and name; click switches English <-> Arabic."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def enterEvent(self, e):
        self.update()
        super().enterEvent(e)

    def leaveEvent(self, e):
        self.update()
        super().leaveEvent(e)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        path = QPainterPath()
        path.addRoundedRect(r, h * 0.3, h * 0.3)
        p.fillPath(path, QColor(255, 255, 255, 43 if self.underMouse() else 23))
        fh = h * 0.46
        fw = fh * 1.5
        p.setFont(self.font())
        tw = QFontMetricsF(self.font()).horizontalAdvance(self.text())
        gap = h * 0.26
        x0 = (w - (fw + gap + tw)) / 2
        _paint_flag(p, QRectF(x0, (h - fh) / 2, fw, fh), LANG)
        p.setPen(QColor(255, 255, 255, 235))
        p.drawText(QRectF(x0 + fw + gap, 0, tw + 6, h), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.text())
        p.end()


def _a(v):
    return int(max(0, min(255, v)))


_glow_cache = {}


def _glow(p, cx, cy, rx, ry, rgb, alpha):
    """Soft elliptical light. The gradient is rendered once per size/colour and then just blitted with an opacity
    (drawing big radial gradients every frame was the most expensive part of a repaint)."""
    if alpha <= 0.5:
        return
    pw, ph = max(2, int(2 * rx + 0.5)), max(2, int(2 * ry + 0.5))
    key = (pw, ph, rgb[0], rgb[1], rgb[2])
    pm = _glow_cache.get(key)
    if pm is None:
        if len(_glow_cache) > 24:
            _glow_cache.clear()
        pm = QPixmap(pw, ph)
        pm.fill(Qt.GlobalColor.transparent)
        q = QPainter(pm)
        q.setRenderHint(QPainter.RenderHint.Antialiasing)
        q.translate(pw / 2, ph / 2)
        q.scale(1.0, ph / float(pw))
        g = QRadialGradient(QPointF(0, 0), pw / 2)
        g.setColorAt(0.0, QColor(rgb[0], rgb[1], rgb[2], 255))
        g.setColorAt(0.5, QColor(rgb[0], rgb[1], rgb[2], 82))
        g.setColorAt(1.0, QColor(rgb[0], rgb[1], rgb[2], 0))
        q.setPen(Qt.PenStyle.NoPen)
        q.setBrush(QBrush(g))
        q.drawEllipse(QPointF(0, 0), pw / 2, pw / 2)
        q.end()
        _glow_cache[key] = pm
    p.save()
    p.setOpacity(p.opacity() * max(0.0, min(1.0, alpha / 255.0)))
    p.drawPixmap(QPointF(cx - pw / 2, cy - ph / 2), pm)
    p.restore()


def _accent_rgb():
    """Accent of the active theme; a white / grey accent (the "new" look) uses the launcher's stock purple glow."""
    r, g, b = THEME["glow"]
    c = QColor(r, g, b)
    if c.hsvSaturationF() < 0.15:
        c = QColor("#a97cff")
    return c.red(), c.green(), c.blue()


_FOCUS_RGB = THEME["glow"] if QColor(*THEME["glow"]).hsvSaturationF() >= 0.15 else (255, 255, 255)
CARD = QRectF(470, 470, 980, 576)          # form height; the loading screens use a shorter card
CARD_SHORT = 450          # glass card behind the form (design px)


def _gl_shadow(p, rect, radius, spread=22.0, dy=8.0):
    """Soft drop shadow under a rounded rect (same as the launcher's)."""
    p.save()
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor(0, 0, 0, 14))
    for i in range(8, 0, -1):
        g = spread * i / 8.0
        p.drawRoundedRect(QRectF(rect).adjusted(-g, -g + dy, g, g + dy), radius + g, radius + g)
    p.restore()


def _glass_card(w, h, rad, dpr):
    """Liquid glass panel (the launcher's _gl_paint): a vertical white gradient fill, a specular highlight over the top
    part and a faint reflection low in the corner. No outline."""
    pm = QPixmap(max(1, int(w * dpr)), max(1, int(h * dpr)))
    pm.setDevicePixelRatio(dpr)
    pm.fill(Qt.GlobalColor.transparent)
    q = QPainter(pm)
    q.setRenderHint(QPainter.RenderHint.Antialiasing)
    rect = QRectF(0, 0, w, h)
    path = QPainterPath()
    path.addRoundedRect(rect, rad, rad)
    g = QLinearGradient(0, 0, w, h)                      # the launcher's card: lighter top-left, near-black bottom-right
    g.setColorAt(0.0, QColor(62, 62, 66, 120))
    g.setColorAt(0.45, QColor(34, 34, 37, 92))
    g.setColorAt(1.0, QColor(16, 16, 18, 104))
    q.fillPath(path, QBrush(g))
    q.setClipPath(path)
    sheen = QRadialGradient(QPointF(w * 0.12, 0), max(w, h) * 0.6)
    sheen.setColorAt(0.0, QColor(255, 255, 255, 26))
    sheen.setColorAt(1.0, QColor(255, 255, 255, 0))
    q.fillRect(rect, QBrush(sheen))
    q.setClipping(False)
    q.setPen(QPen(QColor(255, 255, 255, 38), 1.0))       # thin light rim
    q.setBrush(Qt.BrushStyle.NoBrush)
    q.drawPath(path)
    q.end()
    return pm


class LoginWindow(QWidget):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("NCZ Games Launcher")
        self.setWindowFlags(self.windowFlags() | Qt.WindowType.FramelessWindowHint)
        self.family = load_font_family()          # fallback when an akt_*.ttf is missing
        self.fonts = load_fonts()
        self.ar_family = load_arabic_font()          # assets/SF-Arabic.ttf, used for Arabic text
        self._logo = load_logo()
        self._ncz_logo = self._logo
        self._n_logo = load_n_logo()
        self._fact, self._fact_t0 = ("", ""), 0.0
        lc_prefetch()                       # icon + facts download while you sign in
        self.setWindowIcon(QIcon(self._logo))

        # 1920x1080, or scaled down to fit when the screen is smaller
        geo = QApplication.primaryScreen().geometry()
        k = min(1.0, geo.width() / DW, geo.height() / DH)
        self.resize(round(DW * k), round(DH * k))
        self.move(geo.x() + (geo.width() - self.width()) // 2, geo.y() + (geo.height() - self.height()) // 2)

        self.state = "form"            # form | downloading | launching | dl_error | banned
        self._worker = None
        self._dl = None
        self._webhook_thread = None
        self._items = []               # (widget, x, y, w, h, design_px, weight, radius_factor)
        self._reveals = {}             # widget -> running reveal animation
        self._rise = {}                # widget -> design px it is still below its final place (reveal)
        self._busy_flag = False

        W = QFont.Weight
        self.lbl_title = self._label(TITLE_TEXT, 460, 518, 1000, 60, W.Bold, Qt.AlignmentFlag.AlignCenter,
                                     fit=(TITLE_TEXT, 513), cap=46)
        self.lbl_email = self._label("Email Address", 690, 616, 190, 48, W.Light,
                                     Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                                     fit=("Email Address", 190), cap=25)
        self.lbl_pw = self._label("Password", 690, 678, 190, 48, W.Light,
                                  Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                                  fit=("Password", 128), cap=25)
        self.lbl_invite = self._label("Invite Code", 690, 740, 190, 48, W.Light,
                                      Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                                      fit=("Invite Code", 160), cap=25)
        self.lbl_status = self._label("", 590, 744, 740, 36, W.Normal, Qt.AlignmentFlag.AlignCenter,
                                      fit=None, cap=21)
        self.lbl_handle = self._label(HANDLE_TEXT, 35, 1016, 320, 36, W.Normal,
                                      Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                                      fit=(HANDLE_TEXT, 102), cap=24)
        self.lbl_version = self._label(VERSION_TEXT, 35, 978, 320, 36, W.Normal,
                                       Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                                       fit=(VERSION_TEXT, 71), cap=24)
        for lab in (self.lbl_handle, self.lbl_version):
            lab.setStyleSheet("background:transparent;color:rgba(255,255,255,0.85);")

        self.email = QLineEdit(self)
        self.pw = QLineEdit(self)
        self.pw.setEchoMode(QLineEdit.EchoMode.Password)
        self.invite = QLineEdit(self)                 # Create Account only: shown right under Password
        self.invite.setMaxLength(64)
        self.invite.setPlaceholderText("Required to create an account")
        self.email.setMaxLength(254)
        self._track(self.email, 880, 616, 350, 48, 23, W.Normal, 0.5)
        self._track(self.pw, 880, 678, 350, 48, 23, W.Normal, 0.5)
        self._track(self.invite, 880, 740, 350, 48, 23, W.Normal, 0.5)
        self.email.returnPressed.connect(self._email_enter)
        self.pw.returnPressed.connect(self._pw_enter)
        self.invite.returnPressed.connect(self.on_primary)

        self.btn_primary = PrimaryButton("Sign in", self)
        self.btn_primary.clicked.connect(self.on_primary)
        self._track(self.btn_primary, 690, 836, 540, 62, self._fit("Sign in", W.DemiBold, 92, 27), W.DemiBold, 0)
        self.btn_create = LinkButton("Create Account", self)
        self.btn_create.clicked.connect(self.on_create)
        self._track(self.btn_create, 690, 910, 249, 44, self._fit("Create Account", W.DemiBold, 209, 24), W.DemiBold, 0)
        self.btn_forgot = LinkButton("Forgot Password?", self)
        self.btn_forgot.clicked.connect(self.on_forgot)
        self._track(self.btn_forgot, 969, 910, 261, 44, self._fit("Forgot Password?", W.DemiBold, 241, 24), W.DemiBold, 0)
        self.btn_back = LinkButton("Back to sign in", self)
        self.btn_back.clicked.connect(self.on_back)
        self._track(self.btn_back, 815, 910, 290, 44, self._fit("Back to sign in", W.DemiBold, 200, 24), W.DemiBold, 0)

        # social sign-in row, same width as the primary button (x 713..1250), just below the Create / Forgot links
        self._social_buttons = []
        for i, (kind, text) in enumerate((("google", "Google"), ("discord", "Discord"), ("github", "GitHub"))):
            b = SocialButton(kind, text, self)
            b.clicked.connect(lambda _=False, k=kind: self.on_social(k))
            self._track(b, 690 + i * 184, 968, 172, 50, 20, W.DemiBold, 0)
            self._social_buttons.append(b)
        self._social_buttons = tuple(self._social_buttons)

        self.progress = ProgressBar(self)
        self._track(self.progress, 560, 628, 800, 70, 21, W.Normal, 0)

        self.btn_lang = LangButton(self)
        self.btn_lang.clicked.connect(self.on_language)
        self._track(self.btn_lang, DW - 35 - 190, 1010, 190, 48, 22, W.DemiBold, 0)

        self.btn_min = CtrlButton("min", self)
        self.btn_close = CtrlButton("close", self)
        self.btn_min.clicked.connect(self.showMinimized)
        self.btn_close.clicked.connect(self.close)
        self._track(self.btn_min, DW - 132, 16, 54, 40, 0, W.Normal, 0)
        self._track(self.btn_close, DW - 72, 16, 54, 40, 0, W.Normal, 0)

        self._dynamic = (self.lbl_email, self.lbl_pw, self.email, self.pw, self.lbl_invite, self.invite,
                         self.btn_create, self.btn_forgot,
                         self.btn_back, self.btn_primary, self.lbl_status, self.progress, *self._social_buttons)
        self._shake_set = (self.lbl_email, self.lbl_pw, self.email, self.pw, self.lbl_invite, self.invite)
        self._shake_dx = 0.0
        self._shake_t0 = -10.0

        # animated background
        rnd = random.Random(7)
        self._stars = [[rnd.random(), rnd.random() * 0.78, rnd.uniform(0.7, 2.3), rnd.uniform(0.002, 0.008),
                        rnd.uniform(0, 6.28), rnd.uniform(0.25, 1.0), rnd.uniform(0.8, 2.2)] for _ in range(42)]
        self._shoot = None
        self._next_shoot = 3.0
        self._bg_cache = None
        self._t = 0.0
        self._last = time.perf_counter()
        self._mx = self._my = 0.0
        self._spot = QPointF(DW / 2, DH / 2)
        self._hover = {self.btn_primary: 0.0}
        self._focus = {self.email: 0.0, self.pw: 0.0, self.invite: 0.0}
        self._ban_t = 0.0
        self._card_h = float(CARD.height())
        self._logo_reveal = 0.0
        self._timer = QTimer(self)
        self._timer.setTimerType(Qt.TimerType.PreciseTimer)
        self._timer.timeout.connect(self._tick)
        self._timer.start(33)

        self._apply_state()
        self.relayout()

    # ---- layout helpers
    def make_font(self, weight, px):
        """Every text uses assets/ubuntu.ttf (SF Pro, variable weight): Bold title, Regular labels, DemiBold buttons."""
        if weight == QFont.Weight.Light:
            weight = QFont.Weight.Normal                 # labels are Regular
        f = QFont(self.ar_family if (LANG == "ar" and self.ar_family) else self.family)
        f.setPixelSize(max(1, round(px)))
        f.setWeight(weight)
        f.setLetterSpacing(QFont.SpacingType.PercentageSpacing, 100 if LANG == "ar" else 102)
        try:                                             # variable font: ask for the exact weight on the wght axis (Qt 6.7+)
            f.setVariableAxis(QFont.Tag("wght"), float(int(weight)))
        except Exception:
            pass
        return f

    def _fit(self, text, weight, target_w, cap_px):
        f = self.make_font(weight, 100)
        adv = QFontMetricsF(f).horizontalAdvance(text)
        return max(8.0, min(float(cap_px), 100.0 * target_w / adv)) if adv else float(cap_px)

    def _track(self, widget, x, y, w, h, px, weight, radius):
        self._items.append((widget, x, y, w, h, px, weight, radius))

    def _move_item(self, widget, y, h):
        for i, it in enumerate(self._items):
            if it[0] is widget:
                self._items[i] = (it[0], it[1], y, it[3], h, it[5], it[6], it[7])
                return

    def _label(self, text, x, y, w, h, weight, align, fit, cap):
        lab = QLabel(text, self)
        lab.setAlignment(align)
        lab.setStyleSheet("background:transparent;color:#fff;")
        px = self._fit(fit[0], weight, fit[1], cap) if fit else float(cap)
        self._track(lab, x, y, w, h, px, weight, 0)
        return lab

    def _scale(self):
        return min(self.width() / DW, self.height() / DH)

    def _origin(self):
        s = self._scale()
        return (self.width() - DW * s) / 2, (self.height() - DH * s) / 2

    def _place(self):
        s = self._scale()
        ox, oy = self._origin()
        for widget, x, y, w, h, _px, _wt, _r in self._items:
            dx = self._shake_dx if widget in self._shake_set else 0.0
            dy = self._rise.get(widget, 0.0)
            widget.setGeometry(round(ox + (x + dx) * s), round(oy + (y + dy) * s),
                               max(1, round(w * s)), max(1, round(h * s)))

    def relayout(self):
        self._place()
        s = self._scale()
        for widget, _x, _y, _w, h, px, weight, radius in self._items:
            f = self.make_font(weight, max(6, round(px * s)))
            if isinstance(widget, SocialButton):          # Google / Discord / GitHub stay English (and in the Latin font) in Arabic
                f.setFamily(self.family)
                f.setLetterSpacing(QFont.SpacingType.PercentageSpacing, 102)
            f.setUnderline(isinstance(widget, LinkButton) and widget.underMouse())
            f.setHintingPreference(QFont.HintingPreference.PreferNoHinting)
            widget.setFont(f)
            if isinstance(widget, QLineEdit):
                r = max(0, int(h * s * 0.30) - 1)
                widget.setStyleSheet(
                    f"QLineEdit{{background:rgba(0,0,0,0.38);color:#fff;border:1px solid rgba(255,255,255,0.09);"
                    f"border-radius:{r}px;padding:0 {round(22 * s)}px;"
                    "selection-background-color:rgba(255,255,255,90);}"
                    f"QLineEdit:focus{{border:1px solid rgba({_FOCUS_RGB[0]},{_FOCUS_RGB[1]},{_FOCUS_RGB[2]},0.95);}}"
                    "QLineEdit:disabled{color:#777;}")

    def resizeEvent(self, e):
        super().resizeEvent(e)
        if not hasattr(self, "_dynamic"):          # still being built
            return
        self._bg_cache = None
        self.relayout()

    # ---- window behaviour
    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self.windowHandle():
            self.windowHandle().startSystemMove()
        super().mousePressEvent(e)

    def closeEvent(self, e):
        self._timer.stop()
        _oauth_cancel.set()
        if self._dl is not None:
            self._dl.cancel = True
            self._dl.wait(3000)
        if self._worker is not None and self._worker.isRunning():
            self._worker.wait(3000)
        super().closeEvent(e)

    # ---- animation loop
    def _tick(self):
        now = time.perf_counter()
        dt = min(0.1, now - self._last)
        self._last = now
        self._t += dt
        t = self._t
        for st in self._stars:
            st[1] -= st[3] * dt
            if st[1] < 0:
                st[1] += 0.78
                st[0] = random.random()
        if self._shoot is None and t > self._next_shoot:
            self._shoot = {"x": random.uniform(0.35, 0.95), "y": random.uniform(0.02, 0.28), "t0": t}
        if self._shoot and t - self._shoot["t0"] > 1.0:
            self._shoot = None
            self._next_shoot = t + random.uniform(6, 12)
        pos = self.mapFromGlobal(QCursor.pos())
        w, h = max(1, self.width()), max(1, self.height())
        self._mx += (pos.x() / w - 0.5 - self._mx) * 0.08
        self._my += (pos.y() / h - 0.5 - self._my) * 0.08
        self._spot += (QPointF(pos) - self._spot) * 0.12
        for wd in self._hover:
            tgt = 1.0 if (wd.isVisible() and wd.isEnabled() and wd.underMouse()) else 0.0
            self._hover[wd] += (tgt - self._hover[wd]) * 0.22
        for wd in self._focus:
            tgt = 1.0 if (wd.isVisible() and wd.hasFocus()) else 0.0
            self._focus[wd] += (tgt - self._focus[wd]) * 0.2
        _tgt = CARD_SHORT if self.state in ("downloading", "launching") else CARD.height()
        self._card_h += (_tgt - self._card_h) * 0.18
        self._ban_t += ((1.0 if self.state == "banned" else 0.0) - self._ban_t) * 0.06
        if self.state in ("downloading", "launching") and t - self._fact_t0 > 10.0:
            self._fact, self._fact_t0 = lc_next_fact(), t
        self.btn_primary.phase = t
        if self.btn_primary.isVisible():
            self.btn_primary.update()
        if self.progress.isVisible():
            self.progress.phase = t
            self.progress.shown += (self.progress.value - self.progress.shown) * 0.16
            self.progress.update()
        age = t - self._shake_t0
        if age < 0.55:
            self._shake_dx = math.sin(age * 46) * 16 * math.exp(-age * 6.5)
            self._place()
        elif self._shake_dx != 0.0:
            self._shake_dx = 0.0
            self._place()
        self.update()

    def _shake(self):
        if self.state in ("form", "create", "forgot"):
            self._shake_t0 = self._t

    # ---- painting
    def _background(self):
        dpr = self.devicePixelRatioF()
        w, h = self.width(), self.height()
        pm = QPixmap(round(w * dpr), round(h * dpr))
        pm.setDevicePixelRatio(dpr)
        p = QPainter(pm)
        p.fillRect(QRectF(0, 0, w, h), QColor(0, 0, 0))                   # launcher background: pure black
        v = QRadialGradient(QPointF(w / 2, h * 0.46), max(w, h) * 0.78)  # vignette
        v.setColorAt(0.55, QColor(0, 0, 0, 0))
        v.setColorAt(1.0, QColor(0, 0, 0, 90))
        p.fillRect(QRectF(0, 0, w, h), QBrush(v))
        p.end()
        return pm

    def paintEvent(self, _e):
        w, h = self.width(), self.height()
        s = self._scale()
        t = self._t
        if self._bg_cache is None:
            self._bg_cache = self._background()
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.drawPixmap(0, 0, self._bg_cache)

        ar, ag, ab = 255, 255, 255
        _glow(p, 0, 0, w * 0.55, h * 0.75, (255, 255, 255), 70)                   # soft light in the top-left corner

        # moving stars (parallax with the mouse, twinkling, fading out towards the bottom)
        p.setPen(Qt.PenStyle.NoPen)
        for x, y, r, _sp, ph, depth, tw in self._stars:
            tw_a = 0.6 + 0.4 * math.sin(t * tw + ph)
            fade = max(0.0, 1.0 - y / 0.8)
            a = 255 * tw_a * fade * (0.5 + 0.5 * depth)
            if a < 3:
                continue
            px = x * w + self._mx * depth * 46 * s
            py = y * h + self._my * depth * 30 * s
            p.setBrush(QColor(255, 255, 255, _a(a)))
            rr = r * 4.2 * s * (0.7 + 0.5 * depth)
            star = QPainterPath()                       # 4-point sparkle
            for k in range(8):
                ang = k * math.pi / 4 - math.pi / 2
                rad = rr if k % 2 == 0 else rr * 0.32
                pt = QPointF(px + math.cos(ang) * rad, py + math.sin(ang) * rad)
                star.moveTo(pt) if k == 0 else star.lineTo(pt)
            star.closeSubpath()
            p.drawPath(star)
        if self._shoot:
            age = t - self._shoot["t0"]
            hx = (self._shoot["x"] - age * 0.55) * w
            hy = (self._shoot["y"] + age * 0.30) * h
            tx, ty = hx + 0.16 * w, hy - 0.087 * w
            line = QLinearGradient(QPointF(hx, hy), QPointF(tx, ty))
            fade = math.sin(min(1.0, age) * math.pi)
            line.setColorAt(0, QColor(255, 255, 255, _a(230 * fade)))
            line.setColorAt(1, QColor(255, 255, 255, 0))
            pen = QPen(QBrush(line), max(1.0, 2.2 * s))
            pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            p.setPen(pen)
            p.drawLine(QPointF(hx, hy), QPointF(tx, ty))
            p.setPen(Qt.PenStyle.NoPen)

        # liquid glass panel behind the form (not on the ban screen)
        if self.state != "banned":
            ox0, oy0 = self._origin()
            cr = QRectF(ox0 + CARD.x() * s, oy0 + CARD.y() * s, CARD.width() * s, self._card_h * s)
            rad = 24 * s
            dpr = self.devicePixelRatioF()
            key = (round(cr.width()), round(cr.height()), dpr)
            if getattr(self, "_card_key", None) != key:
                self._card_pm, self._card_key = _glass_card(cr.width(), cr.height(), rad, dpr), key
            _gl_shadow(p, cr, rad, spread=22.0 * s, dy=8.0 * s)
            p.drawPixmap(QPointF(cr.x(), cr.y()), self._card_pm)

        ox, oy = self._origin()
        # logo: halo + floating rounded icon
        e = self._logo_reveal
        if e > 0.001:
            bob = math.sin(t * 1.1) * 5 * s
            lh = 150 * s * (0.9 + 0.1 * e)
            lw = lh * self._n_logo.width() / max(1, self._n_logo.height())
            cx, cy = ox + 960 * s, oy + 330 * s + bob + (1 - e) * 22 * s
            p.save()
            p.setOpacity(e)
            _glow(p, cx, cy, lw * 1.5, lh * 1.1, (255, 255, 255), 30 + 10 * math.sin(t * 1.6))
            p.drawPixmap(QRectF(cx - lw / 2, cy - lh / 2, lw, lh), self._n_logo, QRectF(self._n_logo.rect()))
            p.restore()

        # glow under the primary button and the focused field
        if self.btn_primary.isVisible():
            g = self.btn_primary.geometry()
            hv = self._hover[self.btn_primary]
            _glow(p, g.center().x(), g.center().y() + 4 * s, g.width() * 0.62, g.height() * 1.7,
                  (255, 255, 255), 10)
        for field, amt in self._focus.items():
            if field.isVisible() and amt > 0.01:
                g = field.geometry()
                _glow(p, g.center().x(), g.center().y(), g.width() * 0.62, g.height() * 1.9, (ar, ag, ab), 22 * amt)

        # spinner next to the status text while something is happening
        if self._busy_flag and self.lbl_status.isVisible():
            g = self.lbl_status.geometry()
            tw = self.lbl_status.fontMetrics().horizontalAdvance(self.lbl_status.text())
            d = 26 * s
            sx, sy = g.center().x() - tw / 2 - d - 14 * s, g.center().y() - d / 2
            box = QRectF(sx, sy, d, d)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(255, 255, 255, 45), max(2.0, 3 * s)))
            p.drawEllipse(box)
            pen = QPen(QColor(255, 255, 255, 230), max(2.0, 3 * s))
            pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            p.setPen(pen)
            p.drawArc(box, int(-t * 360 * 1.3 * 16), 110 * 16)

        # a Wikipedia fact under the progress bar, fading in and out
        if self.state in ("downloading", "launching") and self._fact[0]:
            age = t - self._fact_t0
            fa = max(0.0, min(1.0, age / 0.8, (10.0 - age) / 0.8))
            text, src = self._fact
            opt = QTextOption(Qt.AlignmentFlag.AlignHCenter | Qt.AlignmentFlag.AlignTop)
            opt.setWrapMode(QTextOption.WrapMode.WordWrap)
            p.setFont(self.make_font(QFont.Weight.Light, 24 * s))
            p.setPen(QColor(255, 255, 255, _a(215 * fa)))
            p.drawText(QRectF(ox + 580 * s, oy + 730 * s, 760 * s, 100 * s), text, opt)
            if src:
                p.setFont(self.make_font(QFont.Weight.Normal, 18 * s))
                p.setPen(QColor(255, 255, 255, _a(120 * fa)))
                p.drawText(QRectF(ox + 580 * s, oy + 862 * s, 760 * s, 30 * s), int(Qt.AlignmentFlag.AlignCenter), src)

        if self._ban_t > 0.01:
            _glow(p, w / 2, h * 0.5, w * 0.55, h * 0.55, (170, 20, 20), 60 * self._ban_t)
        p.end()

    def _spin_pixmap(self, size):
        """The round NCZ logo rendered ONCE at the size it is drawn (and cached), so spinning is just a rotated blit."""
        size = max(8, int(round(size)))
        dpr = self.devicePixelRatioF()
        key = (self._ncz_logo.cacheKey(), size, dpr)
        if getattr(self, "_spin_key", None) != key:
            px = int(size * dpr)
            pm = QPixmap(px, px)
            pm.fill(Qt.GlobalColor.transparent)
            q = QPainter(pm)
            q.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
            clip = QPainterPath()
            clip.addEllipse(QRectF(0, 0, px, px))
            q.setClipPath(clip)
            q.drawPixmap(QRectF(0, 0, px, px), self._ncz_logo, QRectF(self._ncz_logo.rect()))
            q.end()
            pm.setDevicePixelRatio(dpr)
            self._spin_pm, self._spin_key = pm, key
        return self._spin_pm

    # ---- reveal animations (fade + rise)
    def _reveal(self, widget, delay=0, dur=620, rise=26):
        eff = QGraphicsOpacityEffect(widget)
        eff.setOpacity(0.0)
        widget.setGraphicsEffect(eff)
        anim = QVariantAnimation(self)
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.setDuration(dur)
        anim.setEasingCurve(QEasingCurve(QEasingCurve.Type.OutCubic))
        old = self._reveals.get(widget)
        self._reveals[widget] = anim
        if old is not None:
            old.stop()

        def step(v):
            if self._reveals.get(widget) is anim:
                eff.setOpacity(float(v))
                self._rise[widget] = (1.0 - float(v)) * rise
                self._place()

        def end():
            if self._reveals.get(widget) is anim:
                self._reveals.pop(widget, None)
                self._rise.pop(widget, None)
                widget.setGraphicsEffect(None)
                self._place()

        anim.valueChanged.connect(step)
        anim.finished.connect(end)
        QTimer.singleShot(delay, lambda: anim.start() if self._reveals.get(widget) is anim else None)

    def _reveal_visible(self, base=0):
        order = [self.lbl_title] + [wd for wd in self._dynamic if wd.isVisible()]
        for i, wd in enumerate(order):
            self._reveal(wd, base + i * 70)

    def play_intro(self):
        anim = QVariantAnimation(self)
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.setDuration(1100)
        anim.setEasingCurve(QEasingCurve(QEasingCurve.Type.OutCubic))
        anim.valueChanged.connect(lambda v: setattr(self, "_logo_reveal", float(v)))
        anim.start()
        self._intro_anim = anim
        self._reveal_visible(base=260)
        for wd in (self.lbl_handle, self.lbl_version, self.btn_lang, self.btn_min, self.btn_close):
            self._reveal(wd, 900, dur=700, rise=0)

    # ---- state / status
    def set_status(self, text, error=True):
        self.lbl_status.setStyleSheet(f"background:transparent;color:{'#ff9b9b' if error else '#d6d6d6'};")
        self._status_raw = text
        self.lbl_status.setText(tr(text))
        if error and text:
            self._shake()

    def _set_inputs_enabled(self, on):
        for wd in (self.email, self.pw, self.invite, self.btn_primary, self.btn_create, self.btn_forgot, self.btn_back,
                   *self._social_buttons):
            wd.setEnabled(on)

    def _busy(self, text):
        self._busy_flag = True
        self.set_status(text, error=False)
        self._set_inputs_enabled(False)

    def _idle(self):
        self._busy_flag = False
        if self.state in ("form", "create", "forgot", "dl_error"):
            self._set_inputs_enabled(True)

    def _apply_state(self):
        visible = {
            "form": (self.lbl_email, self.lbl_pw, self.email, self.pw, self.btn_create, self.btn_forgot,
                     self.btn_primary, self.lbl_status, *self._social_buttons),
            "downloading": (self.progress,),
            "launching": (self.progress,),
            "create": (self.lbl_email, self.lbl_pw, self.email, self.pw, self.lbl_invite, self.invite,
                       self.btn_back, self.btn_primary, self.lbl_status, *self._social_buttons),
            "forgot": (self.lbl_email, self.email, self.btn_back, self.btn_primary, self.lbl_status),
            "dl_error": (self.btn_primary, self.lbl_status),
            "banned": (),
        }[self.state]
        for wd in self._dynamic:
            wd.setVisible(wd in visible)
        self._move_item(self.lbl_status, 796 if self.state == "create" else 744, 30 if self.state == "create" else 36)
        self.btn_primary.setText(tr({"dl_error": "Retry", "create": "Create Account",
                                     "forgot": "Send reset link"}.get(self.state, "Sign in")))
        self.lbl_title.setText(tr(TITLES[self.state]))
        self.lbl_email.setText(tr("Email Address"))
        self.lbl_pw.setText(tr("Password"))
        self.lbl_invite.setText(tr("Invite Code"))
        self.invite.setPlaceholderText(tr("Required to create an account"))
        self.btn_create.setText(tr("Create Account"))
        self.btn_forgot.setText(tr("Forgot Password?"))
        self.btn_back.setText(tr("Back to sign in"))
        self.btn_lang.setText(LANGS[LANG])
        al = (Qt.AlignmentFlag.AlignRight if LANG == "ar" else Qt.AlignmentFlag.AlignLeft) | Qt.AlignmentFlag.AlignVCenter
        for lab in (self.lbl_email, self.lbl_pw, self.lbl_invite):
            lab.setAlignment(al)
        self.lbl_status.setText(tr(getattr(self, "_status_raw", "")))

    def on_language(self):
        global LANG
        LANG = "ar" if LANG == "en" else "en"
        save_language(LANG)
        self._apply_state()
        self.relayout()
        self.progress.update()

    def _go(self, state):
        if state in ("downloading", "launching") and self.state not in ("downloading", "launching"):
            self._ncz_logo = ncz_logo_pixmap(self._logo)
            self._fact, self._fact_t0 = lc_next_fact(), self._t
        self.state = state
        self._timer.setInterval(16 if state in ("downloading", "launching") else 33)     # smooth spin while loading
        self._apply_state()
        self.relayout()
        self._reveal_visible()

    # ---- background jobs
    def _run(self, job, on_done):
        self._worker = Worker(job, self)
        self._worker.done.connect(on_done)
        self._worker.failed.connect(self._on_failed)
        self._worker.start()

    def _on_failed(self, message):
        self._idle()
        self.set_status(message)

    # ---- sign in / create account
    def _read_form(self, create):
        email, pw = self.email.text().strip(), self.pw.text()
        if not email or "@" not in email:
            self.set_status("Enter a valid email address.")
            return None
        if not pw or (create and len(pw) < 6):
            self.set_status("Password must be at least 6 characters." if create else "Enter your password.")
            return None
        return email, pw

    def on_primary(self):
        if self.state == "form":
            self.on_sign_in()
        elif self.state == "create":
            self.do_create()
        elif self.state == "forgot":
            self.do_forgot()
        elif self.state == "dl_error":
            self.start_download()

    def on_sign_in(self):
        creds = self._read_form(create=False)
        if not creds:
            return
        email, pw = creds
        global user_email
        user_email = email

        def proceed():
            self._busy("Signing in...")

            def job():
                r = fb_auth(email, pw, create=False)
                r["exists"] = db_profile_exists(r["uid"], r["token"])
                return r

            self._run(job, self._signed_in)

        self._new_account_gate(proceed, strict=False, action="sign in to")      # banned Discord id -> ban

    def _signed_in(self, r):
        if r["exists"]:
            self._let_pass(r["account"])             # already in the database -> straight through
            return
        code, created = r.get("invite_code", ""), r.get("created", False)
        if r.get("discord_id"):                      # signed up with Discord: already checked against the ban list
            self._register_profile(r, code, created)
            return
        # signed in, but no database record: this is a brand-new account, so it goes through the Discord check
        self._new_account_gate(lambda: self._register_profile(r, code, created))

    def _register_profile(self, r, code="", created=False):
        self._busy("Setting up your account...")

        def job():
            if not approve_account(r["uid"], r["token"], code):
                if created:                      # made just now for this invite code: don't leave it behind
                    try:
                        fb_delete_account(r["token"])
                    except CloudError:
                        pass
                return None                      # not preapproved and no valid invite code
            if WRITE_PROFILE_FOR_NEW_ACCOUNTS:
                if r.get("discord_id"):          # signed up with Discord: take over its username and picture
                    db_create_profile(r["uid"], r["token"], discord_profile_name(r.get("discord_username")),
                                      discord_avatar_png(r.get("discord_avatar")) if r.get("discord_avatar") else None)
                else:
                    db_create_profile(r["uid"], r["token"])
            return r["account"]

        self._run(job, lambda account: self._registered(r, account, code, created))

    def _registered(self, r, account, code, created=False):
        if account:
            self._let_pass(account)
            return
        self._idle()
        if created:                                  # the account was removed again: no popup, just say why
            self.set_status("That invite code isn't valid or was already used.")
            return
        text = "Creating an account needs an invite code (or a preapproved email).\nEnter your invite code:"
        if code:
            text = "That invite code isn't valid or was already used.\n\n" + text
        code, ok = QInputDialog.getText(self, "Invite code", text)
        if ok and code.strip():
            self._register_profile(r, code.strip())
        else:
            self.set_status("You need an invite code or a preapproved email to create an account.")

    def on_social(self, name):
        global user_email
        cfg = _provider_cfg(name)
        if not cfg["client_id"]:
            self.set_status(f"{cfg['label']} sign-in isn't set up yet.")
            return
        if name == "discord" and not DISCORD_AUTH_ENDPOINT:
            self.set_status("Discord sign-in isn't set up yet.")
            return
        if self.state == "create":                       # Create Account screen: valid code BEFORE the browser opens
            self._require_invite(lambda code: self._start_social(name, cfg, code))
        else:
            self._start_social(name, cfg, "")

    def _start_social(self, name, cfg, code):
        global user_email
        user_email = f"{cfg['label']} sign-in"          # shown in the ban alert until the real email is known
        _oauth_cancel.clear()

        def proceed():
            self._busy(f"Finish signing in with {cfg['label']} in your browser...")

            def job():
                r = social_sign_in(name, _oauth_cancel)
                r["exists"] = db_profile_exists(r["uid"], r["token"])
                r["invite_code"], r["created"] = code, bool(code)
                return r

            self._run(job, self._social_signed_in)

        self._new_account_gate(proceed, strict=False, action="sign in to")      # banned Discord id -> ban

    def _social_signed_in(self, r):
        global user_email
        if r["account"].get("email"):
            user_email = r["account"]["email"]
        did = r.get("discord_id")
        if did and did in BANNED_DISCORD_IDS:            # Discord sign-in: the id is known, no desktop app needed
            self._busy_flag = False
            self.ban(did, action="sign in to")
            return
        self._signed_in(r)                               # same path as email/password: profile check, Discord gate for new accounts

    def _require_invite(self, on_ok):
        """Create Account screen: the invite code is checked first; on_ok(code) only runs for a valid, unused code."""
        code = self.invite.text().strip()
        if not code:
            self.set_status("Enter your invite code.")
            self.invite.setFocus()
            return
        self._busy("Checking invite code...")
        self._run(lambda: invite_status(code), lambda st: self._invite_checked(st, code, on_ok))

    def _invite_checked(self, st, code, on_ok):
        if st == "ok":
            on_ok(code)
            return
        self._idle()
        self.set_status({"used": "That invite code was already used.",
                         "unknown": "Couldn't verify the invite code (the database rules don't allow the invite check)."
                         }.get(st, "That invite code isn't valid."))
        self.invite.setFocus()

    def _pw_enter(self):
        if self.state == "create":
            self.invite.setFocus()
        else:
            self.on_primary()

    def _email_enter(self):
        if self.state == "forgot":
            self.on_primary()
        else:
            self.pw.setFocus()

    def on_create(self):
        self.set_status("")
        self._go("create")

    def on_back(self):
        self.set_status("")
        self._go("form")

    def do_create(self):
        creds = self._read_form(create=True)
        if not creds:
            return
        email, pw = creds
        global user_email
        user_email = email

        def with_code(code):
            def after_check():
                self._busy("Creating your account...")
                self._run(lambda: fb_auth(email, pw, create=True),
                          lambda r: self._register_profile(r, code, True))     # claims the code right after sign-up

            self._new_account_gate(after_check)          # the Discord check also happens before the account exists

        self._require_invite(with_code)                  # invalid / used code -> nothing is created

    def _new_account_gate(self, on_ok, strict=True, action="make an account in"):
        self._busy("Checking...")
        self._run(lambda: discord_check(strict), lambda r: self._gate_result(r, on_ok, action))

    def _gate_result(self, r, on_ok, action="make an account in"):
        if r["status"] == "banned":
            self._busy_flag = False
            self.ban(r["user_id"], action=action)
        elif r["status"] == "error":
            self._idle()
            self.set_status(r["message"])
        else:
            on_ok()

    def on_forgot(self):
        self.set_status("")
        self._go("forgot")

    def do_forgot(self):
        email = self.email.text().strip()
        if not email or "@" not in email:
            self.set_status("Enter the email address of your account.")
            return

        def done(_r):
            self._idle()
            self.set_status("If an account exists for that email, a reset link is on its way.", error=False)

        def proceed():
            self._busy("Sending reset email...")
            self._run(lambda: fb_send_reset(email), done)

        self._new_account_gate(proceed, strict=False, action="send a password reset from")

    def _let_pass(self, account):
        try:
            save_account(account)                    # same account.json as main.py -> the launcher opens signed in
        except OSError:
            pass
        self.pw.clear()
        self.invite.clear()
        self._busy_flag = False
        self.set_status("")
        if install_complete():
            self.launch_now()
        else:
            self.start_download()

    # ---- download + launch
    def start_download(self, entries=None):
        self._busy_flag = False
        self._update_only = entries is not None            # an assets update (launcher already installed)
        self.set_status("")
        self.progress.value = self.progress.shown = 0.0
        self.progress.text = "Connecting to NCZ file hosting..."
        self._go("downloading")
        if entries is None:
            # full install: get the file list first (off the GUI thread), so the Big Picture question can be asked
            # before anything is downloaded
            self._lw = Worker(list_launcher_files, self)
            self._lw.done.connect(lambda ents: self._begin_download(ents, True))
            self._lw.failed.connect(self._on_download_failed)
            self._lw.start()
        else:
            self._begin_download(entries, False)

    def _ask_bigpicture(self, entries):
        """If the files to download include the Big Picture startup gif / wav and they aren't on this PC yet, asks
        whether to download NCZ Big Picture Utilities. Returns the entries to really download (without those files
        when the answer is No)."""
        bp = [e for e in entries if _is_bigpicture(e[0])]
        if not bp:
            return entries
        def dest(p):
            return os.path.normpath(os.path.join(INSTALL_DIR, *p.split("/")))
        if all(os.path.exists(dest(e[0])) for e in bp):
            return entries                                  # already installed: just updated like any other file
        if bigpicture_declined():
            return [e for e in entries if not _is_bigpicture(e[0])]   # said No earlier: don't ask on every start
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Question)
        box.setWindowTitle("NCZ Big Picture Utilities")
        box.setText(f"Do you want to download {BIGPICTURE_TEXT}?")
        box.setInformativeText("Choose No to continue without them.")
        box.setStandardButtons(QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No)
        box.setDefaultButton(QMessageBox.StandardButton.Yes)
        if box.exec() == QMessageBox.StandardButton.Yes:
            set_bigpicture_declined(False)
            return entries
        set_bigpicture_declined(True)
        return [e for e in entries if not _is_bigpicture(e[0])]

    def _begin_download(self, entries, full):
        entries = self._ask_bigpicture(entries)
        if not entries and not full:
            self.launch_now()                               # an update that only had the declined files: nothing to do
            return
        self.progress.text = "Connecting to NCZ file hosting..."
        self._dl = DownloadWorker(self, entries, full)
        self._dl.progress.connect(self._on_progress)
        self._dl.done.connect(self._on_downloaded)
        self._dl.failed.connect(self._on_download_failed)
        self._dl.start()

    def _on_progress(self, frac, text):
        self.progress.value = frac
        self.progress.text = text

    def _on_downloaded(self):
        self.progress.value = 1.0
        self.progress.text = "Download complete"
        QTimer.singleShot(650, self.launch_now)

    def _on_download_failed(self, message):
        if getattr(self, "_update_only", False):
            self.launch_now()                               # the launcher is already installed: don't block it on an asset update
            return
        self._go("dl_error")
        self._idle()
        self.set_status(message)

    def launch_now(self):
        self.progress.value = 1.0
        self.progress.text = ""
        if self.state != "launching":
            self._go("launching")

        def go():
            try:
                launch_launcher()
            except Exception as e:
                self._go("dl_error")
                self._idle()
                self.set_status(f"Couldn't start main.py: {e}")
                return
            QApplication.quit()

        QTimer.singleShot(900, go)

    # ---- ban
    def ban(self, discord_id, notify=True, action="make an account in"):
        self._set_inputs_enabled(False)
        self._go("banned")
        if notify:
            write_ban_flag(discord_id)
            self._webhook_thread = threading.Thread(target=send_ban_webhook, args=(discord_id, action), daemon=True)
            self._webhook_thread.start()
        QTimer.singleShot(BAN_CLOSE_DELAY_MS, self._quit_banned)

    def _quit_banned(self):
        if self._webhook_thread is not None:
            self._webhook_thread.join(timeout=6)     # let the alert finish sending before closing
        QApplication.quit()


def main():
    # signed in and installed: skip the window completely and open the launcher
    changed = []
    enforce_resignin()                                # first start after an update: sign in again
    if not is_flagged_banned() and load_account() and install_complete():
        # silent: new or modified files in assets/, plus main.py and the other scripts when Automatic Updates is on
        # (empty when offline)
        changed = list_asset_updates(include_scripts=auto_update_on())
        if not changed:
            try:
                launch_launcher()
                return
            except Exception:
                pass                                  # couldn't start it -> fall through to the window
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    ensure_fonts()                                    # SF Pro / SF Arabic first, then the sign-in screen
    win = LoginWindow()
    win.show()
    win.play_intro()
    if is_flagged_banned():                           # banned earlier: no sign-in, just the message and close
        QTimer.singleShot(0, lambda: win.ban(None, notify=False))
    elif load_account():                              # signed in but the launcher isn't downloaded (yet), or assets changed
        QTimer.singleShot(0, lambda: win.start_download(changed or None))
    sys.exit(app.exec())

_old_init = LoginWindow.__init__
def _new_init(self):
    _old_init(self)
    self.setWindowTitle("NCZ Games Launcher Registration")
    self.setWindowIcon(QIcon(theme_icon_path() or os.path.join(ASSETS_DIR, "icon.png")))
LoginWindow.__init__ = _new_init


if __name__ == "__main__":
    main()
