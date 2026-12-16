#!/usr/bin/env python3
"""
Cross-Platform Webcam Privacy Shield (Final Hardened Edition)
- OS Support: Windows & Linux (Zero third-party pip packages; optional psutil boost)
- Fast native Windows hardware lock via pnputil.exe (XML-parsed, zero PowerShell timeout)
- Persistent DPAPI-encrypted (Windows) / 0600-restricted (Linux) first-time email setup
- Authenticated localhost IPC so closing GUI hides to background while shield stays active
- External anti-tamper watchdog supervisor with in-memory stdin credential passing
- Monitored script/process stop alerts across terminal, GUI, and privilege escalation
"""

import atexit
import base64
import ctypes
import ctypes.wintypes
import datetime
import glob
import json
import os
import platform
import secrets
import signal
import smtplib
import socket
import ssl
import subprocess
import sys
import threading
import time
import tkinter as tk
import xml.etree.ElementTree as ET
from email.message import EmailMessage
from tkinter import colorchooser, filedialog, messagebox, simpledialog

try:
    import psutil  # type: ignore
except ImportError:
    psutil = None

IS_WINDOWS = platform.system() == "Windows"
IS_LINUX = platform.system() == "Linux"

if IS_WINDOWS:
    import winreg

CONSENT_PATH = r"SOFTWARE\Microsoft\Windows\CurrentVersion\CapabilityAccessManager\ConsentStore\webcam"
NON_PACKAGED_PATH = CONSENT_PATH + r"\NonPackaged"
MAX_IMAGE_BYTES = 5 * 1024 * 1024  # 5 MB limit
IPC_PORT = 49159
VIRTUAL_CAMERA_WIDTH = 640
VIRTUAL_CAMERA_HEIGHT = 480
VIRTUAL_CAMERA_FPS = 30


def _get_app_dir() -> str:
    """Returns a persistent OS-specific directory for configuration and IPC token storage."""
    if IS_WINDOWS:
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
        path = os.path.join(base, "WebcamPrivacyShield")
    else:
        base = os.environ.get("XDG_CONFIG_HOME") or os.path.join(os.path.expanduser("~"), ".config")
        path = os.path.join(base, "webcam_privacy_shield")
    os.makedirs(path, exist_ok=True)
    return path


def _get_resource_path(filename: str) -> str:
    """Finds bundled assets (e.g., shield.ico) in both normal Python and PyInstaller --onefile mode."""
    base_path = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base_path, filename)


def _sanitize_header(text: str) -> str:
    """Strips CR/LF characters to prevent SMTP header injection."""
    return text.replace("\r", " ").replace("\n", " ").strip()


def _get_or_create_ipc_token() -> str:
    """Creates a per-user secret token so unauthorized local processes cannot spoof IPC commands."""
    token_path = os.path.join(_get_app_dir(), "ipc.token")
    if os.path.isfile(token_path):
        try:
            with open(token_path, "r", encoding="utf-8") as f:
                existing = f.read().strip()
            if len(existing) >= 32:
                return existing
        except OSError:
            pass

    token = secrets.token_hex(32)
    try:
        with open(token_path, "w", encoding="utf-8") as f:
            f.write(token)
        if not IS_WINDOWS:
            os.chmod(token_path, 0o600)
    except OSError:
        pass
    return token


# ==============================================================================
# WINDOWS DPAPI ENCRYPTION HELPERS (Protects saved SMTP credentials on disk)
# ==============================================================================
class _DATA_BLOB(ctypes.Structure):
    _fields_ = [("cbData", ctypes.wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]


def _dpapi_encrypt(raw_bytes: bytes) -> str:
    if not IS_WINDOWS:
        return base64.b64encode(raw_bytes).decode("ascii")
    blob_in = _DATA_BLOB(len(raw_bytes), ctypes.create_string_buffer(raw_bytes, len(raw_bytes)))
    blob_out = _DATA_BLOB()
    if ctypes.windll.crypt32.CryptProtectData(
        ctypes.byref(blob_in), "WebcamShieldCfg", None, None, None, 0x01, ctypes.byref(blob_out)
    ):
        try:
            encrypted = ctypes.string_at(blob_out.pbData, blob_out.cbData)
            return base64.b64encode(encrypted).decode("ascii")
        finally:
            ctypes.windll.kernel32.LocalFree(blob_out.pbData)
    raise RuntimeError("Windows DPAPI encryption failed.")


def _dpapi_decrypt(b64_str: str) -> bytes:
    raw_enc = base64.b64decode(b64_str.encode("ascii"))
    if not IS_WINDOWS:
        return raw_enc
    blob_in = _DATA_BLOB(len(raw_enc), ctypes.create_string_buffer(raw_enc, len(raw_enc)))
    blob_out = _DATA_BLOB()
    if ctypes.windll.crypt32.CryptUnprotectData(
        ctypes.byref(blob_in), None, None, None, None, 0x01, ctypes.byref(blob_out)
    ):
        try:
            return ctypes.string_at(blob_out.pbData, blob_out.cbData)
        finally:
            ctypes.windll.kernel32.LocalFree(blob_out.pbData)
    raise RuntimeError("Windows DPAPI decryption failed.")


# ==============================================================================
# PERSISTENT EMAIL ALERT ENGINE
# ==============================================================================
class EmailAlertManager:
    def __init__(self):
        self.config_file = os.path.join(_get_app_dir(), "shield_email.cfg")
        self.smtp_server = "smtp.gmail.com"
        self.smtp_port = 465
        self.sender_email = ""
        self.sender_password = ""
        self.owner_email = ""
        self._lock = threading.Lock()
        self._last_sent = {}

        self._load_from_disk()

    def _load_from_disk(self):
        if not os.path.isfile(self.config_file):
            return
        try:
            with open(self.config_file, "r", encoding="utf-8") as f:
                stored = f.read().strip()
            decrypted_json = _dpapi_decrypt(stored).decode("utf-8")
            self.load_credentials_json(decrypted_json, persist=False)
        except Exception as e:
            print(f"[Config Warning] Could not load saved email config: {e}", file=sys.stderr)

    def _save_to_disk(self):
        try:
            payload = self.export_credentials_json().encode("utf-8")
            protected = _dpapi_encrypt(payload)
            with open(self.config_file, "w", encoding="utf-8") as f:
                f.write(protected)
            if not IS_WINDOWS:
                os.chmod(self.config_file, 0o600)
        except Exception as e:
            print(f"[Config Error] Could not save email config: {e}", file=sys.stderr)

    def configure(self, server: str, port: int, sender: str, password: str, owner: str, persist: bool = True):
        with self._lock:
            self.smtp_server = server.strip()
            self.smtp_port = int(port)
            self.sender_email = sender.strip()
            self.sender_password = password.strip()
            self.owner_email = owner.strip()
        if persist and self.is_configured():
            self._save_to_disk()

    def export_credentials_json(self) -> str:
        with self._lock:
            return json.dumps({
                "server": self.smtp_server,
                "port": self.smtp_port,
                "sender": self.sender_email,
                "password": self.sender_password,
                "owner": self.owner_email,
            })

    def load_credentials_json(self, raw_json: str, persist: bool = False):
        data = json.loads(raw_json)
        self.configure(
            server=data.get("server", "smtp.gmail.com"),
            port=int(data.get("port", 465)),
            sender=data.get("sender", ""),
            password=data.get("password", ""),
            owner=data.get("owner", ""),
            persist=persist,
        )

    def is_configured(self) -> bool:
        with self._lock:
            return bool(self.smtp_server and self.sender_email and self.sender_password and self.owner_email)

    def send_alert(self, event_type: str, details: str, blocking: bool = False, cooldown: int = 30):
        if not self.is_configured():
            return False

        now = time.time()
        with self._lock:
            last = self._last_sent.get(event_type, 0)
            if cooldown > 0 and (now - last) < cooldown:
                return False
            self._last_sent[event_type] = now

        if blocking:
            return self._deliver_smtp(event_type, details)

        threading.Thread(target=self._deliver_smtp, args=(event_type, details), daemon=True).start()
        return True

    def _deliver_smtp(self, event_type: str, details: str) -> bool:
        with self._lock:
            server_host = self.smtp_server
            server_port = self.smtp_port
            sender = self.sender_email
            password = self.sender_password
            owner = self.owner_email

        try:
            hostname = _sanitize_header(socket.gethostname())
            safe_event = _sanitize_header(event_type)
            timestamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S %Z")

            msg = EmailMessage()
            msg["Subject"] = f"[SECURITY ALERT] {safe_event} on {hostname}"
            msg["From"] = _sanitize_header(sender)
            msg["To"] = _sanitize_header(owner)
            msg.set_content(
                f"WEBCAM PRIVACY SHIELD - SECURITY NOTIFICATION\n"
                f"------------------------------------------------------------\n"
                f"Event Type : {safe_event}\n"
                f"Device Host: {hostname} ({platform.system()} {platform.release()})\n"
                f"Timestamp  : {timestamp}\n"
                f"Details    : {details}\n"
                f"------------------------------------------------------------\n"
                f"If you did not authorize this action, inspect your system immediately.\n"
            )

            context = ssl.create_default_context()
            if server_port == 465:
                with smtplib.SMTP_SSL(server_host, server_port, context=context, timeout=10) as server:
                    server.login(sender, password)
                    server.send_message(msg)
            else:
                with smtplib.SMTP(server_host, server_port, timeout=10) as server:
                    server.ehlo()
                    server.starttls(context=context)
                    server.ehlo()
                    server.login(sender, password)
                    server.send_message(msg)
            return True
        except Exception as e:
            print(f"[Email Alert Error] {e}", file=sys.stderr)
            return False


# ==============================================================================
# MONITORED SCRIPT / PROCESS STOP DETECTOR (Terminal / GUI / Privilege Escalation)
# ==============================================================================
class ProcessStopMonitor:
    """Monitors scripts/processes by pattern or PID and alerts when they stop."""

    def __init__(self, mailer: EmailAlertManager, targets_file: str | None = None):
        self.mailer = mailer
        self.targets_file = targets_file or os.path.join(_get_app_dir(), "monitored_processes.json")
        self._lock = threading.Lock()
        self.targets: list[dict] = []
        self._active_pids: dict[str, set[int]] = {}
        self._load_targets()

    def _load_targets(self):
        if not os.path.isfile(self.targets_file):
            return
        try:
            with open(self.targets_file, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                with self._lock:
                    self.targets = [t for t in data if isinstance(t, dict) and (t.get("pattern") or t.get("pid"))]
        except Exception:
            pass

    def _save_targets(self):
        try:
            with self._lock:
                snapshot = list(self.targets)
            with open(self.targets_file, "w", encoding="utf-8") as f:
                json.dump(snapshot, f, indent=2)
            if not IS_WINDOWS:
                os.chmod(self.targets_file, 0o600)
        except Exception:
            pass

    def add_target(self, pattern: str = "", pid: int | None = None, persist: bool = True):
        clean_pat = pattern.strip()
        if not clean_pat and pid is None:
            return
        item = {
            "id": secrets.token_hex(4),
            "pattern": clean_pat,
            "pid": int(pid) if pid is not None else None,
        }
        with self._lock:
            self.targets.append(item)
        if persist:
            self._save_targets()

    def clear_targets(self, persist: bool = True):
        with self._lock:
            self.targets.clear()
            self._active_pids.clear()
        if persist:
            self._save_targets()

    def list_targets(self) -> list[dict]:
        with self._lock:
            return [dict(t) for t in self.targets]

    def load_targets_json(self, raw_json: str, persist: bool = False):
        try:
            data = json.loads(raw_json)
            if isinstance(data, list):
                with self._lock:
                    self.targets = [t for t in data if isinstance(t, dict) and (t.get("pattern") or t.get("pid"))]
                if persist:
                    self._save_targets()
        except Exception:
            pass

    def _enumerate_processes(self) -> list[dict]:
        procs: list[dict] = []
        if psutil is not None:
            for p in psutil.process_iter(attrs=["pid", "name", "cmdline", "exe"]):
                try:
                    info = p.info
                    procs.append({
                        "pid": int(info["pid"]),
                        "name": str(info.get("name") or ""),
                        "exe": str(info.get("exe") or ""),
                        "cmdline": " ".join(info.get("cmdline") or []),
                    })
                except (psutil.NoSuchProcess, psutil.AccessDenied, TypeError, ValueError):
                    continue
            return procs

        if IS_LINUX:
            for pid_dir in glob.glob("/proc/[0-9]*"):
                try:
                    pid = int(os.path.basename(pid_dir))
                    with open(os.path.join(pid_dir, "cmdline"), "rb") as f:
                        cmd = f.read().replace(b"\x00", b" ").decode("utf-8", errors="ignore").strip()
                    exe_path = ""
                    try:
                        exe_path = os.readlink(os.path.join(pid_dir, "exe"))
                    except OSError:
                        pass
                    name = os.path.basename(exe_path) or (cmd.split()[0] if cmd else "")
                    procs.append({"pid": pid, "name": name, "exe": exe_path, "cmdline": cmd})
                except (OSError, ValueError):
                    continue
            return procs

        if IS_WINDOWS:
            try:
                res = subprocess.run(
                    ["tasklist.exe", "/FO", "CSV", "/NH"],
                    capture_output=True,
                    text=True,
                    shell=False,
                    timeout=6,
                    creationflags=subprocess.CREATE_NO_WINDOW,
                )
                for line in res.stdout.splitlines():
                    cols = [c.strip('"') for c in line.split('","')]
                    if len(cols) >= 2:
                        try:
                            pid = int(cols[1].replace(",", ""))
                            procs.append({"pid": pid, "name": cols[0], "exe": cols[0], "cmdline": cols[0]})
                        except ValueError:
                            continue
            except Exception:
                pass
        return procs

    @staticmethod
    def _classify_context(procs: list[dict]) -> str:
        notes: list[str] = []
        euid = getattr(os, "geteuid", lambda: None)()
        if euid == 0:
            notes.append("monitor running with root privileges (euid=0)")

        for p in procs:
            hay = f"{p.get('name', '')} {p.get('cmdline', '')}".lower()
            if any(tok in hay for tok in ("sudo", "pkexec", "su ", "runas", "doas")):
                notes.append(f"privilege helper active: {p.get('cmdline') or p.get('name')} (PID {p.get('pid')})")
            if any(tok in hay for tok in ("taskmgr", "gnome-system-monitor", "ksysguard", "plasma-systemmonitor", "xfce4-taskmanager")):
                notes.append(f"GUI task/system monitor active: {p.get('name')} (PID {p.get('pid')})")

        if not notes:
            return "Stopped via terminal signal/kill, GUI close, or session/privilege boundary."
        return " | ".join(notes)

    def check_once(self):
        with self._lock:
            targets_snapshot = list(self.targets)
        if not targets_snapshot:
            return

        procs = self._enumerate_processes()
        context_summary = self._classify_context(procs)

        for target in targets_snapshot:
            tid = target.get("id", target.get("pattern", ""))
            pat = (target.get("pattern") or "").strip()
            fixed_pid = target.get("pid")

            matched: set[int] = set()
            for p in procs:
                pid = p["pid"]
                if fixed_pid is not None and pid == fixed_pid:
                    matched.add(pid)
                elif pat:
                    haystack = f"{p.get('name', '')} {p.get('exe', '')} {p.get('cmdline', '')}".lower()
                    if pat.lower() in haystack:
                        matched.add(pid)

            prev = self._active_pids.get(tid, set())
            if matched:
                self._active_pids[tid] = matched
            elif prev or (fixed_pid is not None and not _is_pid_alive(int(fixed_pid))):
                gone_pids = sorted(prev) if prev else ([int(fixed_pid)] if fixed_pid else [])
                self._active_pids[tid] = set()
                label = pat or f"PID {fixed_pid}"
                self.mailer.send_alert(
                    event_type="SCRIPT / PROCESS STOPPED",
                    details=(
                        f"Monitored target '{label}' stopped. Previous PID(s): {gone_pids}. "
                        f"Context: {context_summary}"
                    ),
                    blocking=False,
                    cooldown=20,
                )


# ==============================================================================
# OS HARDWARE & REGISTRY CONTROLS (Fast Native pnputil + Registry)
# ==============================================================================
def is_admin() -> bool:
    try:
        if IS_WINDOWS:
            return ctypes.windll.shell32.IsUserAnAdmin() != 0
        return os.geteuid() == 0
    except Exception:
        return False


def _find_system_binary(candidates):
    for path in candidates:
        if os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return None


def _get_system_pnputil() -> str:
    """Returns verified full path to native Windows pnputil.exe (fast C binary, zero PowerShell hang)."""
    sys_root = os.environ.get("SystemRoot", r"C:\Windows")
    for sub in ("Sysnative", "System32"):
        candidate = os.path.join(sys_root, sub, "pnputil.exe")
        if os.path.isfile(candidate):
            return candidate
    raise FileNotFoundError("Windows pnputil.exe not found.")


def _extract_pnp_instance_ids(pnputil: str, dev_class: str):
    """Enumerates PnP device Instance IDs using XML output (locale-independent) with text fallback."""
    instance_ids = []
    xml_res = subprocess.run(
        [pnputil, "/enum-devices", "/class", dev_class, "/format", "xml"],
        capture_output=True,
        text=True,
        shell=False,
        timeout=8,
        creationflags=subprocess.CREATE_NO_WINDOW if IS_WINDOWS else 0,
    )
    if xml_res.returncode == 0 and "<" in xml_res.stdout:
        try:
            root = ET.fromstring(xml_res.stdout)
            for elem in root.iter():
                if elem.tag.lower().endswith("instanceid") and elem.text:
                    val = elem.text.strip()
                    if val and val not in instance_ids:
                        instance_ids.append(val)
            if instance_ids:
                return instance_ids
        except ET.ParseError:
            pass

    # Fallback for older Windows builds without /format xml
    txt_res = subprocess.run(
        [pnputil, "/enum-devices", "/class", dev_class],
        capture_output=True,
        text=True,
        shell=False,
        timeout=8,
        creationflags=subprocess.CREATE_NO_WINDOW if IS_WINDOWS else 0,
    )
    for line in txt_res.stdout.splitlines():
        line_stripped = line.strip()
        if line_stripped.lower().startswith("instance id:"):
            val = line_stripped.split(":", 1)[1].strip()
            if val and val not in instance_ids:
                instance_ids.append(val)
    return instance_ids


def _toggle_windows_pnp_cameras(block: bool):
    """Disables or enables Camera & Image PnP devices in milliseconds via pnputil.exe."""
    pnputil = _get_system_pnputil()
    action_flag = "/disable-device" if block else "/enable-device"
    toggled = 0
    errors = []

    seen_ids = set()
    for dev_class in ("Camera", "Image"):
        for instance_id in _extract_pnp_instance_ids(pnputil, dev_class):
            if instance_id in seen_ids:
                continue
            seen_ids.add(instance_id)

            act_res = subprocess.run(
                [pnputil, action_flag, instance_id],
                capture_output=True,
                text=True,
                shell=False,
                timeout=8,
                creationflags=subprocess.CREATE_NO_WINDOW if IS_WINDOWS else 0,
            )
            # 0 = ERROR_SUCCESS, 3010 = ERROR_SUCCESS_REBOOT_REQUIRED (device state updated)
            if act_res.returncode in (0, 3010):
                toggled += 1
            else:
                err_msg = (act_res.stderr or act_res.stdout).strip()
                if err_msg:
                    errors.append(err_msg)

    return toggled, errors


def _scan_windows_subkeys(root_hive, base_path, wow_flag, results):
    try:
        with winreg.OpenKey(root_hive, base_path, 0, winreg.KEY_READ | wow_flag) as parent:
            idx = 0
            while True:
                try:
                    sub_name = winreg.EnumKey(parent, idx)
                    idx += 1
                except OSError:
                    break

                if sub_name.lower() == "nonpackaged":
                    continue

                try:
                    with winreg.OpenKey(parent, sub_name, 0, winreg.KEY_READ | wow_flag) as app_key:
                        start_time, _ = winreg.QueryValueEx(app_key, "LastUsedTimeStart")
                        stop_time, _ = winreg.QueryValueEx(app_key, "LastUsedTimeStop")
                        if isinstance(start_time, int) and isinstance(stop_time, int):
                            if start_time > 0 and stop_time == 0:
                                results.add(sub_name.replace("#", "\\"))
                except OSError:
                    continue
    except OSError:
        pass


def get_active_webcam_processes():
    if IS_WINDOWS:
        active_apps = set()
        for hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
            for wow_flag in (winreg.KEY_WOW64_64KEY, winreg.KEY_WOW64_32KEY):
                _scan_windows_subkeys(hive, NON_PACKAGED_PATH, wow_flag, active_apps)
                _scan_windows_subkeys(hive, CONSENT_PATH, wow_flag, active_apps)
        return sorted(active_apps)

    if IS_LINUX:
        active_apps = set()
        for fd_link in glob.glob("/proc/[0-9]*/fd/*"):
            try:
                target = os.readlink(fd_link)
                if target.startswith("/dev/video"):
                    pid = fd_link.split("/")[2]
                    exe_path = os.readlink(f"/proc/{pid}/exe")
                    active_apps.add(f"{exe_path} (PID {pid})")
            except OSError:
                continue
        return sorted(active_apps)

    return []


def set_camera_state(block: bool):
    if IS_WINDOWS:
        value = "Deny" if block else "Allow"
        for wow_flag in (winreg.KEY_WOW64_64KEY, winreg.KEY_WOW64_32KEY):
            with winreg.CreateKeyEx(winreg.HKEY_CURRENT_USER, CONSENT_PATH, 0, winreg.KEY_SET_VALUE | wow_flag) as key:
                winreg.SetValueEx(key, "Value", 0, winreg.REG_SZ, value)

        if not is_admin():
            return False, f"User ConsentStore set to '{value}'. Run as Admin for full hardware lock."

        for wow_flag in (winreg.KEY_WOW64_64KEY, winreg.KEY_WOW64_32KEY):
            with winreg.CreateKeyEx(winreg.HKEY_LOCAL_MACHINE, CONSENT_PATH, 0, winreg.KEY_SET_VALUE | wow_flag) as key:
                winreg.SetValueEx(key, "Value", 0, winreg.REG_SZ, value)

        toggled_count, errs = _toggle_windows_pnp_cameras(block)
        if errs and toggled_count == 0:
            return False, f"ConsentStore set to '{value}', hardware warning: {errs[0]}"
        return True, f"ConsentStore set to '{value}' and {toggled_count} camera device(s) updated."

    if IS_LINUX:
        if not is_admin():
            return False, "Root privileges required on Linux. Run with: sudo python3 webcam_shield_alert.py"

        modprobe = _find_system_binary(["/usr/sbin/modprobe", "/sbin/modprobe", "/bin/modprobe"])
        video_nodes = glob.glob("/dev/video*")

        if block:
            mod_ok = False
            if modprobe:
                res = subprocess.run([modprobe, "-r", "uvcvideo"], capture_output=True, text=True, shell=False, timeout=10)
                mod_ok = res.returncode == 0
            for node in video_nodes:
                try:
                    os.chmod(node, 0o000)
                except OSError:
                    pass
            if mod_ok or video_nodes:
                return True, "Linux uvcvideo driver unloaded and /dev/video* nodes locked."
            return False, "No active webcam devices or uvcvideo module found."
        else:
            if modprobe:
                subprocess.run([modprobe, "uvcvideo"], capture_output=True, text=True, shell=False, timeout=10)
            for node in glob.glob("/dev/video*"):
                try:
                    os.chmod(node, 0o660)
                except OSError:
                    pass
            return True, "Linux uvcvideo driver reloaded and /dev/video* permissions restored."

    return False, f"Unsupported OS: {platform.system()}"


# ==============================================================================
# EXTERNAL WATCHDOG SUPERVISOR (Detects SIGKILL / taskkill /F + Script Stops)
# ==============================================================================
def _is_pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if IS_WINDOWS:
        SYNCHRONIZE = 0x00100000
        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        handle = ctypes.windll.kernel32.OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, False, pid)
        if not handle:
            return False
        exit_code = ctypes.c_ulong()
        ctypes.windll.kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code))
        ctypes.windll.kernel32.CloseHandle(handle)
        return exit_code.value == 259
    else:
        try:
            os.kill(pid, 0)
            return True
        except ProcessLookupError:
            return False
        except PermissionError:
            return True


def run_watchdog_mode(parent_pid: int):
    mailer = EmailAlertManager()
    proc_monitor = ProcessStopMonitor(mailer)
    try:
        raw_line = sys.stdin.readline().strip()
        if raw_line:
            packet = json.loads(raw_line)
            if isinstance(packet, dict) and "credentials" in packet:
                mailer.load_credentials_json(json.dumps(packet["credentials"]), persist=False)
                if "targets" in packet:
                    proc_monitor.load_targets_json(json.dumps(packet["targets"]), persist=False)
            else:
                mailer.load_credentials_json(raw_line, persist=False)
    except Exception:
        pass

    while _is_pid_alive(parent_pid):
        proc_monitor.check_once()
        time.sleep(1.0)

    proc_monitor.check_once()
    mailer.send_alert(
        event_type="SHIELD PROCESS TERMINATED / TAMPERED",
        details=(
            f"Main Webcam Shield process (PID {parent_pid}) exited or was forcibly stopped "
            f"(via terminal, GUI task manager, or privilege escalation/session change)."
        ),
        blocking=True,
        cooldown=0,
    )


# ==============================================================================
# AUTHENTICATED SINGLE-INSTANCE BACKGROUND WAKE-UP HELPER
# ==============================================================================
def _wake_existing_instance(ipc_token: str) -> bool:
    """Connects to existing background instance with per-user secret token to restore GUI."""
    try:
        with socket.create_connection(("127.0.0.1", IPC_PORT), timeout=0.5) as sock:
            payload = f"SHOW_GUI:{ipc_token}".encode("utf-8")
            sock.sendall(payload)
            return True
    except OSError:
        return False


# ==============================================================================
# MAIN GUI & BACKGROUND DAEMON CONTROLLER
# ==============================================================================
class WebcamShieldAlertGUI:
    def __init__(self, root, ipc_token: str):
        self.root = root
        self.ipc_token = ipc_token
        os_label = platform.system()
        self.root.title(f"Webcam Privacy Shield ({os_label})")
        self.root.geometry("500x680")
        self.root.resizable(False, False)

        # Apply custom window icon if shield.ico exists
        ico_path = _get_resource_path("shield.ico")
        if IS_WINDOWS and os.path.isfile(ico_path):
            try:
                self.root.iconbitmap(ico_path)
            except Exception:
                pass

        self.mailer = EmailAlertManager()
        self.process_monitor = ProcessStopMonitor(self.mailer)
        self.monitoring = True
        self.busy = False
        self._exit_lock = threading.Lock()
        self.tamper_alert_sent = False
        self.watchdog_proc = None
        self.preview_color = "#121218"
        self.preview_image = None
        self._virtual_camera_lock = threading.Lock()
        self._virtual_frame = None
        self._virtual_camera_thread = None

        self._register_anti_tamper_hooks()
        self._start_ipc_listener()

        # Header
        tk.Label(root, text=f"Webcam Privacy Shield ({os_label})", font=("Arial", 15, "bold")).pack(pady=8)

        priv_text = (
            "Elevated Mode: ACTIVE (Full Hardware/Kernel Lock)"
            if is_admin()
            else "Standard User Mode (Run as Admin/Root for Hardware Lock)"
        )
        priv_color = "#2e7d32" if is_admin() else "#d9534f"
        tk.Label(root, text=priv_text, fg=priv_color, font=("Arial", 9, "bold")).pack(pady=2)

        # Status Indicator
        self.status_var = tk.StringVar(value="Shield Status: READY")
        self.status_label = tk.Label(root, textvariable=self.status_var, font=("Arial", 11, "bold"), fg="#e65100")
        self.status_label.pack(pady=4)

        # Native Preview Canvas
        self.canvas = tk.Canvas(
            root, width=280, height=120, bg=self.preview_color, highlightthickness=1, highlightbackground="#888"
        )
        self.canvas.pack(pady=4)
        self.canvas.create_text(140, 60, text="PRIVACY SHIELD READY", fill="white", font=("Arial", 10, "bold"))
        self.virtual_camera_var = tk.StringVar(value="Virtual camera: Select an image or color to start")
        self.virtual_camera_label = tk.Label(
            root, textvariable=self.virtual_camera_var, font=("Arial", 9), wraplength=470
        )
        self.virtual_camera_label.pack(pady=2)

        # Customization Row
        opt_frame = tk.Frame(root)
        opt_frame.pack(pady=4)
        tk.Button(opt_frame, text="Select PNG/GIF Image", width=18, command=self.select_image).grid(row=0, column=0, padx=6)
        tk.Button(opt_frame, text="Choose Default Color", width=18, command=self.select_color).grid(row=0, column=1, padx=6)

        # Block / Allow Action Buttons
        act_frame = tk.Frame(root)
        act_frame.pack(pady=6)
        self.block_btn = tk.Button(
            act_frame,
            text="Block Camera",
            bg="#c62828",
            fg="white",
            font=("Arial", 10, "bold"),
            width=16,
            command=lambda: self._trigger_toggle(block=True),
        )
        self.block_btn.grid(row=0, column=0, padx=8)

        self.allow_btn = tk.Button(
            act_frame,
            text="Allow Camera",
            bg="#2e7d32",
            fg="white",
            font=("Arial", 10, "bold"),
            width=16,
            command=lambda: self._trigger_toggle(block=False),
        )
        self.allow_btn.grid(row=0, column=1, padx=8)

        # Monitored Script / Process Stop Alerts Section
        proc_frame = tk.LabelFrame(root, text="Monitored Script / Process Stop Alerts", padx=10, pady=5)
        proc_frame.pack(fill="x", padx=18, pady=4)
        self.monitored_summary_var = tk.StringVar(value=self._format_monitored_summary())
        tk.Label(
            proc_frame, textvariable=self.monitored_summary_var, font=("Arial", 8), fg="#222222", wraplength=440
        ).pack(pady=2)
        pbtn_frame = tk.Frame(proc_frame)
        pbtn_frame.pack(pady=2)
        tk.Button(pbtn_frame, text="Add Script / Process", width=18, command=self.add_monitored_target).grid(row=0, column=0, padx=6)
        tk.Button(pbtn_frame, text="Clear Targets", width=16, command=self.clear_monitored_targets).grid(row=0, column=1, padx=6)

        # Email Alert Configuration Section
        email_frame = tk.LabelFrame(root, text="Owner Email Alert Settings (Saved Permanently)", padx=10, pady=6)
        email_frame.pack(fill="x", padx=18, pady=4)

        self.email_status_var = tk.StringVar(
            value=f"Alerts: SAVED & ACTIVE -> {self.mailer.owner_email}"
            if self.mailer.is_configured()
            else "Alerts: FIRST-TIME SETUP REQUIRED"
        )
        self.email_status_lbl = tk.Label(
            email_frame,
            textvariable=self.email_status_var,
            fg="#2e7d32" if self.mailer.is_configured() else "#d9534f",
            font=("Arial", 9, "bold"),
        )
        self.email_status_lbl.pack(pady=2)

        ebtn_frame = tk.Frame(email_frame)
        ebtn_frame.pack(pady=4)
        tk.Button(ebtn_frame, text="Reconfigure Email", width=18, command=self.open_email_dialog).grid(row=0, column=0, padx=6)
        self.test_email_btn = tk.Button(ebtn_frame, text="Send Test Email", width=16, command=self.send_test_email)
        self.test_email_btn.grid(row=0, column=1, padx=6)

        # Background Mode & True Exit Controls
        bg_frame = tk.Frame(root)
        bg_frame.pack(pady=5)
        tk.Button(
            bg_frame,
            text="Hide to Background",
            bg="#455a64",
            fg="white",
            width=18,
            command=self.hide_to_background,
        ).grid(row=0, column=0, padx=6)

        tk.Button(
            bg_frame,
            text="Quit Shield Completely",
            bg="#37474f",
            fg="white",
            width=18,
            command=self.confirm_full_shutdown,
        ).grid(row=0, column=1, padx=6)

        # Real-time Watcher Status
        self.watcher_var = tk.StringVar(value="Active Camera Access: None detected")
        tk.Label(root, textvariable=self.watcher_var, font=("Arial", 9), fg="#333333").pack(pady=3)

        threading.Thread(target=self._watch_camera_activity, daemon=True).start()

        # Clicking 'X' hides window to background instead of killing protection
        self.root.protocol("WM_DELETE_WINDOW", self.hide_to_background)

        if not self.mailer.is_configured():
            self.root.after(400, self.open_email_dialog)
        else:
            self._spawn_watchdog()

    def _format_monitored_summary(self) -> str:
        items = self.process_monitor.list_targets()
        if not items:
            return "Watched scripts/processes: None (add script name, command substring, or PID)"
        labels = [t.get("pattern") or f"PID {t.get('pid')}" for t in items]
        return "Watched: " + ", ".join(labels)

    def add_monitored_target(self):
        val = simpledialog.askstring(
            "Monitor Script or Process",
            "Enter script/process name (e.g. worker.py) or PID:",
            parent=self.root,
        )
        if not val or not val.strip():
            return
        raw = val.strip()
        if raw.isdigit():
            self.process_monitor.add_target(pid=int(raw), persist=True)
        else:
            self.process_monitor.add_target(pattern=raw, persist=True)
        self.monitored_summary_var.set(self._format_monitored_summary())
        self._spawn_watchdog()

    def clear_monitored_targets(self):
        self.process_monitor.clear_targets(persist=True)
        self.monitored_summary_var.set(self._format_monitored_summary())
        self._spawn_watchdog()

    def _start_ipc_listener(self):
        expected_msg = f"SHOW_GUI:{self.ipc_token}".encode("utf-8")

        def _ipc_loop():
            try:
                srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                srv.bind(("127.0.0.1", IPC_PORT))
                srv.listen(5)
                while self.monitoring:
                    conn, _ = srv.accept()
                    with conn:
                        conn.settimeout(1.0)
                        data = conn.recv(256)
                        if secrets.compare_digest(data, expected_msg):
                            self.root.after(0, self.restore_from_background)
            except OSError:
                pass

        threading.Thread(target=_ipc_loop, daemon=True).start()

    def hide_to_background(self):
        self.root.withdraw()

    def restore_from_background(self):
        self.root.deiconify()
        self.root.lift()
        self.root.focus_force()

    def _spawn_watchdog(self):
        if self.watchdog_proc and self.watchdog_proc.poll() is None:
            try:
                self.watchdog_proc.terminate()
            except Exception:
                pass

        if not self.mailer.is_configured():
            return

        if getattr(sys, "frozen", False):
            cmd = [sys.executable, "--watchdog", str(os.getpid())]
        else:
            cmd = [sys.executable, os.path.abspath(__file__), "--watchdog", str(os.getpid())]

        kwargs = {
            "stdin": subprocess.PIPE,
            "stdout": subprocess.DEVNULL,
            "stderr": subprocess.DEVNULL,
            "close_fds": not IS_WINDOWS,
        }
        if IS_WINDOWS:
            kwargs["creationflags"] = subprocess.CREATE_NO_WINDOW | subprocess.DETACHED_PROCESS

        try:
            self.watchdog_proc = subprocess.Popen(cmd, **kwargs)
            packet = json.dumps({
                "credentials": json.loads(self.mailer.export_credentials_json()),
                "targets": self.process_monitor.list_targets(),
            })
            self.watchdog_proc.stdin.write((packet + "\n").encode("utf-8"))
            self.watchdog_proc.stdin.flush()
            self.watchdog_proc.stdin.close()
        except Exception as e:
            print(f"[Watchdog Warning] Could not start supervisor process: {e}", file=sys.stderr)

    def _register_anti_tamper_hooks(self):
        def _signal_handler(signum, _frame):
            self._notify_tamper_and_exit(f"Process received termination signal ({signum}).")

        for sig_name in ("SIGINT", "SIGTERM", "SIGBREAK"):
            sig = getattr(signal, sig_name, None)
            if sig is not None:
                try:
                    signal.signal(sig, _signal_handler)
                except Exception:
                    pass

        atexit.register(self._atexit_handler)

    def _atexit_handler(self):
        with self._exit_lock:
            if self.tamper_alert_sent:
                return
            self.tamper_alert_sent = True

        if self.mailer.is_configured():
            self.mailer.send_alert(
                event_type="SHIELD PROCESS EXIT / DISABLE ATTEMPT",
                details="Webcam Privacy Shield background service exited.",
                blocking=True,
                cooldown=0,
            )

    def _notify_tamper_and_exit(self, reason: str):
        with self._exit_lock:
            already_sent = self.tamper_alert_sent
            self.tamper_alert_sent = True

        if not already_sent and self.mailer.is_configured():
            self.mailer.send_alert(
                event_type="SHIELD TAMPER / DISABLE ATTEMPT",
                details=reason,
                blocking=True,
                cooldown=0,
            )

        if self.watchdog_proc and self.watchdog_proc.poll() is None:
            try:
                self.watchdog_proc.terminate()
            except Exception:
                pass

        self.monitoring = False
        try:
            self.root.destroy()
        except Exception:
            pass
        os._exit(0)

    def confirm_full_shutdown(self):
        if messagebox.askyesno(
            "Confirm Full Service Shutdown",
            "Stopping the background Webcam Shield will notify the computer owner via email.\n\nProceed?",
        ):
            self._notify_tamper_and_exit("User manually stopped the Webcam Privacy Shield background service.")

    def open_email_dialog(self):
        win = tk.Toplevel(self.root)
        win.title("First-Time Email Alert Setup")
        win.geometry("400x280")
        win.resizable(False, False)
        win.grab_set()

        fields = [
            ("SMTP Server:", self.mailer.smtp_server),
            ("SMTP Port (465 SSL / 587 TLS):", str(self.mailer.smtp_port)),
            ("Sender Email:", self.mailer.sender_email),
            ("App Password:", self.mailer.sender_password),
            ("Owner Alert Email:", self.mailer.owner_email),
        ]
        entries = []
        for idx, (label, default_val) in enumerate(fields):
            tk.Label(win, text=label, anchor="w").grid(row=idx, column=0, padx=10, pady=6, sticky="w")
            ent = tk.Entry(win, width=26, show="*" if "Password" in label else "")
            ent.insert(0, default_val)
            ent.grid(row=idx, column=1, padx=10, pady=6)
            entries.append(ent)

        def save_cfg():
            try:
                port = int(entries[1].get().strip())
                if not (1 <= port <= 65535):
                    raise ValueError
            except ValueError:
                messagebox.showerror("Invalid Port", "SMTP Port must be between 1 and 65535.", parent=win)
                return

            self.mailer.configure(
                server=entries[0].get(),
                port=port,
                sender=entries[2].get(),
                password=entries[3].get(),
                owner=entries[4].get(),
                persist=True,
            )
            if self.mailer.is_configured():
                self.email_status_var.set(f"Alerts: SAVED & ACTIVE -> {self.mailer.owner_email}")
                self.email_status_lbl.config(fg="#2e7d32")
                self._spawn_watchdog()
                win.destroy()
            else:
                messagebox.showwarning("Incomplete", "Please fill in all email fields.", parent=win)

        tk.Button(win, text="Save Permanently & Activate", bg="#2e7d32", fg="white", command=save_cfg).grid(
            row=5, column=0, columnspan=2, pady=12
        )

    def send_test_email(self):
        if not self.mailer.is_configured():
            messagebox.showwarning("Not Configured", "Please configure your SMTP email settings first.")
            return

        self.test_email_btn.config(state=tk.DISABLED, text="Sending...")

        def _worker():
            ok = self.mailer.send_alert(
                event_type="TEST SECURITY ALERT",
                details="Verification test from Webcam Privacy Shield.",
                blocking=True,
                cooldown=0,
            )
            self.root.after(0, lambda: _done(ok))

        def _done(ok: bool):
            self.test_email_btn.config(state=tk.NORMAL, text="Send Test Email")
            if ok:
                messagebox.showinfo("Email Sent", f"Test security alert delivered to {self.mailer.owner_email}.")
            else:
                messagebox.showerror("Email Failed", "Could not send email. Check SMTP server, port, and App Password.")

        threading.Thread(target=_worker, daemon=True).start()

    def select_image(self):
        path = filedialog.askopenfilename(
            title="Select Decoy Image (PNG / GIF)",
            filetypes=[("Native Image Files", "*.png *.gif")],
        )
        if not path or not os.path.isfile(path):
            return
        if os.path.getsize(path) > MAX_IMAGE_BYTES:
            messagebox.showerror("File Too Large", "Please select an image smaller than 5 MB.")
            return
        try:
            img = tk.PhotoImage(file=path)
            self._publish_selected_image(img)
            scale = max(1, img.width() // 280, img.height() // 120)
            if scale > 1:
                img = img.subsample(scale, scale)
            self.preview_image = img
            self.canvas.delete("all")
            self.canvas.create_image(140, 60, image=self.preview_image)
        except Exception as e:
            messagebox.showerror("Image Error", f"Invalid or corrupted image file: {e}")

    def select_color(self):
        color = colorchooser.askcolor(title="Select Default Privacy Color")
        if color and color[1]:
            self.preview_color = color[1]
            self.preview_image = None
            self.canvas.delete("all")
            self.canvas.config(bg=self.preview_color)
            self.canvas.create_text(140, 60, text="SOLID COLOR SHIELD", fill="white", font=("Arial", 10, "bold"))
            try:
                frame = self._solid_color_frame(self.preview_color)
            except ImportError:
                self._set_virtual_camera_status(
                    "Virtual camera unavailable: install pyvirtualcam and NumPy.", error=True
                )
            else:
                self._publish_virtual_frame(frame)

    def _publish_selected_image(self, image):
        try:
            frame = self._image_camera_frame(image)
        except ImportError:
            self._set_virtual_camera_status(
                "Virtual camera unavailable: install pyvirtualcam and NumPy.", error=True
            )
            return
        self._publish_virtual_frame(frame)

    @staticmethod
    def _solid_color_frame(color):
        import numpy as np

        rgb = tuple(bytes.fromhex(color.lstrip("#")))
        if len(rgb) != 3:
            raise ValueError("Expected a 6-digit RGB color.")
        frame = np.empty((VIRTUAL_CAMERA_HEIGHT, VIRTUAL_CAMERA_WIDTH, 3), dtype=np.uint8)
        frame[:] = rgb
        return frame

    @staticmethod
    def _image_camera_frame(image):
        import numpy as np

        source_width, source_height = image.width(), image.height()
        sample_factor = max(
            1,
            (source_width + VIRTUAL_CAMERA_WIDTH - 1) // VIRTUAL_CAMERA_WIDTH,
            (source_height + VIRTUAL_CAMERA_HEIGHT - 1) // VIRTUAL_CAMERA_HEIGHT,
        )
        if sample_factor > 1:
            image = image.subsample(sample_factor, sample_factor)
            source_width, source_height = image.width(), image.height()

        source = np.empty((source_height, source_width, 3), dtype=np.uint8)
        for y in range(source_height):
            for x in range(source_width):
                source[y, x] = image.get(x, y)

        scale = min(
            VIRTUAL_CAMERA_WIDTH / source_width,
            VIRTUAL_CAMERA_HEIGHT / source_height,
        )
        output_width = max(1, int(source_width * scale))
        output_height = max(1, int(source_height * scale))
        source_x = np.arange(output_width) * source_width // output_width
        source_y = np.arange(output_height) * source_height // output_height

        frame = np.zeros((VIRTUAL_CAMERA_HEIGHT, VIRTUAL_CAMERA_WIDTH, 3), dtype=np.uint8)
        left = (VIRTUAL_CAMERA_WIDTH - output_width) // 2
        top = (VIRTUAL_CAMERA_HEIGHT - output_height) // 2
        frame[top:top + output_height, left:left + output_width] = source[
            source_y[:, None], source_x[None, :]
        ]
        return frame

    def _publish_virtual_frame(self, frame):
        with self._virtual_camera_lock:
            self._virtual_frame = frame
            if self._virtual_camera_thread and self._virtual_camera_thread.is_alive():
                self._set_virtual_camera_status("Virtual camera: starting or updating stream...")
                return

            self._set_virtual_camera_status("Virtual camera: starting stream...")
            self._virtual_camera_thread = threading.Thread(
                target=self._virtual_camera_worker, daemon=True
            )
            self._virtual_camera_thread.start()

    def _virtual_camera_worker(self):
        try:
            try:
                import pyvirtualcam
            except ImportError as exc:
                raise RuntimeError(
                    "Install pyvirtualcam (`python -m pip install pyvirtualcam`) and a "
                    "virtual-camera backend/driver."
                ) from exc

            with pyvirtualcam.Camera(
                width=VIRTUAL_CAMERA_WIDTH,
                height=VIRTUAL_CAMERA_HEIGHT,
                fps=VIRTUAL_CAMERA_FPS,
            ) as camera:
                self._set_virtual_camera_status(
                    "Virtual camera: streaming selected content. Select its virtual device in your app."
                )
                while self.monitoring:
                    with self._virtual_camera_lock:
                        frame = self._virtual_frame
                    if frame is None:
                        break
                    camera.send(frame)
                    camera.sleep_until_next_frame()
        except Exception as exc:
            self._set_virtual_camera_status(f"Virtual camera unavailable: {exc}", error=True)
        finally:
            with self._virtual_camera_lock:
                self._virtual_camera_thread = None

    def _set_virtual_camera_status(self, text, error=False):
        def update():
            self.virtual_camera_var.set(text)
            self.virtual_camera_label.config(fg="#d9534f" if error else "#333333")

        try:
            self.root.after(0, update)
        except tk.TclError:
            pass

    def _trigger_toggle(self, block: bool):
        if self.busy:
            return
        self.busy = True
        self.block_btn.config(state=tk.DISABLED)
        self.allow_btn.config(state=tk.DISABLED)
        self.status_var.set("Shield Status: Applying changes...")
        threading.Thread(target=self._worker_toggle, args=(block,), daemon=True).start()

    def _worker_toggle(self, block: bool):
        try:
            full_lock, msg = set_camera_state(block=block)
            if not block:
                self.mailer.send_alert(
                    event_type="WEBCAM PROTECTION DISABLED",
                    details="Camera blocking was turned OFF ('Allow Camera' triggered).",
                    blocking=False,
                    cooldown=5,
                )
            self.root.after(0, lambda: self._on_toggle_complete(block, full_lock, msg, None))
        except Exception as e:
            self.root.after(0, lambda err=str(e): self._on_toggle_complete(block, False, "", err))

    def _on_toggle_complete(self, block: bool, full_lock: bool, msg: str, error: str):
        self.busy = False
        self.block_btn.config(state=tk.NORMAL)
        self.allow_btn.config(state=tk.NORMAL)

        if error:
            self.status_var.set("Shield Status: ERROR")
            messagebox.showerror("Error", f"Operation failed: {error}")
            return

        if block:
            self.status_var.set("Shield Status: BLOCKED (Protected)" if full_lock else "Shield Status: PARTIAL BLOCK")
            self.status_label.config(fg="#2e7d32" if full_lock else "#e65100")
            messagebox.showinfo("Webcam Blocked", msg)
        else:
            self.status_var.set("Shield Status: UNBLOCKED (Allowed)")
            self.status_label.config(fg="#d9534f")
            messagebox.showwarning("Webcam Allowed", msg)

    def _watch_camera_activity(self):
        alerted_apps = set()
        while self.monitoring:
            self.process_monitor.check_once()
            active = get_active_webcam_processes()
            if active:
                app_list = ", ".join(os.path.basename(p) for p in active)
                self.root.after(0, lambda txt=f"Active Camera Access: {app_list}": self.watcher_var.set(txt))
                for app in active:
                    if app not in alerted_apps:
                        alerted_apps.add(app)
                        self.mailer.send_alert(
                            event_type="UNAUTHORIZED WEBCAM ACCESS DETECTED",
                            details=f"Application opened the camera stream: {app}",
                            blocking=False,
                            cooldown=15,
                        )
                        self.root.after(0, self.restore_from_background)
                        self.root.after(
                            0,
                            lambda a=app: messagebox.showwarning(
                                "Webcam Access Detected",
                                f"An application just accessed the webcam:\n{a}",
                            ),
                        )
            else:
                alerted_apps.clear()
                self.root.after(0, lambda: self.watcher_var.set("Active Camera Access: None detected"))
            time.sleep(1.5)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--watchdog":
        try:
            run_watchdog_mode(int(sys.argv[2]))
        except ValueError:
            pass
        sys.exit(0)

    session_token = _get_or_create_ipc_token()
    if _wake_existing_instance(session_token):
        sys.exit(0)

    root = tk.Tk()
    app = WebcamShieldAlertGUI(root, session_token)

    if "--background" in sys.argv:
        app.hide_to_background()

    root.mainloop()