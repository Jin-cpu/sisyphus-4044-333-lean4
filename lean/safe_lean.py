#!/usr/bin/env python3
"""Windows Kernel JobObject Hard Memory & Timeout Guard for Lean 4 / Lake."""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Sequence

if sys.platform != "win32":
    raise SystemExit("[safe_lean] ERROR: safe_lean.py requires Windows (win32).")

JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS = 9
JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100
JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000

CREATE_SUSPENDED = 0x00000004
CREATE_UNICODE_ENVIRONMENT = 0x00000400

WAIT_OBJECT_0 = 0x00000000
WAIT_TIMEOUT = 0x00000102

DEFAULT_MAX_MB = 2560
DEFAULT_TIMEOUT_SEC = 180.0

SIZE_T = ctypes.c_size_t
ULONG_PTR = ctypes.c_size_t


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wt.DWORD),
        ("MinimumWorkingSetSize", SIZE_T),
        ("MaximumWorkingSetSize", SIZE_T),
        ("ActiveProcessLimit", wt.DWORD),
        ("Affinity", ULONG_PTR),
        ("PriorityClass", wt.DWORD),
        ("SchedulingClass", wt.DWORD),
    ]


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", IO_COUNTERS),
        ("ProcessMemoryLimit", SIZE_T),
        ("JobMemoryLimit", SIZE_T),
        ("PeakProcessMemoryUsed", SIZE_T),
        ("PeakJobMemoryUsed", SIZE_T),
    ]


class STARTUPINFOW(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("lpReserved", wt.LPWSTR),
        ("lpDesktop", wt.LPWSTR),
        ("lpTitle", wt.LPWSTR),
        ("dwX", wt.DWORD),
        ("dwY", wt.DWORD),
        ("dwXSize", wt.DWORD),
        ("dwYSize", wt.DWORD),
        ("dwXCountChars", wt.DWORD),
        ("dwYCountChars", wt.DWORD),
        ("dwFillAttribute", wt.DWORD),
        ("dwFlags", wt.DWORD),
        ("wShowWindow", wt.WORD),
        ("cbReserved2", wt.WORD),
        ("lpReserved2", ctypes.c_void_p),
        ("hStdInput", wt.HANDLE),
        ("hStdOutput", wt.HANDLE),
        ("hStdError", wt.HANDLE),
    ]


class PROCESS_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("hProcess", wt.HANDLE),
        ("hThread", wt.HANDLE),
        ("dwProcessId", wt.DWORD),
        ("dwThreadId", wt.DWORD),
    ]


if ctypes.sizeof(ctypes.c_void_p) == 8:
    assert ctypes.sizeof(JOBOBJECT_BASIC_LIMIT_INFORMATION) == 64
    assert ctypes.sizeof(IO_COUNTERS) == 48
    assert ctypes.sizeof(JOBOBJECT_EXTENDED_LIMIT_INFORMATION) == 144

kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
kernel32.CreateJobObjectW.restype = wt.HANDLE
kernel32.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
kernel32.SetInformationJobObject.restype = wt.BOOL
kernel32.QueryInformationJobObject.argtypes = [
    wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD, ctypes.POINTER(wt.DWORD),
]
kernel32.QueryInformationJobObject.restype = wt.BOOL
kernel32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
kernel32.AssignProcessToJobObject.restype = wt.BOOL
kernel32.TerminateJobObject.argtypes = [wt.HANDLE, wt.UINT]
kernel32.TerminateJobObject.restype = wt.BOOL
kernel32.CreateProcessW.argtypes = [
    wt.LPCWSTR, wt.LPWSTR, ctypes.c_void_p, ctypes.c_void_p, wt.BOOL, wt.DWORD,
    ctypes.c_void_p, wt.LPCWSTR, ctypes.POINTER(STARTUPINFOW), ctypes.POINTER(PROCESS_INFORMATION),
]
kernel32.CreateProcessW.restype = wt.BOOL
kernel32.ResumeThread.argtypes = [wt.HANDLE]
kernel32.ResumeThread.restype = wt.DWORD
kernel32.WaitForSingleObject.argtypes = [wt.HANDLE, wt.DWORD]
kernel32.WaitForSingleObject.restype = wt.DWORD
kernel32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
kernel32.GetExitCodeProcess.restype = wt.BOOL
kernel32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
kernel32.TerminateProcess.restype = wt.BOOL
kernel32.CloseHandle.argtypes = [wt.HANDLE]
kernel32.CloseHandle.restype = wt.BOOL


def _detect_elan_bin() -> tuple[str | None, str | None]:
    lean_exe = shutil.which("lean")
    if lean_exe:
        bin_dir = str(Path(lean_exe).resolve().parent)
        elan_home = os.environ.get("ELAN_HOME") or str(Path(bin_dir).parent)
        return elan_home, bin_dir
    candidates = [
        os.environ.get("ELAN_HOME", ""),
        r"E:\.elan",
        str(Path.home() / ".elan"),
    ]
    for home in candidates:
        if home and (Path(home) / "bin" / "lean.exe").exists():
            return home, str(Path(home) / "bin")
    return None, None


def _build_child_env() -> tuple[dict[str, str], str]:
    env = dict(os.environ)
    elan_home, elan_bin = _detect_elan_bin()
    if elan_home:
        for k in list(env.keys()):
            if k.upper() == "ELAN_HOME":
                del env[k]
        env["ELAN_HOME"] = elan_home

    existing_path = ""
    for k in list(env.keys()):
        if k.upper() == "PATH":
            existing_path = env.pop(k)
    parts = [p for p in existing_path.split(";") if p]
    if elan_bin:
        norm = os.path.normcase(os.path.normpath(elan_bin))
        if not any(os.path.normcase(os.path.normpath(p)) == norm for p in parts):
            parts.insert(0, elan_bin)
    new_path = ";".join(parts)
    env["PATH"] = new_path
    return env, new_path


def _encode_unicode_env_block(env: dict[str, str]) -> ctypes.Array:
    items = sorted(env.items(), key=lambda kv: kv[0].upper())
    block = "".join(f"{k}={v}\0" for k, v in items) + "\0"
    return ctypes.create_unicode_buffer(block)


def _query_job_peaks(h_job: wt.HANDLE) -> tuple[int, int]:
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    ret_len = wt.DWORD(0)
    ok = kernel32.QueryInformationJobObject(
        h_job, JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
        ctypes.byref(info), ctypes.sizeof(info), ctypes.byref(ret_len),
    )
    if not ok:
        return (0, 0)
    return (int(info.PeakJobMemoryUsed), int(info.PeakProcessMemoryUsed))


def run_capped(
    cmd: Sequence[str],
    max_mb: int = DEFAULT_MAX_MB,
    timeout: float = DEFAULT_TIMEOUT_SEC,
    cwd: str | None = None,
) -> int:
    if not cmd or max_mb <= 0 or timeout <= 0:
        print("[safe_lean] ERROR: invalid arguments.", file=sys.stderr)
        return 2

    limit_bytes = int(max_mb) * 1024 * 1024
    env, env_path = _build_child_env()
    exe_resolved = shutil.which(cmd[0], path=env_path)
    if exe_resolved is None:
        print(f"[safe_lean] ERROR: executable not found in PATH: {cmd[0]!r}", file=sys.stderr)
        return 127

    cmdline_buf = ctypes.create_unicode_buffer(subprocess.list2cmdline([exe_resolved, *cmd[1:]]))
    env_buf = _encode_unicode_env_block(env)

    h_job = kernel32.CreateJobObjectW(None, None)
    if not h_job:
        print(f"[safe_lean] ERROR: CreateJobObjectW failed (winerr={ctypes.get_last_error()}).", file=sys.stderr)
        return 126

    pi = PROCESS_INFORMATION()
    h_proc = None
    h_thread = None
    timed_out = False
    start = time.monotonic()

    try:
        limits = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        limits.BasicLimitInformation.LimitFlags = (
            JOB_OBJECT_LIMIT_JOB_MEMORY
            | JOB_OBJECT_LIMIT_PROCESS_MEMORY
            | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        )
        limits.ProcessMemoryLimit = limit_bytes
        limits.JobMemoryLimit = limit_bytes

        if not kernel32.SetInformationJobObject(
            h_job, JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
            ctypes.byref(limits), ctypes.sizeof(limits),
        ):
            print("[safe_lean] ERROR: SetInformationJobObject failed; refusing to run uncapped.", file=sys.stderr)
            return 126

        si = STARTUPINFOW()
        si.cb = ctypes.sizeof(si)
        if not kernel32.CreateProcessW(
            exe_resolved, cmdline_buf, None, None, True,
            CREATE_SUSPENDED | CREATE_UNICODE_ENVIRONMENT,
            ctypes.byref(env_buf), cwd, ctypes.byref(si), ctypes.byref(pi),
        ):
            print(f"[safe_lean] ERROR: CreateProcessW failed (winerr={ctypes.get_last_error()}).", file=sys.stderr)
            return 126

        h_proc = pi.hProcess
        h_thread = pi.hThread

        if not kernel32.AssignProcessToJobObject(h_job, h_proc):
            kernel32.TerminateProcess(h_proc, 126)
            print("[safe_lean] ERROR: AssignProcessToJobObject failed.", file=sys.stderr)
            return 126

        if kernel32.ResumeThread(h_thread) == 0xFFFFFFFF:
            kernel32.TerminateJobObject(h_job, 126)
            print("[safe_lean] ERROR: ResumeThread failed.", file=sys.stderr)
            return 126

        deadline = start + float(timeout)
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                timed_out = True
                kernel32.TerminateJobObject(h_job, 124)
                kernel32.WaitForSingleObject(h_proc, 5000)
                break
            slice_ms = min(200, max(1, int(remaining * 1000)))
            rc = kernel32.WaitForSingleObject(h_proc, slice_ms)
            if rc == WAIT_OBJECT_0:
                break
            if rc != WAIT_TIMEOUT:
                kernel32.TerminateJobObject(h_job, 125)
                return 125

        elapsed = time.monotonic() - start
        peak_job_b, peak_proc_b = _query_job_peaks(h_job)
        if timed_out:
            exit_code = 124
            status = "TIMEOUT"
        else:
            raw_code = wt.DWORD(0)
            exit_code = int(raw_code.value) if kernel32.GetExitCodeProcess(h_proc, ctypes.byref(raw_code)) else 1
            status = "OK" if exit_code == 0 else "NONZERO"

        kernel32.TerminateJobObject(h_job, exit_code & 0xFFFFFFFF)
        print(
            f"[safe_lean] status={status} exit={exit_code} elapsed={elapsed:.2f}s "
            f"PeakJobMemoryUsed={peak_job_b / 1048576:.2f}MB "
            f"PeakProcessMemoryUsed={peak_proc_b / 1048576:.2f}MB limit={max_mb}MB",
            file=sys.stderr, flush=True,
        )
        return exit_code
    finally:
        if h_thread:
            kernel32.CloseHandle(h_thread)
        if h_proc:
            kernel32.CloseHandle(h_proc)
        if h_job:
            kernel32.CloseHandle(h_job)


def _parse_args(argv: Sequence[str]) -> tuple[int, float, str | None, list[str]]:
    max_mb = DEFAULT_MAX_MB
    timeout = float(DEFAULT_TIMEOUT_SEC)
    cwd: str | None = None
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--":
            i += 1
            break
        if arg == "--max-mb":
            max_mb = int(argv[i + 1]); i += 2; continue
        if arg == "--timeout":
            timeout = float(argv[i + 1]); i += 2; continue
        if arg == "--cwd":
            cwd = argv[i + 1]; i += 2; continue
        break
    return max_mb, timeout, cwd, list(argv[i:])


if __name__ == "__main__":
    max_mb, timeout, cwd, cmd = _parse_args(sys.argv[1:])
    raise SystemExit(run_capped(cmd=cmd, max_mb=max_mb, timeout=timeout, cwd=cwd))
