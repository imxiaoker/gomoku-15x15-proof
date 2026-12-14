"""Measure one Windows command and all descendants, including short-lived workers."""
from __future__ import annotations

import _winapi as win
import ctypes as c
import json
import msvcrt
import os
import subprocess
import time
from contextlib import ExitStack
from ctypes.wintypes import BOOL, DWORD, HANDLE
from pathlib import Path

K = c.WinDLL("kernel32", use_last_error=True)
SIZE = c.c_size_t
PTR = c.c_void_p
MAX_WS = 8 * 1024**3
MIN_FREE = 4 * 1024**3
MAX_SINGLE = 2 * 1024**3


def _api(name, result, *args):
    fn = getattr(K, name)
    fn.restype, fn.argtypes = result, args
    return fn


def _check(result):
    if not result:
        raise c.WinError(c.get_last_error())
    return result


class _Limits(c.Structure):  # JOBOBJECT_EXTENDED_LIMIT_INFORMATION
    _fields_ = [("time", c.c_int64 * 2), ("flags", DWORD), ("ws", SIZE * 2),
                ("count", DWORD), ("affinity", SIZE), ("priority", DWORD * 2),
                ("io", c.c_uint64 * 6), ("memory", SIZE * 4)]


class _Account(c.Structure):  # JOBOBJECT_BASIC_ACCOUNTING_INFORMATION
    _fields_ = [("user", c.c_int64), ("kernel", c.c_int64), ("period", c.c_int64 * 2),
                ("faults", DWORD), ("total", DWORD), ("active", DWORD), ("ended", DWORD)]


class _Memory(c.Structure):  # PROCESS_MEMORY_COUNTERS
    _fields_ = [("size", DWORD), ("faults", DWORD), ("peak", SIZE), ("other", SIZE * 7)]


_create = _api("CreateJobObjectW", HANDLE, PTR, PTR)
_config = _api("SetInformationJobObject", BOOL, HANDLE, DWORD, PTR, DWORD)
_query = _api("QueryInformationJobObject", BOOL, HANDLE, DWORD, PTR, DWORD, PTR)
_attach = _api("AssignProcessToJobObject", BOOL, HANDLE, HANDLE)
_member = _api("IsProcessInJob", BOOL, HANDLE, HANDLE, PTR)
_kill = _api("TerminateJobObject", BOOL, HANDLE, DWORD)
_port = _api("CreateIoCompletionPort", HANDLE, HANDLE, HANDLE, SIZE, DWORD)
_wait = _api("GetQueuedCompletionStatus", BOOL, HANDLE, PTR, PTR, PTR, DWORD)
_resume = _api("ResumeThread", DWORD, HANDLE)
_open = _api("OpenProcess", HANDLE, DWORD, BOOL, DWORD)
_memory = _api("K32GetProcessMemoryInfo", BOOL, HANDLE, PTR, DWORD)


def available():
    # MEMORYSTATUSEX. Use available physical memory, not the page file.
    stats = (c.c_uint64 * 8)()
    stats[0] = c.sizeof(stats)
    _check(K.GlobalMemoryStatusEx(c.byref(stats)))
    return stats[2]


def live_peaks(pids):
    """Working-set high water marks for active job members at this sample."""
    peaks = []
    for pid in pids:
        h = _open(0x101000, False, pid)
        if not h:
            continue
        try:
            counters = _Memory()
            if win.WaitForSingleObject(h, 0) != 0 and _memory(h, c.byref(counters), c.sizeof(counters)):
                peaks.append(counters.peak)
        finally:
            win.CloseHandle(h)
    return peaks


def _launch(command, root, log):
    # Only stdin and the log are inherited, including in concurrent launches.
    with open(os.devnull, "rb") as inp, log.open("wb") as out:
        handles = [msvcrt.get_osfhandle(f.fileno()) for f in (inp, out)]
        si = subprocess.STARTUPINFO(dwFlags=subprocess.STARTF_USESTDHANDLES,
                                    hStdInput=handles[0], hStdOutput=handles[1],
                                    hStdError=handles[1], lpAttributeList={"handle_list": handles})
        for h in handles:
            os.set_handle_inheritable(h, True)
        return win.CreateProcess(None, subprocess.list2cmdline(command), None, None, True,
                                 subprocess.CREATE_NO_WINDOW | 4,  # CREATE_SUSPENDED
                                 None, str(root), si)


def run(command: list[str], root: Path, log: Path, cpu_limit_s: float = 180000) -> dict:
    """Return final counters. Also refresh <log>.json atomically during the run."""
    log = Path(log).resolve()
    log.parent.mkdir(parents=True, exist_ok=True)
    status = Path(str(log) + ".json")
    tmp = Path(str(status) + ".tmp")
    initial = min_free = available()
    if initial < MIN_FREE:
        raise MemoryError("available physical memory below 4 GiB")
    peak_sum = 0
    with ExitStack() as stack:
        port = _check(_port(-1, None, 0, 1))
        stack.callback(win.CloseHandle, port)
        job = _check(_create(None, None))
        stack.callback(win.CloseHandle, job)
        limits = _Limits(flags=0x2000)  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        link = (HANDLE * 2)(1, port)
        _check(_config(job, 9, c.byref(limits), c.sizeof(limits)))
        _check(_config(job, 7, c.byref(link), c.sizeof(link)))
        start = time.perf_counter()
        proc, thread, leader, _ = _launch(command, root, log)
        stack.callback(win.CloseHandle, proc)
        try:
            if not _attach(job, proc):
                err = c.WinError(c.get_last_error())
                win.TerminateProcess(proc, 1)
                raise err
            if _resume(thread) == 0xffffffff:
                raise c.WinError(c.get_last_error())
        finally:
            win.CloseHandle(thread)

        handles = {leader: proc}
        msg, key, pid = DWORD(), SIZE(), SIZE()
        account, mem, member = _Account(), _Memory(), BOOL()
        peak = 0
        peak_pid = 0
        reason = None
        report_at = 0
        seen = {leader}
        try:
            while True:
                # IO completion notifications retain a process handle from birth.
                # Query the job's PID list too if any notifications are delayed.
                pending = set()
                if _wait(port, c.byref(msg), c.byref(key), c.byref(pid), 100):
                    if msg.value == 6:  # JOB_OBJECT_MSG_NEW_PROCESS
                        pending.add(pid.value)
                elif c.get_last_error() != 258:  # WAIT_TIMEOUT
                    raise c.WinError(c.get_last_error())
                _check(_query(job, 1, c.byref(account), c.sizeof(account), None))
                if account.active > len(handles):
                    ids = (SIZE * (account.active + 32))()
                    if _query(job, 3, ids, c.sizeof(ids), None):
                        count = DWORD.from_buffer(ids, 4).value
                        pending.update(ids[8 // c.sizeof(SIZE):][:count])
                    elif c.get_last_error() != 234:  # ERROR_MORE_DATA
                        raise c.WinError(c.get_last_error())
                for p in pending.difference(handles):
                    h = _open(0x101000, False, p)  # SYNCHRONIZE | QUERY_LIMITED_INFORMATION
                    if h:
                        if _member(h, job, c.byref(member)) and member.value:
                            handles[p] = h
                        else:
                            win.CloseHandle(h)
                sample = 0
                for p, h in list(handles.items()):
                    ended = win.WaitForSingleObject(h, 0) == 0
                    if _memory(h, c.byref(mem), c.sizeof(mem)):
                        seen.add(p)
                        sample += mem.peak
                        if mem.peak > peak:
                            peak, peak_pid = mem.peak, p
                    elif not ended and win.WaitForSingleObject(h, 0) != 0:
                        raise c.WinError(c.get_last_error())
                    if ended:
                        del handles[p]
                        if p != leader:
                            win.CloseHandle(h)

                cpu = (account.user + account.kernel) / 1e7
                min_free = min(min_free, available())
                peak_sum = max(peak_sum, sample)
                # Latch memory events for the queue. Do not terminate any running build.
                if peak > MAX_SINGLE or min_free < MIN_FREE or peak_sum > initial // 2:
                    reason = "memory_alert"
                if reason is None and cpu > cpu_limit_s:
                    reason = "cpu_limit"
                    if account.active:
                        _check(_kill(job, 1))
                elapsed = time.perf_counter() - start
                if elapsed >= report_at or not account.active:
                    result = dict(wall_s=round(elapsed, 6), cpu_s=round(cpu, 7),
                                  min_free_bytes=min_free, peak_sum_bytes=peak_sum,
                                  peak_ws_bytes=peak, peak_pid=peak_pid,
                                  returncode=None if account.active else win.GetExitCodeProcess(proc),
                                  stop_reason=reason, active_pids=sorted(handles),
                                  total_processes=account.total, measured_processes=len(seen))
                    tmp.write_text(json.dumps(result) + "\n", encoding="utf-8")
                    try:
                        tmp.replace(status)
                    except PermissionError:
                        # A concurrent Windows reader may still hold the previous file.
                        if not account.active:
                            time.sleep(0.1)
                            tmp.replace(status)
                    report_at = elapsed + 1
                    if not account.active:
                        return result
        finally:
            for p, h in handles.items():
                if p != leader:
                    win.CloseHandle(h)
