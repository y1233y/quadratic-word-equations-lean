#!/usr/bin/env python3
"""Run the standard check one Lean process at a time on macOS or Linux.

The real Lean executable and libraries come from the project's toolchain.
The temporary directory holds only links and the serial launcher.
"""
import ctypes
import fcntl
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

COMPACT = os.environ.get("QWE_COMPACT_CHECK") == "1"
LIMIT = 2560 if COMPACT else 5120
MAC_COMPRESSION_LIMIT = 4608 if COMPACT else 3072
MIB = 1024 ** 2


def compression():
    if sys.platform != "darwin":
        return None
    out = subprocess.check_output(["/usr/bin/vm_stat"], text=True)
    page = int(re.search(r"page size of (\d+)", out)[1])
    used = int(re.search(r"Pages occupied by compressor:\s*(\d+)", out)[1])
    return page * used // MIB


def constrained(pressure):
    if pressure <= MAC_COMPRESSION_LIMIT:
        return False
    # Compressor occupancy includes inactive pages from other processes.
    # Consult the system pressure indicator before interrupting a small job.
    if not COMPACT:
        return True
    raw = subprocess.check_output(["/usr/bin/memory_pressure", "-Q"], text=True)
    metric = re.search(r"free percentage: ([0-9]+)%", raw)
    return metric is None or int(metric[1]) < (40 if pressure >= 5504 else 35)


def resident(pid):
    if sys.platform == "darwin":
        info = (ctypes.c_uint64 * 128)()
        size = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pidinfo(
            pid, 4, 0, ctypes.byref(info), ctypes.sizeof(info))
        if size >= 16:
            return info[1] // MIB
    else:
        try:
            pages = Path(f"/proc/{pid}/statm").read_text().split()[1]
            return int(pages) * os.sysconf("SC_PAGE_SIZE") // MIB
        except (FileNotFoundError, ProcessLookupError, IndexError):
            pass
    return None


def check_child():
    root = Path(os.environ["QWE_SERIAL_DIR"])
    stopped = Path(os.environ["QWE_SERIAL_STOP"])
    real = os.environ["QWE_SERIAL_REAL"]
    args = sys.argv[1:]
    name = next((Path(a).name for a in args if a.endswith(".lean")), "version")
    with (root / "serial-check.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)

        def record(event, *values):
            with (root / "serial-check.log").open("a") as log:
                print(time.strftime("%F %T"), event, name, *values, file=log)

        if stopped.exists():
            sys.exit("Serial check paused for memory")
        pressure = compression()
        if pressure is not None and constrained(pressure):
            stopped.touch()
            record("PAUSE", "compressed_MiB", pressure)
            sys.exit("System compression exceeds the limit")
        record("START", "compressed_MiB", pressure)
        # Do not keep many pending certificate computations in memory.
        opts = ["-DElab.async=false"] if name.startswith("PaperExchange") else []
        process = subprocess.Popen([real, "-j1", f"-M{LIMIT}", *opts, *args],
                                   pass_fds=(lock.fileno(),))
        try:
            while True:
                try:
                    status = process.wait(timeout=1)
                    break
                except subprocess.TimeoutExpired:
                    mem = resident(process.pid)
                    pressure = compression()
                    if ((mem is not None and mem > LIMIT + 64) or
                            (pressure is not None and constrained(pressure))):
                        stopped.touch()
                        record("PAUSE", "rss_MiB", mem, "compressed_MiB", pressure)
                        sys.exit("Memory limit reached, pausing the serial check")
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
            peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            peak /= MIB if sys.platform == "darwin" else 1024
            record("END", "code", process.returncode, "maxrss_MiB", round(peak, 1))
        return status if status >= 0 else 128 - status


def run():
    project = Path(__file__).resolve().parents[1]
    os.chdir(project)
    directory = project / ".lake"
    directory.mkdir(exist_ok=True)
    tool = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    tool = tool.resolve()
    with tempfile.TemporaryDirectory(prefix="serial-", dir=directory) as tmp:
        shadow = Path(tmp)
        for part in tool.iterdir():
            if part.name != "bin":
                (shadow / part.name).symlink_to(part)
        (shadow / "bin").mkdir()
        for binary in (tool / "bin").iterdir():
            if binary.name != "lean":
                (shadow / "bin" / binary.name).symlink_to(binary)
        launcher = shadow / "bin/lean"
        shutil.copyfile(__file__, launcher)
        launcher.chmod(0o700)
        env = dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1", LAKE_OVERRIDE_LEAN="true",
                   LEAN_SYSROOT=str(shadow), QWE_LEAN=str(launcher),
                   QWE_SERIAL_DIR=str(directory), QWE_SERIAL_STOP=str(shadow / "pause"),
                   QWE_SERIAL_REAL=str(tool / "bin/lean"),
                   PATH=str(shadow / "bin") + os.pathsep + os.environ["PATH"])
        return subprocess.call(["sh", "check.sh"], env=env)


if __name__ == "__main__":
    if Path(sys.argv[0]).name == "lean":
        sys.exit(check_child())
    if sys.argv[1:] == ["--compact"]:
        os.environ["QWE_COMPACT_CHECK"] = "1"
    elif len(sys.argv) != 1:
        sys.exit("Usage: python3 tools/serial_check.py [--compact]")
    sys.exit(run())
