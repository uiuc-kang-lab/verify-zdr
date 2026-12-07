"""Trace four driver entries on the selected enclave daemon during normal termination."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from parent_release import build_id

HERE = Path(__file__).resolve().parent
FUNCTIONS = ("ne_enclave_release", "ne_do_request_retry", "ne_do_request",
             "ne_enclave_remove_all_mem_region_entries")


def root(*args, **kwargs):
    return subprocess.run(["sudo", "-n", *args], check=True, **kwargs)


@contextmanager
def tracing(record, out):
    instance = Path("/sys/kernel/tracing/instances") / f"fv-release-{os.getpid()}"
    pid = record["ProcessID"]
    tids = sorted(int(p.name) for p in Path(f"/proc/{pid}/task").iterdir())
    def put(name, value):
        root("tee", instance / name, input=value + "\n", text=True, stdout=subprocess.DEVNULL)
    root("mkdir", instance)
    try:
        put("tracing_on", "0")
        put("set_ftrace_filter", "\n".join(FUNCTIONS))
        put("set_ftrace_pid", " ".join(map(str, tids)))
        put("options/function-fork", "1")
        put("current_tracer", "function")
        put("tracing_on", "1")
        yield tids
        put("tracing_on", "0")
        trace = root("cat", instance / "trace", stdout=subprocess.PIPE).stdout
        (out / "driver.trace").write_bytes(trace)
    finally:
        root("rmdir", instance)


def terminate(nitro, record, out, report):
    def stop():
        return nitro("terminate-enclave", "--enclave-id", record["EnclaveID"])
    called = False
    try:
        with tracing(record, out) as tids:
            report["traced_daemon_tids"] = tids
            called = True
            result = stop()
        return result
    finally:
        if not called:
            stop().check_returncode()


def collect(bundle, out):
    source = (HERE / "host_capture.py").read_text()
    for old, new in (("additional_pages=262 if cut else 512", "additional_pages=262"),
                     ("memory_mib=4620 if cut else 5120", "memory_mib=4620"),
                     ("stopped=nitro('terminate-enclave','--enclave-id',enclave_id)",
                      "stopped=terminate(nitro,record,out,report)")):
        if source.count(old) != 1:
            raise ValueError("changed host collector")
        source = source.replace(old, new)
    with tempfile.TemporaryDirectory() as tmp:
        entry = Path(tmp) / "session.py"
        entry.write_text("import sys\nsys.path.insert(0," + repr(str(HERE)) +
                         ")\nfrom driver_capture import terminate\n" + source)
        subprocess.run([sys.executable, "-B", entry, bundle, out], check=True)
    boot_time = next(line.split()[1] for line in Path("/proc/stat").read_text().splitlines()
                     if line.startswith("btime "))
    witness = dict(build_id=build_id(Path("/sys/kernel/notes").read_bytes()), boot_time_unix=int(boot_time),
                   observed_unix=time.time(), boot_id=Path("/proc/sys/kernel/random/boot_id").read_text().strip())
    (out / "kernel.json").write_text(json.dumps(witness, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    collect(args.bundle, args.out)
