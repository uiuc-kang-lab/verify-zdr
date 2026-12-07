"""Observe the same reserved hugepage pools across two successive service launches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from shutdown_capture import HERE, POOLS, SIZES


def sample():
    start = time.monotonic_ns()
    counts = {}
    for size in SIZES:
        folder = POOLS / f"hugepages-{size}kB"
        counts[size] = [int((folder / name).read_text()) for name in ("nr_hugepages", "free_hugepages")]
    return {"start": start, "end": time.monotonic_ns(), "counts": counts}


def terminate(report, nitro, identity):
    rows = [sample()]
    begin = time.monotonic_ns()
    with ThreadPoolExecutor(max_workers=1) as executor:
        call = executor.submit(nitro, "terminate-enclave", "--enclave-id", identity)
        while not call.done():
            rows.append(sample())
            time.sleep(.01)
        result = call.result()
    observed_return = time.monotonic_ns()
    result.check_returncode()
    rows.append(sample())
    report["termination"] = {"identity": identity, "begin": begin, "observed_return": observed_return,
                             "samples": rows}
    return result


def collect(bundle, output):
    output.mkdir()
    source = (HERE / "host_capture.py").read_text()
    replacements = (
        ("additional_pages=262 if cut else 512", "additional_pages=0"),
        ("memory_mib=4620 if cut else 5120", "memory_mib=4620"),
        ("    launch=nitro(", "    report['prelaunch']=sample()\n    launch=nitro("),
        ("    policy=json.loads(", "    report['running_pool']=sample()\n    policy=json.loads("),
        ("stopped=nitro('terminate-enclave','--enclave-id',enclave_id)", "stopped=terminate(report,nitro,enclave_id)"),
        ("report['remaining_enclaves']=enclaves()", "report['remaining_enclaves']=enclaves()\n        report['after_list']=sample()"),
    )
    for original, updated in replacements:
        if source.count(original) != 1:
            raise ValueError("changed session collector")
        source = source.replace(original, updated)
    pool = POOLS / "hugepages-2048kB/nr_hugepages"
    initial = int(pool.read_text())
    desired = initial + 262
    def reserve(n):
        subprocess.run(["sudo","-n","tee",pool], input=f"{n}\n", text=True, check=True, stdout=subprocess.DEVNULL)
    def listed():
        return json.loads(subprocess.check_output(["sudo","-n","nitro-cli","describe-enclaves"]))
    if listed():
        raise ValueError("enclave pool in use")
    try:
        reserve(desired)
        if int(pool.read_text()) != desired:
            raise ValueError("incomplete reservation")
        with tempfile.TemporaryDirectory() as folder:
            entry = Path(folder) / "session.py"
            entry.write_text("import sys\nsys.path.insert(0," + repr(str(HERE))
                             + ")\nfrom reassignment_capture import sample,terminate\n" + source)
            for name in ("capacity-first", "capacity-second"):
                subprocess.run([sys.executable,"-B",entry,bundle,output/name],check=True)
    finally:
        current = int(pool.read_text())
        if initial < current <= desired and not listed():
            reserve(initial)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bundle", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    collect(args.bundle.resolve(), args.output.resolve())
