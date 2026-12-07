"""Replay the measured padded client's clock and approval-time obligations."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ISSUER = HERE.parent / "nsm-issuer"
sys.path.insert(0, str(ISSUER))
import capstone
import triton
import clock
import freshness
from request_execution import Counterexample
from response_loops import Slice


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(elf):
    raw = elf.read_bytes()
    restore = HERE.parent / "padded-client-successor/restore.py"
    runpy.run_path(str(restore))["check_client"](raw)
    routes = {route: {date: clock.run(raw, route, date) for date in ("nonnegative", "negative")}
              for route in ("syscall", "vdso", "vdso_then_syscall", "gettimeofday", "vdso_then_gettimeofday")}
    errors = {name: clock.error_cuts(raw, invalid) for name, invalid in (("libc_error", False), ("invalid_fraction", True))}
    gates = {case: freshness.run(raw, case) for case in ("envelope_error", "payload_error", "invalid_clock_or_zero_timestamp", "admitted")}
    checks = {"timestamp_gate": gates, "distance": freshness.distance(raw), "handoff": freshness.handoff(raw),
              "root_prefix": freshness.root_prefix(raw)}
    segments = Slice(raw, clock.CALLER).segments
    controls = {}
    for label, pc, old, new, run, reason in (
        ("save_tag_as_seconds", 0x39ac30, 0xaa0103fb, 0xaa0003fb,
         lambda b: clock.run(b, "syscall", "nonnegative"), "time retained"),
        ("read_monotonic_clock", 0x571580, 0x2a1f03e0, 0x52800020,
         lambda b: clock.run(b, "syscall", "nonnegative"), "CLOCK_REALTIME"),
        ("exclude_last_future_ms", 0x39acd0, 0x528ea62b, 0x528ea60b,
         lambda b: freshness.run(b, "admitted"), "future threshold"),
        ("pass_wrong_certificate_second", 0x39ad20, 0xaa1b03e6, 0xaa1903e6,
         freshness.handoff, "certificate time operand"),
    ):
        [offset] = [off + pc - base for base, _, off, length, flags in segments if flags == 5 and base <= pc <= base + length - 4]
        changed = bytearray(raw)
        if struct.unpack_from("<I", changed, offset)[0] != old:
            raise ValueError("control origin: " + label)
        struct.pack_into("<I", changed, offset, new)
        try:
            run(bytes(changed))
        except Counterexample as exc:
            if reason not in str(exc):
                raise
        else:
            raise ValueError("accepted " + label)
        controls[label] = hex(pc)
    module = Path(triton.__file__)
    sources = [HERE / n for n in ("clock.py", "freshness.py", "check.py")]
    sources += [ISSUER / n for n in ("request_execution.py", "response_loops.py", "wire_vectors.py")]
    sources.append(restore)
    return {"client_sha256": digest(elf), "clock_routes": routes, "error_edges": errors,
            "decoder_version": capstone.__version__, "approval_time": checks, "rejected_changes": controls,
            "inputs_sha256": {str(p.relative_to(ROOT)): digest(p) for p in sources},
            "tool_sha256": {p.name: digest(p) for p in [module, *sorted(module.with_name("triton_library.libs").glob("*.so*"))]}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    result = check(cli.parse_args().client)
    print(json.dumps(result, indent=2, sort_keys=True))
