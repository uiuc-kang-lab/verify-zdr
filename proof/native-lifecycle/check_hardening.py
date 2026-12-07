#!/usr/bin/env python3
"""Check the compiled pre-secret Linux bootstrap and descriptor provenance."""

import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model-decoder"))
from check_decoder import IMAGES, integration
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq
from harden_machine import NULL_NAME, claims
from kv_lifetime_machine import require
from prefill_machine import declarations, rd, uf_declarations
from response_frame_syscall import ASM

MUTATIONS = (
    ("wrong_limit", "harden", 0xB0C8A4, 0x52800060, "core.args"),
    ("enable_dumping", "harden", 0xB0C8B8, 0x52800021, "prctl.args"),
    ("wrong_child_signal", "harden", 0xB0C900, 0x52800240, "sigchld.args"),
    ("retain_fd_three", "harden", 0xB0C914, 0x52800081, "close_range.svc.args"),
    ("retain_high_fds", "harden", 0xB0C918, 0x52801FE2, "close_range.svc.args"),
    ("open_read_only", "harden", 0xB0C95C, 0x52800001, "open.args"),
    ("leave_stderr", "harden", 0xB0C998, 0x52800021, "dup.2.args"),
    ("accept_early_error", "harden", 0xB0C948, 0x52800020, "early_error.value"),
    ("accept_dup_error", "harden", 0xB0C9F8, 0x52800020, "ready.high_failure.value"),
    ("non_dup_syscall", "dup2", 0xB8FC44, 0xD28002E8, "dup3.args"),
    ("wrong_self_dup_cmd", "dup2", 0xB8FC78, 0xD2800001, "self_dup.args"),
    (
        "wrong_sigaction_syscall",
        "__libc_sigaction",
        0xB8A1A0,
        0xD2801048,
        "rt_sigaction.args",
    ),
    (
        "wrong_close_range_flags",
        "syscall",
        0xB8977C,
        0xD2800022,
        "close_range.svc.args",
    ),
)
SOURCE_MUTATIONS = (
    (
        "retain_descriptor_three",
        "close_range(t, 3, 0xffff_ffff).insert",
        "close_range(t, 4, 0xffff_ffff).insert",
    ),
    (
        "leave_standard_error",
        "duplicate(output, null_fd, 2)",
        "duplicate(output, null_fd, 1)",
    ),
    (
        "close_standard_descriptor",
        "if null_fd > 2 && close_succeeded",
        "if close_succeeded",
    ),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bind(elf):
    digest = sha(elf.read_bytes())
    require(digest in IMAGES, "unknown service ELF")
    specs = json.loads((HERE / "harden-layout.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        data = integration.bind_code(elf, work, digest, specs)
        raw = {k: (work / (k + ".bin")).read_bytes() for k in specs}
    get = integration.native.elf._linked_data
    require(get(data, NULL_NAME, 10, 4) == b"/dev/null\x00", "wrong null-device name")
    raw["cancel_asm"] = get(data, ASM, 48, 5)
    require(
        sha(raw["cancel_asm"])
        == "723fdbb0082f10230781a8b760737cbbb865f5edf3d8552e5f90abb013d51cea",
        "wrong musl cancellation assembly",
    )
    specs["cancel_asm"] = {"pc": hex(ASM)}
    hook = int.from_bytes(get(data, 0xBB0A28, 8, 6, relro=True), "little")
    require(hook == 0xBC1718, "wrong error hook pointer")
    return digest, raw, specs, hook


def static(elf, solver, controls):
    digest, raw, specs, hook = bind(elf)

    def run(parts, only=None):
        program = {}
        for k, code in parts.items():
            program.update(decode(code, int(specs[k]["pc"], 16)))
        names, rows = claims(program)
        if only is not None:
            rows = {only: rows[only]}
        smt = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
        )
        # A valid AAPCS64 userspace frame, distinct from null throughout its range.
        for fact in (
            eq(rd(bv(0xBB0A28), 64), bv(hook)),
            eq(app("bvand", "frame", bv(15)), bv(0)),
            app("bvuge", "frame", bv(65536)),
            app("bvule", "frame", bv(2**63 - 1)),
        ):
            smt += "(assert " + fact + ")\n"
        smt += "".join(
            "(push)(assert " + v + ")(check-sat)(pop)\n" for v in rows.values()
        )
        return dict(zip(rows, solve(solver, smt), strict=True))

    original = run(raw)
    for k, v in original.items():
        require(
            v == ("sat" if k.endswith(".reachable") else "unsat"),
            "unexpected answer for " + k,
        )
    rejected = []
    for label, k, pc, word, claim in MUTATIONS if controls else ():
        off = pc - int(specs[k]["pc"], 16)
        code = bytearray(raw[k])
        require(
            struct.unpack_from("<I", code, off)[0] != word,
            "ineffective control " + label,
        )
        struct.pack_into("<I", code, off, word)
        require(
            run(raw | {k: bytes(code)}, claim)[claim] == "sat",
            "no semantic counterexample for " + label,
        )
        rejected.append(label)
    return {
        "elf_sha256": digest,
        "linked_code_sha256": {k: sha(v) for k, v in raw.items()},
        "results": original,
        "rejected_native_mutations": rejected,
    }


def source(verus, controls):
    src = (HERE / "fds.rs").read_text()
    rejected = []
    with tempfile.TemporaryDirectory() as d:

        def verify(code):
            f = Path(d) / "fds.rs"
            f.write_text(code)
            run = subprocess.run(
                [verus, "--crate-type", "lib", "--no-cheating", f],
                cwd=d,
                text=True,
                capture_output=True,
                timeout=120,
            )
            log = run.stdout + run.stderr
            counts = re.search(
                r"verification results:: (\d+) verified, (\d+) errors?", log
            )
            require(counts is not None, "no Verus result: " + log[-1200:])
            return run.returncode, int(counts[1]), int(counts[2])

        status, n, errors = verify(src)
        require(status == errors == 0 and n > 0, "fd provenance verification failed")
        for label, old, new in SOURCE_MUTATIONS if controls else ():
            require(src.count(old) == 1, "ambiguous source control " + label)
            code, _, bad = verify(src.replace(old, new))
            require(code != 0 and bad > 0, "source mutation accepted: " + label)
            rejected.append(label)
    return {"verified": n, "errors": errors, "rejected_source_mutations": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", default="z3")
    p.add_argument("--controls", action="store_true")
    p.add_argument("--verus", type=Path)
    a = p.parse_args()
    report = static(a.elf, a.solver, a.controls)
    if a.verus:
        report["source"] = source(a.verus.resolve(), a.controls)
    print(json.dumps(report, indent=2))
