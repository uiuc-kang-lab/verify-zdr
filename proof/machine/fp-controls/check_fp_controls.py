#!/usr/bin/env python3
"""Check the linked ARM64 worker's FPCR guards and all file-backed executable pages."""

import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
_spec = importlib.util.spec_from_file_location(
    "fp_control_machine_inventory", HERE.parent / "check.py"
)
machine = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(machine)
IMAGES = {
    "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
    "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded",
}
ENTRY, ESTABLISH, VALID = 0xB0CA58, 0xB0EA00, 0xB0E9F0
INITIAL_CALL, FINAL_CALL, SERVE_CALL = 0xB0CAB0, 0xB0D35C, 0xB0D37C
SERVE = 0xB05778
FPCR_WRITE = 0xD51B4400


def require(condition, message):
    if not condition:
        raise ValueError(message)


def displacement(instruction, shift, bits):
    value = (instruction >> shift) & ((1 << bits) - 1)
    if value & (1 << (bits - 1)):
        value -= 1 << bits
    return 4 * value


def word(data, address):
    return struct.unpack_from("<I", data, address)[0]


def executable(data):
    machine.pilot.elf_words(data, {})
    symbols, segments = machine.symbols(data)
    require(len(segments) == 1, "expected one executable load")
    seg = segments[0]
    start, offset, size = (seg[k] for k in ("address", "file_offset", "file_bytes"))
    require(
        seg["memory_bytes"] == size and not (start % 4 or size % 4),
        "unexpected executable extent",
    )
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phsize, phnum = struct.unpack_from("<HH", data, 54)
    exec_flags = [
        flags
        for kind, flags in (
            struct.unpack_from("<II", data, phoff + phsize * i) for i in range(phnum)
        )
        if kind == 1 and flags & 1
    ]
    require(exec_flags == [5], "expected read-only executable mapping")
    for pc, suffix, length in [
        (ENTRY, "8Platform7session", 2612),
        (ESTABLISH, "14fp_environment9establish", 16),
        (VALID, "14fp_environment5valid", 16),
        (SERVE, None, 1728),
    ]:
        named = [
            s
            for s in symbols
            if s["address"] == pc
            and s["size"] == length
            and (
                s["symbol"].endswith(suffix)
                if suffix
                else "25serve_model_static_sha256" in s["symbol"]
            )
        ]
        require(
            len(named) == 1 and start <= pc and pc + length <= start + size,
            "wrong selected worker symbol",
        )
    pages = {}
    for page in (4096, 16384, 65536):
        first = start // page * page
        end = (start + size + page - 1) // page * page
        pos = offset + first - start
        require(
            pos >= 0 and pos + end - first <= len(data),
            "missing bytes for executable page scan",
        )
        pages[page] = (first, data[pos : pos + end - first])
    return pages


def page_writes(base, data):
    writes = [
        (base + 4 * i, w)
        for i, (w,) in enumerate(struct.iter_unpack("<I", data))
        if w & 0xFFFFFFE0 == FPCR_WRITE
    ]
    require(
        writes == [(ESTABLISH, FPCR_WRITE | 31)],
        "unexpected FPCR writer on executable pages",
    )
    return {
        "base": hex(base),
        "words": len(data) // 4,
        "sha256": sha256(data).hexdigest(),
    }


def direct_call(w, pc, address):
    return w >> 26 == 0b100101 and pc + displacement(w, 0, 26) == address


def caller_graph(code):
    graph = {}
    for pc, ins in code.items():
        if ins >> 26 == 0b000101:
            edges = [pc + displacement(ins, 0, 26)]
        elif ins & 0xFF000010 == 0x54000000 or ins & 0x7E000000 == 0x34000000:
            edges = [pc + 4, pc + displacement(ins, 5, 19)]
        elif ins & 0x7E000000 == 0x36000000:
            edges = [pc + 4, pc + displacement(ins, 5, 14)]
        elif ins == 0xD65F03C0:
            edges = []
        elif (
            ins >> 26 == 0b100101
            or ins & 0xFFFFFC1F == 0xD63F0000
            or ins == 0xD503201F
            or (ins >> 25) & 15 in (4, 5, 6, 7, 8, 9, 12, 13, 14, 15)
        ):
            # Ordinary BL/BLR returns, NOP, load/store, integer and SIMD/FP.
            edges = [pc + 4]
        else:
            raise ValueError(f"unmodeled session control flow at {pc:#x}")
        require(
            all(target in code for target in edges), "session edge leaves the symbol"
        )
        graph[pc] = edges
    return graph


def reachable(graph, source, cut=None):
    seen, pending = set(), [source]
    while pending:
        pc = pending.pop()
        if pc != cut and pc not in seen:
            seen.add(pc)
            pending.extend(graph[pc])
    return seen


def worker(base, data):
    def read(pc):
        return word(data, pc - base)

    # These two leaf bodies return a zero-extended Boolean. CMP is SUBS XZR,X8,#0,
    # and CSET W0,EQ is CSINC W0,WZR,WZR,NE. The B preserves the caller's LR.
    require(
        [read(VALID + i) for i in (0, 4, 8, 12)]
        == [0xD53B4408, 0xF100011F, 0x1A9F17E0, 0xD65F03C0],
        "wrong FPCR readback",
    )
    require(
        [read(ESTABLISH + i) for i in (0, 4, 8)]
        == [FPCR_WRITE | 31, 0xD51B443F, 0xD5033FDF],
        "wrong FP initialization or barrier",
    )
    tail = read(ESTABLISH + 12)
    require(
        tail >> 26 == 0b000101 and ESTABLISH + 12 + displacement(tail, 0, 26) == VALID,
        "establish must tail-call readback",
    )
    code = {pc: read(pc) for pc in range(ENTRY, ENTRY + 2612, 4)}
    graph = caller_graph(code)
    require(direct_call(code[SERVE_CALL], SERVE_CALL, SERVE), "wrong service entry")
    for pc, target in [(INITIAL_CALL, ESTABLISH), (FINAL_CALL, VALID)]:
        require(direct_call(code[pc], pc, target), "wrong FP control callee")
        guard = pc + 4
        require(code[guard] & 0xFFF8001F == 0x36000000, "expected TBZ W0,bit 0")
        require(
            SERVE_CALL in reachable(graph, ENTRY)
            and SERVE_CALL not in reachable(graph, ENTRY, pc)
            and SERVE_CALL not in reachable(graph, ENTRY, guard),
            "guard no longer dominates service",
        )
        require(
            [pred for pred, edges in graph.items() if guard in edges] == [pc],
            "readback guard has an alternate predecessor",
        )
        # Neither a failed first check nor a failed second check may reach the call.
        success, failure = graph[guard]
        require(
            SERVE_CALL in reachable(graph, success)
            and SERVE_CALL not in reachable(graph, failure),
            "failed FP check can reach service",
        )
    # Check the whole straight-line success interval after the last guard.
    require(
        all(
            graph[pc] == [pc + 4] and code[pc] & 0xFF000000 == 0x91000000
            for pc in range(FINAL_CALL + 8, SERVE_CALL, 4)
        ),
        "unexpected work after final readback",
    )
    return {
        "session_instructions": len(code),
        "reachable_session_instructions": len(reachable(graph, ENTRY)),
        "initial_guard": hex(INITIAL_CALL + 4),
        "final_guard": hex(FINAL_CALL + 4),
        "failure_targets": [hex(graph[p + 4][1]) for p in (INITIAL_CALL, FINAL_CALL)],
        "service_call": hex(SERVE_CALL),
    }


def controls(base, data):
    cases = [
        (
            "additional FPCR writer",
            ENTRY,
            FPCR_WRITE | 8,
            page_writes,
            "unexpected FPCR writer",
        ),
        (
            "write in page alignment padding",
            base,
            FPCR_WRITE,
            page_writes,
            "unexpected FPCR writer",
        ),
        (
            "nonzero source register",
            ESTABLISH,
            FPCR_WRITE,
            page_writes,
            "unexpected FPCR writer",
        ),
        ("removed ISB", ESTABLISH + 8, 0xD503201F, worker, "wrong FP initialization"),
        (
            "read status instead of control",
            VALID,
            0xD53B4428,
            worker,
            "wrong FPCR readback",
        ),
        (
            "reversed readback result",
            VALID + 8,
            0x1A9F07E0,
            worker,
            "wrong FPCR readback",
        ),
        ("test wrong result bit", FINAL_CALL + 4, 0x362003E0, worker, "expected TBZ"),
        (
            "branch to service on failure",
            FINAL_CALL + 4,
            0x360000E0,
            worker,
            "failed FP check",
        ),
        (
            "skip final guard from entry",
            ENTRY,
            0x14000000 | ((SERVE_CALL - ENTRY) // 4),
            worker,
            "no longer dominates",
        ),
    ]
    for name, pc, replacement, verify, expected in cases:
        changed = bytearray(data)
        struct.pack_into("<I", changed, pc - base, replacement)
        try:
            verify(base, changed)
        except ValueError as e:
            require(expected in str(e), f"{name}: unexpected rejection: {e}")
        else:
            raise ValueError(f"control accepted: {name}")
    return [c[0] for c in cases]


def run_verus(verifier, theorem, directory):
    return subprocess.run(
        [verifier, "--crate-type", "lib", "--no-cheating", str(theorem)],
        cwd=directory,
        capture_output=True,
        text=True,
        timeout=120,
    )


def verify_trace(verifier, theorem):
    with tempfile.TemporaryDirectory() as tmp:
        result = run_verus(verifier, theorem, tmp)
    require(result.returncode == 0, "FPCR trace verification failed: " + result.stdout + result.stderr)
    match = re.search(
        r"^verification results:: (\d+) verified, 0 errors$", result.stdout, re.M
    )
    require(
        match is not None and int(match[1]) == 9, "missing strict trace verification"
    )
    return int(match[1])


def run(elf, verus, negative):
    data = elf.read_bytes()
    digest = sha256(data).hexdigest()
    require(digest in IMAGES, "unrecognized service ELF")
    pages = executable(data)
    results = {p: page_writes(*window) for p, window in pages.items()}
    base, full = pages[65536]
    worker_result = worker(base, full)
    theorem = HERE / "fp_control_trace.rs"
    verifier = shutil.which(verus)
    require(verifier is not None, "missing Verus")
    verified = verify_trace(verifier, theorem)
    checks = controls(base, full) if negative else []
    if negative:
        old = "if (step.0 & 31u32) == 31u32 { 0u64 }"
        source = theorem.read_text()
        require(source.count(old) == 1, "trace mutation lost its intended instruction")
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / theorem.name
            altered.write_text(source.replace(old, old.replace("0u64", "step.1")))
            result = run_verus(verifier, altered, tmp)
            diagnostic = result.stdout + result.stderr
            require(
                result.returncode != 0
                and "postcondition not satisfied" in diagnostic
                and "establishes_zero" in diagnostic
                and re.search(r"[1-9]\d* errors?", diagnostic),
                "incorrect trace model did not reject nonzero FPCR at setup",
            )
        checks.append(
            "use arbitrary register value in place of XZR in the trace theorem"
        )
    return dict(
        elf_sha256=digest,
        executable_pages=results,
        writer=hex(ESTABLISH),
        worker=worker_result,
        strict_verus=verified,
        verus_sha256=machine.sha(verifier),
        trace_sha256=machine.sha(theorem),
        controls=checks,
        whole_application=False,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--verus", default="verus")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.verus, a.controls), indent=2))
