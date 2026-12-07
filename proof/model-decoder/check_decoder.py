#!/usr/bin/env python3
"""Check the linked BF16 constructor against the model dimensions and memory layout."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from transition import Address, BASE, LITERAL, bv, execute

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
import check_integration as integration

IMAGES = (integration.prepare_reset.RECORDED, "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded")
WEIGHTS = 1_192_099_840
LAYERS = 28
RECORD = 2_048
LIMIT = 2_048
ACTIVATIONS = 69_632
PATHS = {"weights": (True,), "context": (False, False), "cache": (False, True, True),
         "success": (False, True, False)}


def bound(elf, work):
    layout = json.loads((HERE / "layout.json").read_text())
    layout["memset"] = json.loads(integration.LAYOUT.read_text())["memset"]
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    data = integration.bind_code(elf, work, digest, layout)
    literal = integration.native.elf._linked_data(data, LITERAL, 16, 4)
    if struct.unpack("<QQ", literal) != (WEIGHTS, LAYERS):
        raise ValueError("unexpected linked weight-length and layer literal")
    # This is the successful Workspace branch of LinuxPlatform::session.
    # The HOL module reads exactly the 128 bytes ending at its BL.
    callsite = 0xb0d268
    session = layout["session"]
    start = callsite - int(session["pc"], 16)
    code = (work / "session.bin").read_bytes()[start:start+128]
    instruction, = struct.unpack_from("<I", code, 124)
    if instruction >> 26 != 0x25 or callsite + 124 + 4*(instruction & 0x3ffffff) != BASE:
        raise ValueError("service session does not call this constructor")
    (work / "decoder_call.bin").write_bytes(code)
    return digest, (work / "decoder.bin").read_bytes(), literal


def source_dimensions():
    src = (ROOT / "src/qwen3.rs").read_text()
    dims = {k: int(v) for k, v in re.findall(r"pub const (\w+): usize = ([0-9]+);", src)}
    if (dims["PARAMETERS"] * 2, dims["LAYERS"], dims["CONTEXT"], dims["CACHE_RECORD_WORDS"]) != (
            WEIGHTS, LAYERS, LIMIT, RECORD):
        raise ValueError("source model dimensions differ")
    hidden = dims["HIDDEN"]
    q, k = (dims[x] * dims["HEAD_DIM"] for x in ("QUERY_HEADS", "KV_HEADS"))
    if 4 * (3*hidden + 2*q + 2*k + 2*dims["INTERMEDIATE"] + LIMIT) != ACTIVATIONS:
        raise ValueError("source activation extent differs")


def equality(a, b):
    if isinstance(a, Address) or isinstance(b, Address):
        return "true" if a == b else "false"
    return f"(= {a} {b})"


def outputs(case, stores, fills, saved, sp, regs):
    mask = (1 << 64) - 1
    expected = {0: (8, bv(mask))}
    expected_fills = []
    if case == "success":
        expected = {off: (8, value) for off, value in (
            (0, bv(2)), (8, Address("model")), (16, bv(WEIGHTS)), (24, bv(LAYERS)),
            (32, "cap"), (40, bv(0)), (48, bv(0)), (56, bv(RECORD)),
            (64, Address("cache")), (72, "cells"), (80, bv(0)), (96, "cap"),
        )}
        expected[88] = (1, bv(1, 8))
        expected_fills = [(Address("cache"), bv(0), f"(bvmul cells {bv(4)})"),
                          (Address("out", 104), bv(0), bv(ACTIVATIONS))]
    else:
        expected[8] = (1, bv({"weights": 0, "cache": 1, "context": 2}[case], 8))
    checks = []
    seen = set()
    for loc, width, value in stores:
        if loc.region != "out" or loc.offset in seen or loc.offset not in expected:
            return "false"
        seen.add(loc.offset)
        expected_width, expected_value = expected[loc.offset]
        if width != expected_width:
            return "false"
        checks.append(equality(value, expected_value))
    if seen != set(expected) or len(fills) != len(expected_fills):
        return "false"
    for observed, wanted in zip(fills, expected_fills):
        checks.extend(equality(a, b) for a, b in zip(observed, wanted))
    # The two fills cover the complete cache and activation ranges without a
    # 64-bit size wrap on accepted inputs. Only the listed seven spill slots
    # can be written in the 64-byte stack frame.
    if case == "success":
        checks.append(f"(bvule cells {bv(mask//4)})")
        wanted_spills = {-64: 29, -56: 30, -48: 23, -32: 22, -24: 21, -16: 20, -8: 19}
    else:
        wanted_spills = {}
    wanted_saved = {Address("stack", off): f"initial_{r}" for off, r in wanted_spills.items()}
    if saved != wanted_saved or sp != Address("stack"):
        return "false"
    checks.extend(equality(regs[i], f"initial_{i}") for i in range(19,31))
    return "(and " + " ".join(checks) + ")"


def verify(code, literal, solver):
    n_ok = f"(= nbytes {bv(WEIGHTS)})"
    c_ok = f"(and (bvult {bv(0)} cap) (bvule cap {bv(LIMIT)}))"
    b_ok = f"(= cells (bvmul cap {bv(LAYERS * RECORD)}))"
    specifications = {
        "weights": f"(not {n_ok})",
        "context": f"(and {n_ok} (not {c_ok}))",
        "cache": f"(and {n_ok} {c_ok} (not {b_ok}))",
        "success": f"(and {n_ok} {c_ok} {b_ok})",
    }
    decls = ["nbytes", "cap", "cells", *(f"initial_{r}" for r in range(31)),
             *(f"call{i}_{r}" for i in (1,2) for r in (*range(19),30))]
    queries = []
    visited = set()
    for case, choices in PATHS.items():
        pcs, path, *state = execute(code, literal, choices)
        visited.update(pcs)
        if len(path) != len(choices):
            raise ValueError("unexpected native branch count")
        actual = "(and " + " ".join(path) + ")"
        result = outputs(case, *state)
        queries.extend([actual, f"(not (= {actual} {specifications[case]}))",
                        f"(and {actual} (not {result}))"])
    if visited != set(range(BASE, BASE + len(code), 4)):
        raise ValueError("uncovered constructor instruction")
    script = "(set-logic QF_BV)\n" + "".join(f"(declare-const {r} (_ BitVec 64))\n" for r in decls)
    script += "".join(f"(push)\n(assert {q})\n(check-sat)\n(pop)\n" for q in queries)
    completed = subprocess.run([solver, "-in"], input=script, text=True,
                               check=True, capture_output=True, timeout=45)
    return completed.stdout.splitlines()


def changed(code, offset, replacement):
    data = bytearray(code)
    struct.pack_into("<I", data, offset, replacement)
    return data


def controls(code, literal, solver):
    # Each change has an executable case with either the wrong native guard
    # or incorrect memory/ABI output. Check the specific failed VC.
    cases = {
        "accept-wrong-weight-length": (0, 0x52a8e1a9, "weights", 1),
        "allow-capacity-zero": (20, 0x54000142, "context", 1),
        "wrong-cache-stride": (64, 0xcb043129, "cache", 1),
        "swap-context-tag": (24, 0x52800029, "context", 2),
        "wrong-cache-tag": (228, 0x52800049, "cache", 2),
        "short-cache-clear": (96, 0xd37ff869, "success", 2),
        "wrong-activation-start": (140, 0x910182a0, "success", 2),
        "wrong-activation-length": (136, 0x52810002, "success", 2),
        "borrow-cache-as-model": (172, 0xa90052a8, "success", 2),
        "lose-cache-length": (192, 0xa9045ab4, "success", 2),
        "wrong-return-capacity": (204, 0xf90032b7, "success", 2),
        "corrupt-saved-lr": (76, 0xa9bc77fd, "success", 2),
    }
    for label, (offset, insn, case, vc) in cases.items():
        result = verify(changed(code, offset, insn), literal, solver)
        if len(result) != 12 or result[3*list(PATHS).index(case)+vc] != "sat":
            raise ValueError(f"expected a semantic counterexample for {label}: {result}")
    return list(cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    source_dimensions()
    with tempfile.TemporaryDirectory() as tmp:
        digest, code, literal = bound(args.elf, Path(tmp))
        results = verify(code, literal, args.solver)
        if results != ["sat", "unsat", "unsat"] * 4:
            raise ValueError(f"linked constructor differs from its contract: {results}")
        record = dict(elf_sha256=digest, feasible_paths=4, proved_guard_and_result_queries=8,
                      decoder_sha256=hashlib.sha256(code).hexdigest(), literal=literal.hex(),
                      solver_sha256=hashlib.sha256(args.solver.read_bytes()).hexdigest())
        if args.controls:
            record["rejected_controls"] = controls(code, literal, args.solver)
        print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
