#!/usr/bin/env python3
"""Prove the selected real A64 byte-step instructions refine the executable source spec."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import IMAGES, ROOT, integration
from first_max_machine import app, bv, decode, eq, join
from kv_lifetime_machine import require
from utf8_byte_machine import (
    APPEND,
    FULL,
    HEADER,
    LATCH,
    PANIC,
    Formula,
    first_byte_setup,
    initial,
    lift,
    zext,
)
from utf8_byte_source import source_model

PUSH = 0xB3D81C
PUSH_LAYOUT = {
    "symbol": "_RNvMNtNtCs4j9hEFusV12_18confined_inference9tokenizer15verified_decodeNtB2_11TextDecoder4push",
    "pc": hex(PUSH),
    "bytes": 1000,
    "sha256": "2b8feea6ead20ab99d5682e2f56c8b621a6251ba955ce59c300c2cd44e8c72a5",
}
LABEL = {
    APPEND: "append",
    FULL: "insufficient_capacity",
    LATCH: "no_output_backedge",
    PANIC: "bounds_panic",
}


def seq_value(n, data):
    vals = list(reversed(data))
    packed = vals[0]
    for v in vals[1:]:
        packed = app("concat", packed, v)
    if len(vals) < 6:
        packed = app(f"(_ zero_extend {8 * (6 - len(vals))})", packed)
    return app("seq6", n, packed)


def valid(n, p):
    # The source's pending_valid plus TextDecoder::valid's zero unused bytes.
    # Since 0 <= count <= 3, positions 1 and 2 suffice for the quantifier.
    lead = zext(p[0], 56)
    return join(
        app("bvule", n, bv(3)),
        app("or", eq(n, bv(0)), app("bvult", n, app("src_width", lead))),
        *(
            app(
                "=>",
                app("bvult", bv(j), n),
                app("src_continuation", lead, bv(j), zext(p[j], 56)),
            )
            for j in (1, 2)
        ),
        *(app("=>", app("bvule", n, bv(j)), eq(v, bv(0, 8))) for j, v in enumerate(p)),
    )


def constraints(program, src):
    f = Formula()
    f.lines[0] = "(set-logic ALL)"
    f.lines.append(source_model(src))
    entry = initial(f)
    p = [entry[f"p{i}"] for i in range(4)]
    f.lines.append(f"(assert {valid('count', p)})")
    for term in (
        eq(app("bvand", "sp", bv(15)), bv(0)),
        app("bvule", "used", "cap"),
        app("bvult", "index", "span"),
        app("bvule", "span", bv(128)),
    ):
        f.lines.append(f"(assert {term})")
    # Regions represent actual Rust borrows and the private linked push frame.
    # Empty output may have a dangling pointer. All live spans are nonwrapping.
    regions = [
        ("sp", bv(96)),
        ("state", bv(16)),
        ("table", "span"),
        ("in22", "cap"),
        ("in19", bv(16)),
        (bv(PUSH), bv(PUSH_LAYOUT["bytes"])),
    ]
    for a, nbytes in regions:
        f.lines.append(f"(assert {app('bvule', a, app('bvadd', a, nbytes))})")
    for k, (a, nbytes) in enumerate(regions):
        for b, mbytes in regions[k + 1 :]:
            separated = app(
                "or",
                eq(nbytes, bv(0)),
                eq(mbytes, bv(0)),
                app("bvule", app("bvadd", a, nbytes), b),
                app("bvule", app("bvadd", b, mbytes), a),
            )
            f.lines.append(f"(assert {separated})")
    s = app("src_byte_step", seq_value("count", p), zext("byte", 56))
    f.lines.append(f"(define-fun spec () Step {s})")
    f.lines.append("(define-fun n () N (len (emitted spec)))")
    f.lines.append("(define-fun fits () Bool (bvule n (bvsub cap used)))")
    states, pcs = lift(f, program, entry)
    feasible, goals = {}, {}
    feasible["legal_input"] = "true"
    goals["ordinary_token_setup"] = first_byte_setup(f, program, entry)
    goals["complete_and_exclusive"] = join(
        app("or", *(t["go"] for t in states.values())),
        *(
            app("not", join(x["go"], y["go"]))
            for a, x in states.items()
            for b, y in states.items()
            if a < b
        ),
    )
    goals["panic_unreachable"] = app("not", states[PANIC]["go"])
    goals["capacity_partition"] = eq(states[FULL]["go"], app("not", "fits"))
    goals["reference_output_extent"] = app("bvule", "n", bv(6))
    for pc, state in states.items():
        if pc == PANIC:
            continue
        tag = LABEL[pc]
        feasible[tag] = state["go"]
        out = [state[f"e{i}"] for i in range(6)]
        pending = [state[f"p{i}"] for i in range(4)]
        checks = {
            "safe_addresses": state["safe"],
            "pending": eq(seq_value(state["length"], pending), app("pending", "spec")),
            "scratch": eq(seq_value(state["x7"], out), app("emitted", "spec")),
            "live_length": eq(state["x0"], state["length"]),
            "next_valid": valid(state["length"], pending),
            "frame": join(
                *(
                    eq(state[k], entry[k])
                    for k in [
                        "sp",
                        *(
                            f"x{i}"
                            for i in (*range(1, 7), *range(9, 23), *range(24, 31))
                        ),
                    ]
                )
            ),
        }
        if pc == LATCH:
            checks["empty"] = eq("n", bv(0))
        if pc == APPEND:
            checks["capacity"] = "fits"
        for name, value in checks.items():
            goals[tag + "." + name] = app("=>", state["go"], value)
    return "\n".join(f.lines) + "\n", feasible, goals, pcs


# Each altered instruction is decoded and executed through the same engine
# and compared with the *unmodified* source-step postcondition.
MUTATIONS = {
    "wrong_setup_replacement_prefix": (0xB3D940, 0x5297FDC5, "ordinary_token_setup"),
    "allow_overlong_e0": (
        0xB3DBAC,
        0x71027AFF,
        "no_output_backedge.pending",
    ),  # cmp w23,#0x9e
    "allow_surrogate_ed": (
        0xB3D9A4,
        0x710286FF,
        "no_output_backedge.pending",
    ),  # cmp w23,#0xa1
    "allow_overlong_f0": (0xB3DBB8, 0x71023AFF, "no_output_backedge.pending"),
    "allow_above_unicode_f4": (0xB3DA88, 0x710246FF, "no_output_backedge.pending"),
    "change_replacement_last_byte": (
        0xB3D9B8,
        0x39002BF2,
        "append.scratch",
    ),  # strb w18,[sp,#10]
    "drop_invalid_reconsideration": (
        0xB3DA04,
        0x910000E7,
        "append.scratch",
    ),  # add x7,x7,#0
    "write_outside_pending": (
        0xB3DA90,
        0x39003297,
        "no_output_backedge.safe_addresses",
    ),
    "reject_exact_capacity": (0xB3DB1C, 0x54000542, "capacity_partition"),  # b.hs
}


def solve(solver, prefix, checks):
    query = "".join(
        f"(push)\n(assert {p})\n(check-sat)\n(pop)\n" for p in checks.values()
    )
    call = subprocess.run(
        [solver, "-in"],
        input=prefix + query,
        text=True,
        capture_output=True,
        timeout=90,
    )
    replies = call.stdout.splitlines()
    require(
        not call.returncode
        and len(replies) == len(checks)
        and all(s in ("sat", "unsat") for s in replies),
        "solver failed: " + (call.stdout + call.stderr)[:1200],
    )
    return dict(zip(checks, replies))


def run(elf, solver, negative):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unexpected service image")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        integration.bind_code(elf, work, digest, {"token_push": PUSH_LAYOUT})
        code = (work / "token_push.bin").read_bytes()
    source = (ROOT / "src/tokenizer_decode.rs").read_text()

    def build(raw):
        return constraints(decode(bytes(raw), PUSH), source)

    prefix, feasible, goals, pcs = build(code)
    checks = {**feasible, **{k: app("not", v) for k, v in goals.items()}}
    results = solve(solver, prefix, checks)
    require(all(results[k] == "sat" for k in feasible), "infeasible case")
    require(
        all(results[k] == "unsat" for k in goals),
        "failed obligations: " + str([k for k in goals if results[k] != "unsat"]),
    )
    controls = {}
    if negative:
        for label, (pc, word, goal) in MUTATIONS.items():
            mod = bytearray(code)
            require(
                struct.unpack_from("<I", mod, pc - PUSH)[0] != word,
                "unchanged mutation",
            )
            struct.pack_into("<I", mod, pc - PUSH, word)
            pre, _, mutated, _ = build(mod)
            controls[label] = solve(solver, pre, {label: app("not", mutated[goal])})[
                label
            ]
            require(controls[label] == "sat", "mutation escaped: " + label)
    return dict(
        elf_sha256=digest,
        push_sha256=PUSH_LAYOUT["sha256"],
        source_sha256=hashlib.sha256(source.encode()).hexdigest(),
        header=hex(HEADER),
        exits={k: hex(x) for x, k in LABEL.items()},
        native_cut_instructions=pcs,
        native_goals=results,
        semantic_controls=controls,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    cli.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    cli.add_argument("--controls", action="store_true")
    args = cli.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
