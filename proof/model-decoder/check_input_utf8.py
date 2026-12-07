#!/usr/bin/env python3
"""Check the linked Rust core UTF-8 scan, error lengths and memory bounds on each service."""

import argparse
import hashlib
import json
import struct
import tempfile
from collections import Counter
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_utf8_byte_step import solve
from first_max_machine import app, bv, decode, eq, join
from input_utf8_machine import (
    CLASS,
    CORE,
    FAST,
    HEADER,
    NEXT,
    RET,
    SCAN,
    TABLE,
    TAIL,
    addi,
    initial,
    lift,
    lo,
    mem,
    neg,
    plus,
    zext,
)
from input_utf8_spec import grammar
from kv_lifetime_machine import require

LABEL = {
    CORE: "entry",
    NEXT: "boundary",
    HEADER: "lead",
    FAST: "word_scan",
    TAIL: "remaining",
    SCAN: "ascii",
    CLASS: "multibyte",
    RET: "return",
}


def any_of(*a):
    return app("or", *a)


def choose(c, a, b):
    return app("ite", c, a, b)


def classify(idx):
    """Use the same source decision and productions as the strict vstd proof."""
    b = [zext(mem(addi(idx, j)), 56) for j in range(4)]
    n = app("src_width", b[0])
    room = app("bvsub", "len", idx)
    continuations = [
        join(app("bvugt", room, bv(j)), app("src_continuation", b[0], bv(j), b[j]))
        for j in (1, 2, 3)
    ]
    tag = app("decision", n, room, *continuations)
    # The physical Option writes its inactive payload even on truncation.
    omitted = choose(
        join(eq(room, bv(1)), neg(eq(n, bv(2)))), lo(b[0], 8), lo("len", 8)
    )
    return n, tag, omitted


def ascii_at(idx):
    return app("bvult", mem(idx), bv(0x80, 8))


def initial_live():
    return {
        "x10": choose(app("bvult", "len", bv(15)), bv(0), app("bvsub", "len", bv(15))),
        "x11": app("bvsub", app("bvand", addi("ptr", 7), bv(-8)), "ptr"),
        "x12": bv(TABLE),
    }


def bank(s):
    return join(
        eq(s["x0"], "ptr"),
        eq(s["x1"], "len"),
        eq(s["x8"], "result"),
        *(eq(s[f"x{i}"], f"in{i}") for i in (*range(2, 8), *range(16, 31))),
    )


def region_unchanged(s):
    return join(*(eq(s[f"o{i}"], f"old{i}") for i in range(3)))


def rank(pc, idx):
    # At the same index, a non-ASCII byte leaves the scalar fallback and
    # enters classification. An ASCII byte enters the word/fallback scan.
    # In either case all zero-consuming transfers strictly decrease phase.
    a = {NEXT: 7, HEADER: 6, FAST: 5, TAIL: 4, SCAN: 3, CLASS: 2}[pc]
    b = {FAST: 7, TAIL: 6, SCAN: 5, NEXT: 4, HEADER: 3, CLASS: 2}[pc]
    return choose(
        app("bvule", "len", idx),
        bv({FAST: 3, TAIL: 2, NEXT: 1}.get(pc, 0)),
        choose(ascii_at(idx), bv(a), bv(b)),
    )


def build(program, classes, start):
    f, s = initial(classes)
    f.lines.append(grammar())
    idx = "idx"
    x = initial_live()
    if start != CORE:
        s.update(x)
        s["x9"] = idx
        f.lines.append(f"(assert {app('bvule', idx, 'len')})")
        if start in (HEADER, SCAN, CLASS):
            f.lines.append(f"(assert {app('bvult', idx, 'len')})")
        if start == CLASS:
            f.lines.append(f"(assert {neg(ascii_at(idx))})")
            s["x13"] = zext(app("(_ sign_extend 24)", mem(idx)), 32)
        if start == FAST:
            f.lines.append(
                f"(assert {eq(app('bvand', plus('ptr', idx), bv(7)), bv(0))})"
            )
    complete = eq(idx, "len")
    ascii_ = ascii_at(idx)
    aligned = eq(app("bvand", plus("ptr", idx), bv(7)), bv(0))
    spec = {}
    advanced = idx
    if start == CORE:
        advanced = bv(0)
        spec = {HEADER: neg(eq("len", bv(0))), RET: eq("len", bv(0))}
    elif start == NEXT:
        spec = {HEADER: neg(complete), RET: complete}
    elif start == HEADER:
        spec = {
            CLASS: neg(ascii_),
            FAST: join(ascii_, aligned),
            NEXT: join(ascii_, neg(aligned)),
        }
    elif start == FAST:
        enough = app("bvuge", app("bvsub", "len", idx), bv(16))
        word = join(*(ascii_at(addi(idx, j)) for j in range(16)))
        leap = join(enough, word)
        spec = {FAST: leap, TAIL: neg(leap)}
    elif start == TAIL:
        spec = {NEXT: complete, SCAN: neg(complete)}
    elif start == SCAN:
        last = eq(addi(idx, 1), "len")
        spec = {
            NEXT: neg(ascii_),
            SCAN: join(ascii_, neg(last)),
            RET: join(ascii_, last),
        }
    else:
        n, tag, omitted = classify(idx)
        spec = {NEXT: eq(tag, bv(4)), RET: neg(eq(tag, bv(4)))}
    finals, pcs = lift(f, program, s, start, set(spec))
    goals = {}
    witnesses = {}
    for pc, q in finals.items():
        p = LABEL[pc]
        go = q["go"]
        witnesses[p] = go
        goals[p + ".guard"] = eq(go, spec[pc])

        def checked(k, prop, p=p, go=go):
            goals[p + "." + k] = app("=>", go, prop)

        checked("safe_accesses", q["safe"])
        checked("saved_registers", bank(q))
        if pc == RET:
            if start == CLASS:
                truncated = eq(tag, bv(0))
                first = choose(truncated, bv(0, 8), bv(1, 8))
                second = choose(truncated, omitted, lo(tag, 8))
                third = app(
                    "concat",
                    app("(_ extract 63 16)", "old2"),
                    app("concat", second, first),
                )
                checked(
                    "error_record",
                    join(eq(q["o0"], bv(1)), eq(q["o1"], idx), eq(q["o2"], third)),
                )
                for j, name in enumerate(
                    ("incomplete", "invalid_1", "invalid_2", "invalid_3")
                ):
                    witnesses[name] = join(go, eq(tag, bv(j)))
            else:
                checked(
                    "success_record",
                    join(eq(q["o0"], bv(0)), eq(q["o1"], "ptr"), eq(q["o2"], "len")),
                )
        else:
            advanced = idx
            if start == CORE:
                advanced = bv(0)
            if start == HEADER and pc == NEXT or start == SCAN and pc == SCAN:
                advanced = addi(idx, 1)
            if start == FAST and pc == FAST:
                advanced = addi(idx, 16)
            if start == CLASS and pc == NEXT:
                advanced = plus(idx, n)
            checked("index", eq(q["x9"], advanced))
            checked("index_bound", app("bvule", advanced, "len"))
            checked("input_state", join(*(eq(q[k], v) for k, v in x.items())))
            checked("result_untouched", region_unchanged(q))
            if pc == FAST:
                checked(
                    "aligned", eq(app("bvand", plus("ptr", advanced), bv(7)), bv(0))
                )
            if pc == CLASS:
                checked(
                    "lead", eq(q["x13"], zext(app("(_ sign_extend 24)", mem(idx)), 32))
                )
            if start != CORE:
                checked(
                    "progress",
                    any_of(
                        app("bvugt", advanced, idx),
                        join(
                            eq(advanced, idx),
                            app("bvult", rank(pc, advanced), rank(start, idx)),
                        ),
                    ),
                )
        if start == FAST and pc == TAIL:
            witnesses["mixed_word"] = join(go, enough)
            witnesses["short_tail"] = join(go, neg(enough))
    goals["partition"] = join(
        any_of(*(q["go"] for q in finals.values())),
        *(
            neg(join(a["go"], b["go"]))
            for i, a in enumerate(finals.values())
            for b in list(finals.values())[i + 1 :]
        ),
    )
    return "\n".join(f.lines) + "\n", goals, witnesses, pcs


def proofs(code, classes, solver):
    program = decode(code, CORE)
    valid = {}
    paths = {}
    seen = set()
    for start in (CORE, NEXT, HEADER, FAST, TAIL, SCAN, CLASS):
        pre, goals, witnesses, pc = build(program, classes, start)
        seen.update(pc)
        answers = solve(
            solver,
            pre,
            {
                **{k: neg(v) for k, v in goals.items()},
                **{"w:" + k: v for k, v in witnesses.items()},
            },
        )
        label = LABEL[start] + "."
        for k, v in answers.items():
            (paths if k.startswith("w:") else valid)[label + k.removeprefix("w:")] = v
        require(
            all(answers[k] == "unsat" for k in goals),
            "invalid " + label + str([k for k in goals if answers[k] != "unsat"]),
        )
        require(
            all(answers["w:" + k] == "sat" for k in witnesses),
            "unsatisfied branch "
            + label
            + str([k for k in witnesses if answers["w:" + k] != "sat"]),
        )
    require(
        seen == set(program), "unaccounted instructions " + str(set(program) - seen)
    )
    # CMP/CMN/TST are aliases with a discarded destination. Capstone 5
    # marks the first source of "cmp x1,x9" writable in regs_access().
    writes = {"nzcv"} | {
        i.reg_name(r)
        for i in program.values()
        if i.mnemonic not in ("cmp", "cmn", "tst")
        for r in i.regs_access()[1]
    }
    permitted = {"nzcv"} | {f"{name}{n}" for name in ("w", "x") for n in range(9, 16)}
    require(
        writes <= permitted,
        "instruction clobbered the normal ABI: " + str(writes - permitted),
    )
    return valid, paths, len(seen)


MUTANTS = {
    "shorten_word_guard": (CORE, CORE, 0xF1003829, "lead.input_state"),
    "wrong_alignment_residue": (HEADER, 0xB950FC, 0x0B09016D, "word_scan.guard"),
    "halve_word_stride": (FAST, 0xB95110, 0x91002129, "word_scan.index"),
    "ignore_high_bit_in_one_word": (FAST, 0xB95124, 0x8A0E01AD, "word_scan.guard"),
    "read_past_guarded_input": (FAST, 0xB95120, 0xA940B5AE, "remaining.safe_accesses"),
    "skip_ascii_byte": (SCAN, 0xB95140, 0x91000929, "ascii.index"),
    "displace_class_table": (CORE, 0xB950D8, 0x70A2D14C, "lead.input_state"),
    "allow_surrogate": (CLASS, 0xB951B4, 0x310181DF, "return.guard"),
    "allow_outside_unicode": (CLASS, 0xB951E4, 0x3101C1DF, "return.guard"),
    "report_wrong_invalid_offset": (CLASS, 0xB952B4, 0xF9000501, "return.error_record"),
    "wrong_incomplete_discriminator": (
        CLASS,
        0xB952DC,
        0x52800049,
        "return.error_record",
    ),
    "wrong_first_error_length": (CLASS, 0xB952F0, 0x5280004D, "return.error_record"),
    "wrong_fourth_byte_error_length": (
        CLASS,
        0xB95314,
        0x5280004D,
        "return.error_record",
    ),
    "clobber_adjacent_error_padding": (
        CLASS,
        0xB952BC,
        0x3900490E,
        "return.error_record",
    ),
    "wrong_success_slice_length": (CORE, 0xB952CC, 0xA9008100, "return.success_record"),
}


def mutations(code, table, solver):
    results = {}
    for label, (start, pc, word, goal) in MUTANTS.items():
        changed = bytearray(code)
        require(
            struct.unpack_from("<I", changed, pc - CORE)[0] != word,
            "unchanged validator control",
        )
        struct.pack_into("<I", changed, pc - CORE, word)
        pre, g, _, _ = build(decode(bytes(changed), CORE), table, start)
        outcome = solve(solver, pre, {goal: neg(g[goal])})[goal]
        require(outcome == "sat", "no semantic counterexample for " + label)
        results[label] = goal
    changed = bytearray(table)
    changed[0xC1] = 2
    pre, g, _, _ = build(decode(code, CORE), bytes(changed), CLASS)
    require(
        solve(solver, pre, {"table": neg(g["return.guard"])})["table"] == "sat",
        "overlong-table counterexample",
    )
    results["reclassify_overlong_c1"] = "return.guard"
    return results


def run(elf, solver, negative):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unknown selected image")
    layout = json.loads((HERE / "input-utf8-layout.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        integration.bind_code(elf, p, h, layout)
        code = (p / "core_utf8.bin").read_bytes()
    table = integration.native.elf._linked_data(blob, TABLE, 256, 4)
    expected = bytes(
        1
        if b <= 127
        else 2
        if 0xC2 <= b <= 0xDF
        else 3
        if 0xE0 <= b <= 0xEF
        else 4
        if 0xF0 <= b <= 0xF4
        else 0
        for b in range(256)
    )
    require(table == expected, "linked UTF-8 class for a leading octet")
    valid, paths, coverage = proofs(code, table, solver)
    return {
        "elf_sha256": h,
        "symbol": layout["core_utf8"],
        "class_table": {
            "address": hex(TABLE),
            "sha256": hashlib.sha256(table).hexdigest(),
            "classes": dict(Counter(table)),
        },
        "covered_instructions": coverage,
        "native_goals": valid,
        "feasible": paths,
        "semantic_controls": mutations(code, table, solver) if negative else {},
    }


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    a.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    a.add_argument("--controls", action="store_true")
    args = a.parse_args()
    print(json.dumps(run(args.elf, args.solver.resolve(), args.controls), indent=2))
