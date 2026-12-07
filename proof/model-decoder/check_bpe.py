#!/usr/bin/env python3
"""Verify the linked BPE algorithm using the actual tokenizer tables in both services."""

import argparse
import hashlib
import itertools
import json
import struct
import tempfile
from pathlib import Path

from bpe_compact import compact
from bpe_footprint import footprints
from bpe_init import init
from bpe_machine import BPE, INITIAL, MERGES, PAIR, RECORDS, SIZE
from bpe_pair import pairs
from bpe_publish import publish
from bpe_scan import scan
from bpe_word_arithmetic import integer_query
from check_decoder import HERE, IMAGES, ROOT, integration
from check_utf8_byte_step import solve
from first_max_machine import app, decode, eq, join
from kv_lifetime_machine import require
from prefill_machine import declarations

NAMES = [
    "left",
    "right",
    "low",
    "high",
    "frame",
    "input",
    "n",
    "scratch",
    "sc",
    "out",
    "oc",
    "result",
    "len",
    "i",
    "removed",
    "at",
    "best_rank",
    "best_at",
    "best_token",
    "found",
    "record",
    "j",
    "source",
]


def tables(blob):
    model = ROOT / "models/tokenizer"
    manifest = json.loads((model / "manifest.json").read_text())
    out = {}
    for name, p, size in [
        ("byte_tokens.bin", INITIAL, 1024),
        ("merges.bin", MERGES, SIZE),
    ]:
        data = integration.native.elf._linked_data(blob, p, size, 4)
        h = hashlib.sha256(data).hexdigest()
        require(
            data == (model / name).read_bytes() and h == manifest["files"][name],
            "wrong BPE table",
        )
        out[name] = {"address": hex(p), "bytes": size, "sha256": h}
        if name == "merges.bin":
            rows = list(struct.iter_unpack("<4I", data))
            require(
                len(rows) == RECORDS
                and all(a[:2] < b[:2] for a, b in itertools.pairwise(rows)),
                "unordered merge keys",
            )
            ranks = {r[2] for r in rows}
            require(
                len(ranks) == RECORDS
                and max(ranks) < 0xFFFFFFFF
                and all(
                    max(r[0], r[1], r[3]) < manifest["base_vocabulary"] for r in rows
                ),
                "invalid merge bounds",
            )
            out[name].update(
                ordered_pairs=len(rows),
                unique_ranks=len(ranks),
                rank_range=[min(ranks), max(ranks)],
            )
        else:
            ids = struct.unpack("<256I", data)
            require(set(ids) == set(range(256)), "byte-token map")
    return out


def proof(g, solver, target=None):
    fresh = {k for t, _, _, _ in g.values() for k in t.fresh}
    dec = "(set-logic QF_UFBV)\n" + declarations(
        set(NAMES) | {f"r{i}" for i in range(31)} | fresh
    )
    for w in (8, 32, 64, 128):
        dec += f"(declare-fun read{w} ((_ BitVec 64)) (_ BitVec {w}))\n"
    valid, paths = {}, {}
    for name, (t, pre, guard, props) in g.items():
        if target and target[0] != name:
            continue
        actual = join(*t.conditions)
        checks = {
            "guard": join(pre, app("not", eq(actual, guard))),
            **{k: join(pre, actual, app("not", v)) for k, v in props.items()},
        }
        if target:
            checks = {target[1]: checks[target[1]]}
        else:
            checks["reachable"] = join(pre, actual)
        prefix, queries = (
            integer_query(checks)
            if name.startswith(
                ("shift_plan_", "shift_eight_", "shift_one_", "shift_tail_setup")
            )
            else (dec, checks)
        )
        answers = solve(solver, prefix, queries)
        for k, v in answers.items():
            if k == "reachable":
                paths[name] = v
            else:
                valid[name + "." + k] = v
    return valid, paths


def families(raw):
    p = decode(raw["bpe"], BPE)
    g = pairs(decode(raw["pair_record"], PAIR))
    first, initial = init(p)
    second, round_end = scan(p, initial)
    g.update(first)
    g.update(second)
    g.update(compact(p, round_end))
    g.update(publish(p, round_end))
    footprints(g)
    return g


MUTANTS = (
    (
        "accept_short_scratch",
        "bpe",
        0xB3BBE8,
        0x54000068,
        "reject_short_scratch",
        "guard",
    ),
    (
        "read_neighboring_initial_entry",
        "bpe",
        0xB3BC08,
        0x91029231,
        "initial_group",
        "state",
    ),
    (
        "wrong_initial_byte_lane",
        "bpe",
        0xB3BC40,
        0x39400550,
        "initial_four_end",
        "writes",
    ),
    (
        "skip_initial_tail_word",
        "bpe",
        0xB3BC84,
        0xB800854C,
        "initial_scalar_again",
        "state",
    ),
    (
        "invert_search_first_key",
        "pair_record",
        0xB3C098,
        0x54FFFB42,
        "pair_left_low_continue",
        "guard",
    ),
    (
        "use_wrong_comparison_byte",
        "pair_record",
        0xB3C08C,
        0x2A0D214A,
        "pair_match",
        "guard",
    ),
    (
        "advance_lower_by_two",
        "pair_record",
        0xB3C000,
        0x910008D2,
        "pair_left_low_continue",
        "state",
    ),
    (
        "return_row_instead_of_word_offset",
        "pair_record",
        0xB3BFE0,
        0xAA0603E1,
        "pair_match",
        "some",
    ),
    (
        "pass_other_right_word",
        "bpe",
        0xB3BD44,
        0x294092C3,
        "adjacent_pair_call",
        "args",
    ),
    (
        "replace_leftmost_on_equal_rank",
        "bpe",
        0xB3BD80,
        0x54FFFD08,
        "lookup_tie",
        "guard",
    ),
    (
        "wrong_merged_token",
        "bpe",
        0xB3BD14,
        0xB8606B37 ^ (1 << 16),
        "lookup_improved",
        "state",
    ),
    ("choose_rightmost_index", "bpe", 0xB3BD18, 0xAA1303FA, "lookup_improved", "state"),
    ("misplace_replacement", "bpe", 0xB3BDC4, 0xB83B7857, "replace_shift", "write"),
    (
        "shift_a_different_vector_lane",
        "bpe",
        0xB3BE34,
        0x3CC08121,
        "shift_eight_last",
        "writes",
    ),
    (
        "copy_to_source_in_shift",
        "bpe",
        0xB3BE68,
        0xB8000128,
        "shift_one_more",
        "writes",
    ),
    (
        "fail_to_reduce_round_length",
        "bpe",
        0xB3BD00,
        0xD1000B18,
        "round_start",
        "state",
    ),
    (
        "reject_exact_output_fit",
        "bpe",
        0xB3BE8C,
        0x54000148,
        "publish_stable_fit",
        "guard",
    ),
    (
        "return_wrong_short_error",
        "bpe",
        0xB3BE90,
        0x52800029,
        "publish_stable_short",
        "record",
    ),
    (
        "shift_vector_output_right",
        "bpe",
        0xB3BEFC,
        0xAD000520,
        "publish_eight_last",
        "prefix_stores",
    ),
    (
        "publish_wrong_final_count",
        "bpe",
        0xB3BF28,
        0xF9000500,
        "publish_one_return",
        "stores",
    ),
)


def mutations(data, solver):
    result = {}
    for name, sym, pc, word, cut, key in MUTANTS:
        code = bytearray(data[sym])
        base = BPE if sym == "bpe" else PAIR
        require(
            struct.unpack_from("<I", code, pc - base)[0] != word, "unchanged BPE opcode"
        )
        struct.pack_into("<I", code, pc - base, word)
        g = families(data | {sym: bytes(code)})
        answers, _ = proof(g, solver, (cut, key))
        require(
            answers == {cut + "." + key: "sat"},
            f"no semantic counterexample for {name}: {answers}",
        )
        result[name] = cut + "." + key
    return result


def normal_coverage(cuts):
    seen = {pc for t, _, _, _ in cuts.values() for pc in t.instructions}
    bpe = set(range(BPE, 0xB3BF50, 4)) - {0xB3BD9C}
    pair = set(range(PAIR, 0xB3C0F0, 4)) - {0xB3BFDC, 0xB3C0DC}
    require(
        seen == bpe | pair, "changed normal BPE or stride-four pair-search coverage"
    )
    return {"bpe": len(bpe), "pair_record": len(pair)}


def geometry(solver):
    # Scale actual verified nonwrapping word extents to byte addresses.
    dec = "(set-logic QF_LIA)" + "".join(
        f"(declare-const {v} Int)"
        for v in ("ptr", "cap", "i", "k", "before", "n", "at", "move", "copied", "b")
    )
    pre = (
        "(and (<= 0 ptr) (<= 0 i) (<= 1 k) (<= (+ i k) cap) (< (+ ptr (* 4 cap)) "
        + str(1 << 64)
        + "))"
    )
    asks = {
        "each_scratch_or_output_byte": f"(and {pre} (<= 0 b) (< b (* 4 k)) (not (and (<= ptr (+ ptr (* 4 i) b)) (< (+ ptr (* 4 i) b) (+ ptr (* 4 cap))))))",
        "byte_id_lookup": "(and (<= 0 b 255) (not (and (<= 0 (* 4 b)) (< (+ (* 4 b) 3) 1024))))",
        "complete_merge_row": f"(and (<= 0 i) (< i {RECORDS}) (not (< (+ (* 16 i) 15) {SIZE})))",
        "overlap_leaves_next_source": "(and (<= 0 at) (<= 0 copied) (<= 1 k) (= i (+ at 1 copied)) (not (< (+ i k -1) (+ i k 1))))",
        "scalar_suffix_is_nonempty": "(and (> n 0) (= move (- n (+ 1 (mod (- n 1) 8)))) (not (and (<= 0 move) (< move n) (= (mod move 8) 0) (<= (- n move) 8))))",
    }
    answers = solve(solver, dec, asks)
    require(set(answers.values()) == {"unsat"}, "invalid BPE index arithmetic")
    return answers


def run(elf, solver, negative):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unknown service image")
    layout = json.loads((HERE / "bpe-layout.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        integration.bind_code(elf, p, h, layout)
        data = {k: (p / (k + ".bin")).read_bytes() for k in layout}
    t = tables(blob)
    g = families(data)
    coverage = normal_coverage(g)
    valid, paths = proof(g, solver)
    require(
        all(v == "unsat" for v in valid.values()),
        "unproved BPE goals: " + str([k for k, v in valid.items() if v != "unsat"]),
    )
    require(
        all(v == "sat" for v in paths.values()),
        "infeasible BPE cuts: " + str([k for k, v in paths.items() if v != "sat"]),
    )
    return {
        "elf_sha256": h,
        "symbols": layout,
        "tables": t,
        "normal_instructions": coverage,
        "geometry": geometry(solver),
        "goals": valid,
        "paths": paths,
        "semantic_controls": mutations(data, solver) if negative else {},
    }


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    a.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    a.add_argument("--controls", action="store_true")
    o = a.parse_args()
    print(json.dumps(run(o.elf, o.solver.resolve(), o.controls), indent=2))
