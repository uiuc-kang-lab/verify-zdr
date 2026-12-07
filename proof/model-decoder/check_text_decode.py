#!/usr/bin/env python3
"""Verify the actual chat/generate/decode handoff, tokenizer driver and native table lookup."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_large_zero import solve
from check_utf8_byte_step import run as replay_byte
from first_max_machine import app, bv, decode, eq, join
from generation_cleanup import run as replay_cleanup
from kv_lifetime_machine import require
from prefill_machine import declarations, plus, uf_declarations
from text_decode_driver import driver
from text_handoff import caller
from text_machine import CHAT, DECODE, PUSH, layouts
from text_token_append import ADVANCE, APPEND, BYTE, FAIL, append
from text_token_table import actual_tables, pushes

OPS = [
    ("wrong_input_policy", CHAT, 0xB0B6A8, 0xEB08011F, "input_limit", "guard"),
    (
        "generate_takes_wrong_slice",
        CHAT,
        0xB0B8C0,
        0xF9400A79,
        "generate_call",
        "generate_args",
    ),
    (
        "prompt_limit_off_by_one",
        CHAT,
        0xB0B890,
        0x54000103,
        "too_many_prompt_tokens",
        "guard",
    ),
    ("decode_on_cancellation", CHAT, 0xB0B914, 0x71000ADF, "cancelled", "guard"),
    (
        "reverse_accepted_count_check",
        CHAT,
        0xB0B93C,
        0x54000569,
        "generation_overcount_trap",
        "guard",
    ),
    (
        "select_maximum_response_extent",
        CHAT,
        0xB0B958,
        0x9A882303,
        "decode_accepted_prefix",
        "token_and_output_slices",
    ),
    (
        "decode_full_storage_not_count",
        CHAT,
        0xB0B94C,
        0xAA1C03E1,
        "decode_accepted_prefix",
        "token_and_output_slices",
    ),
    (
        "decode_other_token_buffer",
        CHAT,
        0xB0B948,
        0xAA1303E0,
        "decode_accepted_prefix",
        "token_and_output_slices",
    ),
    (
        "return_special_text",
        CHAT,
        0xB0B950,
        0x2A1F03E4,
        "decode_accepted_prefix",
        "token_and_output_slices",
    ),
    ("winner_count_as_bytes", CHAT, 0xB0B980, 0xA9005D37, "decode_success", "record"),
    ("misclassify_decode_error", CHAT, 0xB0B970, 0x52800069, "decode_error", "record"),
    (
        "partial_caller_output_clear",
        CHAT,
        0xB0B730,
        0xAA1403E2,
        "error_output_0",
        "zero",
    ),
    (
        "conditional_buffer_clear_target",
        CHAT,
        0xB0B770,
        0xF9400A60,
        "retire_2_0",
        "clear",
    ),
    (
        "decoder_wrong_token_stride",
        DECODE,
        0xB3F9A0,
        0xB8408721,
        "push_exact_token_suffix",
        "next_pointer",
    ),
    (
        "push_entire_output_each_time",
        DECODE,
        0xB3F9A8,
        0xAA1503E2,
        "push_exact_token_suffix",
        "args",
    ),
    ("ignore_last_tokens", DECODE, 0xB3F9C4, 0xF1000B18, "push_next", "progress"),
    (
        "miscount_emitted_size",
        DECODE,
        0xB3F9C8,
        0x8B160116 ^ (1 << 16),
        "push_next",
        "progress",
    ),
    (
        "reject_exact_replacement_room",
        DECODE,
        0xB3FA0C,
        0x540001C8,
        "finish_replacement",
        "guard",
    ),
    (
        "wrong_replacement_byte",
        DECODE,
        0xB3FA48,
        0x52801789,
        "finish_replacement",
        "publication",
    ),
    (
        "wrong_full_output_clear",
        DECODE,
        0xB3FA24,
        0xAA1703E2,
        "decode_error_clear",
        "zero_all",
    ),
    ("skip_wrong_special_range", PUSH, 0xB3D86C, 0x7100351F, "skip_special", "guard"),
    (
        "accept_extra_table_id",
        PUSH,
        0xB3D884,
        0x528A0EA8,
        "padded_or_invalid_id",
        "guard",
    ),
    (
        "wrong_offsets_address",
        PUSH,
        0xB3D8C4,
        0x913B2108,
        "ordinary_token_bytes",
        "token_span",
    ),
    (
        "wrong_token_bytes_address",
        PUSH,
        0xB3D908,
        0x910281AD,
        "ordinary_token_bytes",
        "token_span",
    ),
    (
        "miscompute_scalar_copy_destination",
        PUSH,
        0xB3DB84,
        0x8B0B0108,
        "append_3_bytes",
        "exact_copied_bytes",
    ),
    (
        "overwrite_with_next_lane",
        PUSH,
        0xB3DB98,
        0x38286ADB,
        "append_2_bytes",
        "exact_copied_bytes",
    ),
    (
        "consume_two_token_bytes",
        PUSH,
        0xB3D954,
        0x9100096B,
        "byte_advance",
        "new_index",
    ),
    (
        "publish_wrong_push_count",
        PUSH,
        0xB3D8F4,
        0xF900066B,
        "byte_return",
        "publication",
    ),
    (
        "fail_to_reset_pending",
        PUSH,
        0xB3D898,
        0xB9000A91,
        "push_short_1",
        "failure_and_state",
    ),
]

IDS = {
    "owner",
    "system",
    "slen",
    "user",
    "ulen",
    "buffers",
    "out",
    "outlen",
    "textres",
    "limits",
    "budget",
    "capture",
    "frame",
    "formatted",
    "utfptr",
    "utfbytes",
    "count",
    "generated",
    "reason",
    "dtag",
    "derr",
    "written",
    "ferr",
    "eerr",
    "capacity",
    "decode_result",
    "used",
    "ntokens",
    "index",
    "pending",
    "ids",
    "dest",
    "state",
    "id",
    "new_pending",
    "token_bytes",
    "token_ptr",
    "prior_written",
    "byte_index",
    "emitted_count",
}


def proof(g, solver, only=None, paths=False):
    fresh = {n for t, _, _, _ in g.values() for n in t.fresh}
    dec = uf_declarations() + declarations(IDS | {f"r{i}" for i in range(31)} | fresh)
    goals = {}
    for name, (t, domain, guard, checks) in g.items():
        if only and name != only[0]:
            continue
        pc = join(*t.conditions)
        if paths:
            goals[name] = join(domain, pc)
            continue
        for key, query in {
            "guard": join(domain, app("not", eq(pc, guard))),
            **{k: join(domain, pc, app("not", v)) for k, v in checks.items()},
        }.items():
            if not only or only[1] == key:
                goals[name + "." + key] = query
    ans = solve(
        solver,
        dec + "".join(f"(push)(assert {q})(check-sat)(pop)\n" for q in goals.values()),
    )
    return dict(zip(goals, ans, strict=True))


def bounds(solver):
    # Lift nonwrapping pointer arithmetic to mathematical integers. The
    # machine cuts separately verify the actual bit-vector scaled operands.
    dec = "(set-logic QF_LIA)" + "".join(
        f"(declare-const {k} Int)"
        for k in ("ids", "n", "i", "dest", "cap", "used", "step", "k")
    )
    pre = f"(and (<= 0 ids) (<= 0 i) (< i n) (< (+ ids (* 4 n)) {2**64}) (<= 0 dest) (<= 0 used cap) (<= 0 k) (< k step) (<= (+ used step) cap) (< (+ dest cap) {2**64}))"
    queries = {
        "token_load_within_slice": "(and (<= ids (+ ids (* 4 i))) (< (+ ids (* 4 i) 3) (+ ids (* 4 n))))",
        "scalar_store_within_output": "(and (<= dest (+ dest used k)) (< (+ dest used k) (+ dest cap)))",
    }
    answers = dict(
        zip(
            queries,
            solve(
                solver,
                dec
                + "".join(
                    f"(push)(assert {pre})(assert (not {v}))(check-sat)(pop)"
                    for v in queries.values()
                ),
            ),
            strict=True,
        )
    )
    word = eq(app("bvor", plus("frame", 8), bv(3)), plus("frame", 11))
    (answers["scratch_or_three"],) = solve(
        solver,
        "(set-logic QF_BV)"
        + declarations(["frame"])
        + f"(assert (= (bvand frame {bv(15)}) {bv(0)}))(assert (not {word}))(check-sat)",
    )
    return answers


def require_prior(elf):
    refs = {}
    for f in [
        "generation-prefill-evidence.json",
        "generation-cleanup-evidence.json",
        "generation-emission-evidence.json",
        "generation-loop-evidence.json",
    ]:
        raw = (HERE / f).read_bytes()
        r = json.loads(raw)
        require(
            any(i["elf_sha256"] == elf for i in r["images"].values()),
            "inconsistent shared service " + f,
        )
        if f.startswith("generation-prefill"):
            c = r["common_machine_results"]
            require(
                c["semantic_goals"]["published_first_choice.first_word"] == "unsat"
                and c["symbols"]["generate"] == layouts()["generate"],
                "generation publication",
            )
        elif f.startswith("generation-cleanup"):
            c = r["common_native_results"]
            require(
                c["original_caller_sp_restored_bytes"] == 160
                and c["memset"]["short_lengths"] == 97
                and c["decoder_reset"]["checked_capacities"] == [1, 2048],
                "shared cleanup",
            )
        elif f.startswith("generation-emission"):
            require(
                r["checked_result"]["claims"]["total"] == "unsat",
                "generation stop codes",
            )
        else:
            c = r["common_machine_results"]
            require(
                c["symbols_sha256"]["generate"] == layouts()["generate"]["sha256"]
                and c["semantic_goals"]["emission.partition"] == "unsat"
                and c["semantic_goals"]["continue.remaining"] == "unsat",
                "generation sequence and stopping partition",
            )
        refs[f] = hashlib.sha256(raw).hexdigest()
    return refs


def run(elf, solver, negative):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unrecognized service ELF")
    entries = layouts()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, h, entries)
        raw = {
            base: (d / (name + ".bin")).read_bytes()
            for base, name in [
                (CHAT, "chat_bounded"),
                (DECODE, "token_decode"),
                (PUSH, "token_push"),
            ]
        }
    refs = require_prior(h)
    cleanup = replay_cleanup(elf, solver, False)
    recorded = json.loads((HERE / "generation-cleanup-evidence.json").read_text())
    for key, value in recorded["common_native_results"].items():
        if key not in ("controls", "solver_sha256"):
            require(cleanup[key] == value, "cleanup replay differs at " + key)
    tables = actual_tables(blob)
    p = {base: decode(b, base) for base, b in raw.items()}
    tables_cuts = pushes(p[PUSH])
    families = [
        caller(p[CHAT]),
        driver(p[DECODE]),
        tables_cuts,
        append(p[PUSH], tables_cuts["ordinary_token_bytes"][0]),
    ]
    g = {k: v for family in families for k, v in family.items()}
    claims = proof(g, solver)
    bad = {k: v for k, v in claims.items() if v != "unsat"}
    require(not bad, f"unproved normal text cuts: {bad}")
    feasible = proof(g, solver, paths=True)
    require(set(feasible.values()) == {"sat"}, "infeasible text path")
    shape = bounds(solver)
    require(set(shape.values()) == {"unsat"}, "invalid slice geometry")
    rejected = {}
    if negative:
        for label, base, pc, new, group, goal in OPS:
            changed = decode(patch(raw[base], base, pc, new), base)
            build = (
                caller
                if base == CHAT
                else driver
                if base == DECODE
                else pushes
                if group in tables_cuts
                else append
            )
            outcomes = proof(build(changed), solver, (group, goal))
            require(
                outcomes == {group + "." + goal: "sat"},
                f"mutation {label} reached {outcomes}",
            )
            rejected[label] = group + "." + goal
    byte = replay_byte(elf, solver, negative)
    saved_byte = (HERE / "utf8-byte-evidence.json").read_bytes()
    published = json.loads(saved_byte)["common_machine_results"]
    for key, value in published.items():
        if key != "semantic_controls" or negative:
            require(byte[key] == value, "byte replay differs at " + key)
    require(
        byte["push_sha256"] == entries["token_push"]["sha256"]
        and tables["byte_lengths"] == [1, 128]
        and int(byte["header"], 16) == BYTE == g["ordinary_token_bytes"][0].pc
        and int(byte["exits"]["append"], 16) == APPEND
        and int(byte["exits"]["no_output_backedge"], 16) == ADVANCE
        and int(byte["exits"]["insufficient_capacity"], 16) == FAIL
        and g["byte_advance"][0].pc == BYTE
        and all(g[f"append_{i}_bytes"][0].pc == ADVANCE for i in range(7)),
        "native byte and caller cut mismatch",
    )
    return {
        "elf_sha256": h,
        "symbols": entries,
        "tables": tables,
        "proofs": claims,
        "feasible": feasible,
        "geometry": shape,
        "semantic_controls": rejected,
        "generation_evidence": refs,
        "joined_byte_state_cut": {
            "evidence_sha256": hashlib.sha256(saved_byte).hexdigest(),
            "entry": byte["header"],
            "exits": byte["exits"],
            "native_goals": byte["native_goals"],
            "semantic_controls": byte["semantic_controls"],
            "production_model": "verified_decode::byte_step",
        },
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver.resolve(), a.controls), indent=2))
