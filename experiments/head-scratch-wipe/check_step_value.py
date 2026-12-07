#!/usr/bin/env python3
"""Compose the outlined scratch wipe with the complete native BF16 decoder recurrence."""

import argparse
import json
import struct
import tempfile
from hashlib import sha256
from pathlib import Path
from types import FunctionType

# This import installs the paths for the pinned decoder proof modules.
from check_writes import HERE, ROOT, integration, local, require
from check_writes import run as wipe

# isort: split
from check_heads import fp_checks, source_table, values
from check_weight_binding import physical_fields
from head_path import K_WEIGHT, Q_WEIGHT
from head_value import execute, prologue
from leaf_transfer import bind_leaves, catalog, compare_body
from step_caller import MODEL_HEADER, lane_windows, replay
from step_source import run as historical_source

DIRECT = HERE.parent / "direct-kv"
TREE = "4e22df1331d193623c090ffdf7d45b6205e1f36e"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def predecessor(path, key):
    article = json.loads(path.read_text())
    inventory = article[key]
    require(
        all(digest(ROOT / p) == h for p, h in inventory.items()),
        f"historical proof inputs differ for {path.name}",
    )
    return article, {"record_sha256": digest(path), "checked_inputs": len(inventory)}


def source_run(source, verus, controls):
    # Retain the exact checker code and induction from #167. Only the
    # required reconstructed source-tree identity changes on this branch.
    env = {**historical_source.__globals__, "FIXED_TREE": TREE}
    check = FunctionType(historical_source.__code__, env, historical_source.__name__)
    require(
        digest(source / "src/rope_data.rs") == digest(ROOT / "src/rope_data.rs"),
        "different candidate source coefficient table",
    )
    return check(source, verus, controls)


def change(blob, offset, *, bit=None, word=None):
    data = bytearray(blob)
    v = struct.unpack_from("<I", data, offset)[0]
    require((bit is None) != (word is None), "one opcode change required")
    struct.pack_into("<I", data, offset, v ^ bit if bit is not None else word)
    return bytes(data)


def rejects(fn, fragment):
    try:
        fn()
    except ValueError as err:
        require(fragment in str(err), f"unrelated mutation failure: {err}")
        return str(err)
    raise ValueError(f"mutation accepted: {fragment}")


def controls(elf, old, entries, bound, raw, article, table, good):
    x, y = old.read_bytes(), elf.read_bytes()
    out = {}
    for name, offset, mask in [
        ("vector_difference_adds", 0x144, 0x00800000),
        ("scalar_difference_adds", 0x1B0, 0x1000),
    ]:
        state, claims = execute(
            change(raw["head"], offset, bit=mask), raw["norm"], entries
        )
        require(
            not claims["all_3072_rotated_words"]
            and all(v for k, v in claims.items() if k != "all_3072_rotated_words"),
            "arithmetic control also changed footprint or wipe",
        )
        bad = values(state, table)
        lane = next(i for i, (a, b) in enumerate(zip(good, bad)) if a != b)
        out[name] = {
            "position": 17,
            "word_index": lane,
            "expected_le": good[lane],
            "altered_le": bad[lane],
        }
    b = raw["head"]
    out["repeat_wipe_store"] = rejects(
        lambda: execute(
            change(b, 0x1E8, word=struct.unpack_from("<I", b, 0x1E4)[0]),
            raw["norm"],
            entries,
        ),
        "retired head scratch is not all zero",
    )

    def mutate_leaf(name, k, mask, why):
        a, b, code1, code2, t1, t2 = bound[name]
        return rejects(
            lambda: compare_body(
                name, x, y, a, b, code1, change(code2, k, bit=mask), t1, t2
            ),
            why,
        )

    out["alter_normal_matvec"] = mutate_leaf(
        "matvec", 0x6C, 0x800000, "different ordinary instruction"
    )
    _, b, _, norm, _, _ = bound["norm"]
    npc = int(b["pc"], 16)
    sqrt = int(entries["sqrtf"]["pc"], 16)
    site = next(
        k
        for k, i in local(norm, npc).items()
        if i.mnemonic == "bl" and i.operands[0].imm == sqrt
    )
    out["redirect_sqrt_by_one_instruction"] = mutate_leaf(
        "norm", site, 1, "different linked destination"
    )
    for name, offset, mask, msg in [
        ("wrong_query_scale", 0x45C, 1 << 5, "incorrect BF16 descriptor"),
        ("wrong_cache_record_size", 0x4C4, 1 << 5, "wrong raw append sources"),
        ("wrong_final_layer", 0x7A8, 1 << 10, "wrong counted backedge"),
        ("change_public_success", 0x954, 1 << 5, "incorrect public ABI return"),
    ]:
        out[name] = rejects(
            lambda offset=offset, mask=mask: replay(
                change(raw["model_step"], offset, bit=mask), entries, article
            ),
            msg,
        )
    return out


def bounds(solver):
    from check_large_zero import solve

    context = """(set-logic QF_LIA)
(declare-const pos Int)(declare-const cap Int)(declare-const layer Int)(declare-const token Int)
(declare-const sp Int)(declare-const g Int)(declare-const lane Int)(declare-const h Int)
(assert (and (<= 0 pos)(< pos cap)(<= cap 2048)(<= 0 layer)(< layer 28)(<= 0 token)(< token 151936)
             (<= 944 sp)(= (mod sp 16) 0)(< sp 18446744073709551616)
             (<= 0 g)(< g 18992)(<= 0 lane)(< lane 8)(<= 0 h)(< h 24)))
(define-fun a () Int (- 2048 cap))(define-fun b () Int (- cap pos 1))(define-fun c () Int pos)
(define-fun active () Int (- sp 224 656))(define-fun record () Int (* (+ (* pos 28) layer) 2048))
(define-fun base () Int (+ 311164928 (* 31461888 layer)))
"""
    goals = {
        "integer_domain_in_affine_hull": "(and (>= a 0)(>= b 0)(>= c 0)(= (+ a b c) 2047)(= (* pos 2047) (* c 2047))(= (* cap 2047) (+ a (* b 2048) (* c 2048))))",
        "embedding_row": "(<= (* (+ token 1) 2048) 311164928)",
        "all_layer_weights": "(and (<= 311164928 base)(<= (+ base 31461888) (- 1192099840 2048)))",
        "entire_raw_record": "(and (>= record 0)(<= (+ record 2048) (* 57344 cap))(< (* 4 57344 cap) 18446744073709551616))",
        "attention_history": "(= (+ record 2048) (* 2048 (+ (* pos 28) layer 1)))",
        "public_cache_growth": "(= (+ (* pos 57344) (* 28 2048)) (* (+ pos 1) 57344))",
        "one_logit_group": "(and (<= 0 (+ (* 8 g) lane))(< (+ (* 8 g) lane) 151936)(= (* 18992 8) 151936))",
        "nested_helper_norm_and_caller": "(and (>= (- active 64) 0)(= (mod active 16) 0)(< active (+ active 32)) (<= (+ active 32 512) (+ active 544))(< (+ active 544 8) (+ active 560))(= (+ active 560 96) (- sp 224)))",
        "all_28_times_24_wipes": "(and (= (* 28 24) 672)(<= 8296 (+ 8296 (* 512 h)))(<= (+ 8296 (* 512 h) 512) 20584))",
    }
    result = solve(
        solver,
        context
        + "(check-sat)"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values()),
    )
    require(
        result == ["sat"] + ["unsat"] * len(goals), "invalid physical/affine geometry"
    )
    return list(goals)


def native(old, elf, solver, negative):
    prior, prior_sha = predecessor(
        DIRECT / "complete-step-evidence.json", "checker_inputs_sha256"
    )
    frozen, frozen_sha = predecessor(HERE / "evidence.json", "checked_inputs_sha256")
    layout = json.loads((HERE / "layout.json").read_text())
    entries = layout["entries"]
    require(
        digest(old)
        == prior["complete_decoder"]["elf_sha256"]
        == frozen["previous_direct_elf_sha256"]
        and digest(elf)
        == frozen["candidate_elf_sha256"]
        == frozen["two_token_checkpoint"]["elf_sha256"]
        and frozen["candidate_source_tree"] == TREE,
        "wrong candidate evidence binding",
    )
    leaves, bound = bind_leaves(old, elf)
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, layout["sha256"], entries)
        raw = {
            n: (d / (n + ".bin")).read_bytes() for n in ("head", "norm", "model_step")
        }
    old_step = frozen["text_inventory"]["symbols"]["model_step"]["previous"]
    _, old_step, old_code = catalog(old.read_bytes(), old_step)
    step = int(entries["model_step"]["pc"], 16)
    head = int(entries["head"]["pc"], 16)
    table_pc = 0x5F0A30
    table = integration.native.elf._linked_data(elf.read_bytes(), table_pc, 1048576, 4)
    require(table == source_table(), "linked rotary coefficients disagree with source")
    article = (DIRECT / "step_slices.rs").read_text()
    frame = wipe(elf, solver, False)
    setup = prologue(local(raw["head"], head), table_pc, solver)
    state, head_checks = execute(raw["head"], raw["norm"], entries)
    require(
        all(head_checks.values()), "incorrect head output, table access or scratch wipe"
    )
    # The helper is parametric in its 256 scale bytes. Its model-byte
    # symbols carry first-layer offsets as names. The caller replay checks
    # these very slices relative to each of the 28 physical layer bases.
    fields = physical_fields(article)
    scales = set()
    for field, weight in (("query_norm", Q_WEIGHT), ("key_norm", K_WEIGHT)):
        a, b = fields[field]
        require(
            (MODEL_HEADER + a, MODEL_HEADER + b) == (weight, weight + 256),
            "misbound helper scale",
        )
        scales.update(range(weight, weight + 256))
    require(
        {v for tag, *xs in state.t.nodes if tag == "model_byte" for v in xs} == scales,
        "helper reads outside its two supplied scale slices",
    )
    windows = lane_windows(raw["model_step"], old_code, step, int(old_step["pc"], 16))
    return {
        "previous_elf_sha256": digest(old),
        "elf_sha256": digest(elf),
        "source_tree": TREE,
        "previous_numerical_proof": prior_sha,
        "previous_clearing_and_checkpoint": frozen_sha,
        "leaf_correspondence": leaves,
        "scratch_checks": frame["geometry"],
        "norm": frame["rmsnorm"]["claims"],
        "float_laws": fp_checks(solver),
        "coefficient_table_sha256": sha256(table).hexdigest(),
        "position_obligations": setup,
        "head_value_and_wipe": head_checks,
        "head_path_instructions": state.instructions,
        "outer_lane_windows": windows,
        "layout_and_index_bounds": bounds(solver),
        "public_entry_to_return": replay(raw["model_step"], entries, article),
        "mutations": controls(
            elf, old, entries, bound, raw, article, table, values(state, table)
        )
        if negative
        else {},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_subparsers(dest="part", required=True)
    n = mode.add_parser("native")
    n.add_argument("previous", type=Path)
    n.add_argument("candidate", type=Path)
    n.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    s = mode.add_parser("source")
    s.add_argument("source", type=Path)
    s.add_argument("--verus", default=str(ROOT / ".tools/verus/verus-x86-linux/verus"))
    for command in (n, s):
        command.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    record = (
        native(args.previous, args.candidate, args.solver, args.controls)
        if args.part == "native"
        else source_run(args.source, args.verus, args.controls)
    )
    print(json.dumps(record, indent=2))
