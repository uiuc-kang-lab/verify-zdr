#!/usr/bin/env python3
"""Prove native generate validation and all admitted prefill iterations to first selection."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq, indexed, join
from generation_cleanup import run as replay_cleanup
from kv_lifetime_machine import require
from prefill_cuts import BASE, IN_LOOP, NEXT, groups
from prefill_machine import CANCEL, declarations, plus, uf_declarations

# Each mutant must exhibit a counterexample in the designated semantic obligation.
MUTATIONS = [
    (
        "misroute_entry_reset_to_zero_fill",
        0xB0DD5C,
        0x9401FD95,
        "reset_clear_00",
        "calls",
    ),
    ("invert_zero_budget_priority", 0xB0DEAC, 0xB5000108, "zero_budget", "exact_path"),
    ("misencode_full_context", 0xB0DEBC, 0x52800028, "full_context", "code"),
    ("reject_exact_output_budget", 0xB0DDEC, 0x54000388, "output_buffer", "exact_path"),
    (
        "first_selected_word_stored_from_wrong_register",
        0xB0DFB4,
        0xB8337B1C,
        "published_first_choice",
        "first_word",
    ),
    ("clear_wrong_output_extent", 0xB0DD60, 0xD37DF33A, "reset_clear_00", "calls"),
    ("lose_saved_decoder", 0xB0DD58, 0xAA0803F5, "reset_clear_00", "frame"),
    (
        "capacity_from_wrong_descriptor_field",
        0xB0DD98,
        0xF9402EB6,
        "prompt_too_long",
        "exact_path",
    ),
    ("misencode_empty", 0xB0DDAC, 0x528000C8, "empty_prompt", "code"),
    (
        "reject_only_after_next_vocabulary_bucket",
        0xB0DDD0,
        0x71128D3F,
        "invalid_token",
        "exact_path",
    ),
    ("skip_one_prompt_word_validation", 0xB0DDD8, 0x91000908, "validate_next", "index"),
    (
        "validate_unscaled_word_address",
        0xB0DDC8,
        0xB8686B69,
        "invalid_token",
        "exact_path",
    ),
    (
        "report_logits_before_output_buffer",
        0xB0DDF0,
        0x52800128,
        "output_buffer",
        "code",
    ),
    ("accept_short_logits", 0xB0DE5C, 0x528A2FE8, "logits_buffer", "exact_path"),
    ("ignore_poll_error", 0xB0DE94, 0x36F80600, "initial_poll_error", "exact_path"),
    ("ignore_poll_hup", 0xB0DE9C, 0x52840509, "initial_poll_event", "exact_path"),
    (
        "advertise_wrong_requested_poll_event",
        0xB0DEF4,
        0x52820009,
        "prefill_next",
        "calls",
    ),
    (
        "decode_the_next_pointer_instead_of_token",
        0xB0DF34,
        0xAA1B03E0,
        "prefill_next",
        "calls",
    ),
    ("repeat_prefill_token", 0xB0DF28, 0xB8400761, "prefill_next", "pointer"),
    ("consume_two_positions", 0xB0DF40, 0xF1000A73, "prefill_next", "counter"),
    ("poll_wrong_socket_chain", 0xB0D4B0, 0xB9400529, "out_of_line_poll", "calls"),
    ("invert_final_poll", 0xB0DF50, 0x37000100, "first_selector", "exact_path"),
    (
        "select_a_different_logit_extent",
        0xB0DF94,
        0x528A2FE1,
        "first_selector",
        "selector_args",
    ),
]


def script(g, feasibility=False, selected=None):
    fresh = set().union(*(t.fresh for t, _, _ in g.values()))
    ids = (
        {f"r{i}" for i in range(31)}
        | fresh
        | {
            "owner",
            "prompt",
            "n",
            "out",
            "outlen",
            "logits",
            "ln",
            "budget",
            "result",
            "capture",
            "best",
            "frame",
            "status",
            "events",
            "cap",
            "i",
        }
    )
    text = uf_declarations() + declarations(ids)
    names = []
    for label, (t, pre, checks) in g.items():
        if selected and label != selected[0]:
            continue
        if feasibility:
            queries = {"path": join(pre, *t.conditions)}
        else:
            queries = {
                k: join(pre, app("not", v))
                if k == "exact_path"
                else join(pre, *t.conditions, app("not", v))
                for k, v in checks.items()
            }
        for k, expr in queries.items():
            if selected and k != selected[1]:
                continue
            names.append(label + "." + k)
            text += f"(push)(assert {expr})(check-sat)(pop)\n"
    if not feasibility and not selected:
        # Every boundary either returns a local record, advances, or loops. Check
        # totality and exclusive control on the genuine guards, including ties.
        families = [
            ("entry", [n for n in g if n.startswith("reset_clear_")], "true"),
            (
                "input",
                ["empty_prompt", "prompt_too_long", "begin_validation"],
                g["begin_validation"][1],
            ),
            (
                "validation",
                ["invalid_token", "validate_next", "validate_complete"],
                g["invalid_token"][1],
            ),
            (
                "buffers",
                ["output_buffer", "logits_buffer", "initial_poll"],
                g["output_buffer"][1],
            ),
            (
                "preflight",
                [
                    "initial_poll_error",
                    "initial_poll_event",
                    "zero_budget",
                    "full_context",
                    "begin_prefill",
                ],
                g["zero_budget"][1],
            ),
            (
                "prefill",
                [
                    "prefill_poll_error",
                    "prefill_poll_event",
                    "prefill_next",
                    "prefill_last",
                ],
                g["prefill_next"][1],
            ),
            (
                "last",
                ["cancel_before_select", "first_selector"],
                g["first_selector"][1],
            ),
        ]
        for label in ("empty_cleanup", "error_cleanup", "cancel_cleanup"):
            families.append((label, [label + "_clear", label + "_reset"], "true"))
        for label, parts, pre in families:
            guards = [join(*g[part][0].conditions) for part in parts]
            excludes = [
                app("not", join(a, b))
                for i, a in enumerate(guards)
                for b in guards[i + 1 :]
            ]
            names.append(label + ".exhaustive_partition")
            law = join(app("or", *guards), *excludes)
            text += f"(push)(assert {pre})(assert (not {law}))(check-sat)(pop)\n"
    return names, text


def prove(g, solver, feasibility=False, selected=None):
    names, text = script(g, feasibility, selected)
    return dict(zip(names, solve(solver, text), strict=True))


def layouts():
    def obj(name):
        return json.loads((HERE / name).read_text())

    return {
        **obj("first-max-layout.json"),
        **obj("generation-prefill-layout.json"),
        **obj("generation-emission-layout.json"),
        "model_step": obj("embedding-layout.json")["model_step"],
        "decoder_reset": obj("kv-lifetime-layout.json")["decoder_reset"],
        "memset": json.loads(integration.LAYOUT.read_text())["memset"],
    }


def prog(raw):
    return {**decode(raw["generate"], BASE), **decode(raw["poll_cancel"], CANCEL)}


def propagated(digest):
    def obj(name):
        return json.loads((HERE / name).read_text())

    k = [
        "decoder-sequence-evidence.json",
        "decoder-composition-evidence.json",
        "first-max-evidence.json",
        "kv-lifetime-evidence.json",
        "generation-emission-evidence.json",
    ]
    seq, step, sel, reset, emit = (obj(f) for f in k)
    req = layouts()
    require(
        digest in seq["selected_service_elf_sha256"]
        and seq["physical_prefix_preserved"]
        and seq["strict_source_replay"]["sequence_theorem"] == "prefix_replay"
        and seq["maximum_successful_calls"] == 2048
        and seq["finite_token_domain"] == [0, 151935],
        "prefix induction mismatch",
    )
    require(
        hashlib.sha256((HERE / k[1]).read_bytes()).hexdigest()
        == seq["one_step_record_sha256"]
        and step["common_machine_results"]["checked_normal_bf16_step"]
        and step["common_machine_results"]["symbols_sha256"]["model_step"]
        == req["model_step"]["sha256"],
        "one-step basis",
    )
    require(
        all(
            hashlib.sha256((ROOT / f).read_bytes()).hexdigest() == h
            for f, h in seq["checked_files_sha256"].items()
        ),
        "changed source recurrence",
    )
    c = sel["components"]
    require(
        any(x["elf_sha256"] == digest for x in sel["images"].values())
        and all(c["symbols"][n] == req[n] for n in ("generate", "first_max"))
        and c["success_x0"] == "(index << 32) | 0xa00"
        and c["nonfinite_x0"] == "0xa01"
        and all(
            y == "unsat"
            for a in ("caller_success", "caller_nonfinite")
            for y in c["machine_cuts"][a].values()
        ),
        "selector return",
    )
    require(
        any(x["fixture"]["elf_sha256"] == digest for x in reset["both_images"].values())
        and reset["reset"]["checked_capacities"] == [1, 2048]
        and reset["reset"]["cache_bytes_per_capacity"] == 229376
        and hashlib.sha256((HERE / "kv_lifetime_owner.py").read_bytes()).hexdigest()
        == reset["native_checker_sha256"]["kv_lifetime_owner.py"],
        "reset coverage",
    )
    emission = emit["checked_result"]
    require(
        any(x["elf_sha256"] == digest for x in emit["images"].values())
        and all(req[k]["sha256"] == v for k, v in emission["bound_symbols"].items())
        and emission["cut_after_selected_token_store"] == hex(0xB0DFB8)
        and emission["entry_to_decoder_reset"] == hex(0xB0DE20)
        and emission["entry_to_output_clear"] == hex(0xB0DE10)
        and set(emission["claims"].values()) == {"unsat"},
        "generation continuation",
    )
    return {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in k}


def geometry(solver):
    proof = uf_declarations() + declarations(
        ["n", "cap", "i", "prompt", "outlen", "ln"]
    )
    pre = join(
        IN_LOOP,
        app("bvule", "prompt", app("bvsub", bv(2**64 - 1), app("bvshl", "n", bv(2)))),
    )
    last = plus(indexed("prompt", "i"), 3)
    tests = {
        "index_word_in_prompt": join(
            app("bvuge", last, "prompt"),
            app("bvult", app("bvsub", last, "prompt"), app("bvshl", "n", bv(2))),
        ),
        "next_position_in_range": app("bvule", NEXT, "cap"),
        "all_prior_positions_legal": app("bvult", "i", "cap"),
        "cursor_advances_four": eq(
            plus(indexed("prompt", "i"), 4), indexed("prompt", NEXT)
        ),
    }
    for n in ("outlen", "ln"):
        tests[n + "_times_four_no_wrap"] = app(
            "=>",
            app("bvule", n, bv((2**63 - 1) // 4)),
            eq(app("bvlshr", app("bvshl", n, bv(2)), bv(2)), n),
        )
    return dict(
        zip(
            tests,
            solve(
                solver,
                proof
                + "".join(
                    f"(push)(assert {pre})(assert (not {v}))(check-sat)(pop)"
                    for v in tests.values()
                ),
            ),
            strict=True,
        )
    )


def run(elf, solver, negative):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    req = layouts()
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        integration.bind_code(elf, d, digest, req)
        raw = {k: (d / (k + ".bin")).read_bytes() for k in req}
    refs = propagated(digest)
    cleanup_name = "generation-cleanup-evidence.json"
    cleanup_record = json.loads((HERE / cleanup_name).read_text())
    cleanup = replay_cleanup(elf, solver, False)
    cleanup.pop("controls")
    require(
        cleanup.pop("elf_sha256") == digest
        and all(
            cleanup_record["common_native_results"][key] == value
            for key, value in cleanup.items()
        )
        and any(v["elf_sha256"] == digest for v in cleanup_record["images"].values()),
        "normal cleanup and all-length zero replay differ from the shared image",
    )
    refs[cleanup_name] = hashlib.sha256((HERE / cleanup_name).read_bytes()).hexdigest()
    cuts = groups(prog(raw))
    goals = prove(cuts, solver)
    failures = {k: v for k, v in goals.items() if v != "unsat"}
    require(not failures, f"unproved native prefill: {failures}")
    feasible = prove(cuts, solver, True)
    require(set(feasible.values()) == {"sat"}, "infeasible prefill cut")
    bounds = geometry(solver)
    require(set(bounds.values()) == {"unsat"}, "invalid prompt slice geometry")
    rejected = {}
    if negative:
        for label, pc, word, group, test in MUTATIONS:
            which, base = (
                ("poll_cancel", CANCEL)
                if CANCEL <= pc < CANCEL + 80
                else ("generate", BASE)
            )
            changed = {**raw, which: patch(raw[which], base, pc, word)}
            mc = groups(prog(changed))
            outcome = prove(mc, solver, selected=(group, test))
            require(
                outcome == {group + "." + test: "sat"},
                f"mutation {label} did not expose {test}: {outcome}",
            )
            rejected[label] = group + "." + test
    return {
        "elf_sha256": digest,
        "symbols": req,
        "semantic_goals": goals,
        "feasible_cuts": feasible,
        "bounds": bounds,
        "controls": rejected,
        "dependencies": refs,
        "normal_cleanup": cleanup,
        "admitted_prefill_prompt_lengths": [1, 2047],
        "first_max_pc": hex(0xB3B708),
        "poll_event_mask": 0x2038,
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
