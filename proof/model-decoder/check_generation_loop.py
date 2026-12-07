#!/usr/bin/env python3
"""Check every re-entry to the native generation selector and its return frame."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_generation_prefill import layouts, prog
from check_large_zero import solve
from first_max_machine import app, bv, eq, indexed, join
from generation_emission import HEADER, PUBLISHED
from kv_lifetime_machine import require
from prefill_cuts import (
    BASE,
    CLEAN,
    CLEAR,
    ROOM,
    cleanup,
    common,
    enumerate_saved,
    facts,
    groups as prefill_groups,
    immediate_calls,
    outside_writes,
    result,
    size_bytes,
)
from prefill_machine import (
    CANCEL,
    MAXIMUM,
    STEP,
    VOCAB,
    Stack,
    Trace,
    cancel_law,
    declarations,
    minus,
    narrow,
    plus,
    uf_declarations,
)

LINK = 0xB0DFA0
ONE = bv(1)
BOUND = app("ite", app("bvult", "budget", ROOM), "budget", ROOM)
LOOP_DOMAIN = join(
    app("bvugt", "n", bv(0)),
    app("bvult", "n", "cap"),
    app("bvule", "cap", bv(2048)),
    app("bvult", "j", BOUND),
    app("bvule", "budget", "outlen"),
    eq("ln", bv(VOCAB)),
)
DOMAIN = join(LOOP_DOMAIN, app("bvult", "best", bv(VOCAB)))
NONFINITE = bv(0xA01)
SUCCESS = app("bvor", bv(0xA00), app("bvshl", "best", bv(32)))


def cancelled(site):
    return (
        cancel_law()
        .replace("status", f"status_{site:x}")
        .replace("events", f"events_{site:x}")
    )


class Iteration(Trace):
    def call(self, target, site):
        super().call(target, site)
        if target == CANCEL:
            # Each occurrence has its own status and revents; cancellation can
            # first become observable after the decoder call.
            self.x[0] = app("ite", cancelled(site), bv(1), bv(0))


def at_header(program):
    t = Iteration(program, HEADER)
    t.sp = Stack(0)
    for offset, r in enumerate_saved():
        t.stack[offset, 64] = f"r{r}"
    t.stack.update(
        {
            (8, 64): ROOM,
            (16, 64): "logits",
            (24, 64): minus("budget", ONE),
            (32, 64): "budget",
            (40, 64): size_bytes("ln"),
            (160, 64): "capture",
        }
    )
    t.x[19:27] = [
        "j",
        "ln",
        "owner",
        minus(ROOM, ONE),
        "result",
        "out",
        "outlen",
        size_bytes("outlen"),
    ]
    t.x[28:30] = [bv(151643), Stack(64)]
    return t


def invariant(t, j):
    return join(
        common(t),
        facts(
            [
                (t.x[19], j),
                (t.x[22], minus(ROOM, ONE)),
                (t.x[28], bv(151643)),
                (t.read(Stack(8), 64), ROOM),
                (t.read(Stack(16), 64), "logits"),
                (t.read(Stack(24), 64), minus("budget", ONE)),
                (t.read(Stack(40), 64), size_bytes("ln")),
            ]
        ),
    )


def from_selector(call, value):
    t = call.at(LINK)
    for r in range(19):
        name = f"selector_scratch_{r}"
        t.x[r] = name
        t.fresh.add(name)
    # first_max is the checked leaf. Its memory and the incoming nonvolatile
    # register bank survive, and its exact X0 word selects the return branch.
    t.x[0] = value
    t.x[30] = bv(LINK)
    return t


def groups(program):
    out = {}

    def add(label, t, pre, guard, **goals):
        out[label] = t, pre, {"exact_guard": eq(join(*t.conditions), guard), **goals}

    # Use the actual prefill successor as the induction base, including every
    # saved stack word. The induction step starts with only these live fields.
    prefill = prefill_groups(program)
    t, pre, _ = prefill["published_first_choice"]
    add(
        "initial_published",
        t,
        pre,
        "true",
        frame=invariant(t, bv(0)),
        selector_output=facts([(t.x[27], "best"), (t.x[9], "budget")]),
        variant=app("bvugt", BOUND, bv(0)),
    )

    t = at_header(program).run({MAXIMUM})
    add(
        "selector_call",
        t,
        LOOP_DOMAIN,
        "true",
        frame=invariant(t, "j"),
        arguments=facts([(t.x[0], "logits"), (t.x[1], bv(VOCAB)), (t.x[30], bv(LINK))]),
        no_store=outside_writes(t, []),
    )

    good = from_selector(t, SUCCESS).run({PUBLISHED}, (False, False))
    add(
        "published",
        good,
        DOMAIN,
        "true",
        frame=invariant(good, "j"),
        token_and_budget=facts([(good.x[27], "best"), (good.x[9], "budget")]),
        token_store=outside_writes(
            good, [(indexed("out", "j"), 32, narrow("best", 32))]
        ),
    )
    bad = from_selector(t, NONFINITE).run({CLEAR}, (True, False))
    add(
        "nonfinite",
        bad,
        LOOP_DOMAIN,
        "true",
        save_bank=common(bad),
        reset_arguments=cleanup(bad),
        error_record=result(bad, 10, True),
        no_calls=immediate_calls(bad, []),
    )

    nxt = plus("j", 1)
    eos0 = eq("best", bv(151643))
    eos1 = eq("best", bv(151645))
    lim = eq(nxt, "budget")
    ctx = eq(nxt, ROOM)
    ok0 = app("not", eos0)
    ok1 = app("not", eos1)
    room = join(ok0, ok1, app("not", lim), app("not", ctx))
    pre_poll = cancelled(0xB0DFE8)
    post_poll = cancelled(0xB0E00C)
    poll = (CANCEL, [Stack(160)], [])
    step = (STEP, ["owner", "best", "logits", bv(VOCAB)], [])
    next_round_calls = [poll, step, poll]
    branches = [False] * 4
    arms = [
        ("first_eos", [True], CLEAN, eos0, 0, []),
        ("second_eos", [False, True], CLEAN, join(ok0, eos1), 0, []),
        ("output_limit", [False, False, True], CLEAN, join(ok0, ok1, lim), 1, []),
        (
            "context_limit",
            [False, False, False, True],
            CLEAN,
            join(ok0, ok1, app("not", lim), ctx),
            2,
            [],
        ),
        (
            "cancel_before",
            branches + [True, True],
            CLEAR,
            join(room, pre_poll),
            3,
            [poll],
        ),
        (
            "cancel_after",
            branches + [False, False, True],
            CLEAR,
            join(room, app("not", pre_poll), post_poll),
            3,
            next_round_calls,
        ),
        (
            "continue",
            branches + [False, True],
            HEADER,
            join(room, app("not", pre_poll), app("not", post_poll)),
            None,
            next_round_calls,
        ),
    ]
    for name, choices, dest, guard, reason, calls in arms:
        t = good.at(PUBLISHED).run({dest}, choices)
        goals = {"calls": immediate_calls(t, calls)}
        if reason is None:
            old_rank = minus(BOUND, "j")
            new_rank = minus(BOUND, t.x[19])
            goals.update(
                frame=invariant(t, nxt),
                no_store=outside_writes(t, []),
                next_index=join(
                    app("bvugt", t.x[19], "j"), app("bvult", t.x[19], BOUND)
                ),
                remaining=join(
                    app("bvugt", new_rank, bv(0)),
                    app("bvult", new_rank, old_rank),
                    eq(new_rank, minus(old_rank, ONE)),
                ),
            )
        else:
            count = bv(0) if reason == 3 else nxt
            goals.update(
                save_bank=common(t),
                reset_arguments=cleanup(t),
                completion=outside_writes(
                    t, [("result", 64, count), (plus("result", 8), 8, bv(reason, 8))]
                ),
            )
        add(name, t, DOMAIN, guard, **goals)
    return out, [name for name, *_ in arms]


def prove(rows, branches, solver, selected=None):
    symbols = {f"r{i}" for i in range(31)} | {
        "n",
        "cap",
        "budget",
        "ln",
        "capture",
        "logits",
        "out",
        "outlen",
        "owner",
        "result",
        "i",
        "j",
        "frame",
        "best",
        "prompt",
        "status",
        "events",
        "events_b0dfe8",
        "status_b0dfe8",
        "events_b0e00c",
        "status_b0e00c",
    }
    for t, _, _ in rows.values():
        symbols.update(t.fresh)
    text = uf_declarations() + declarations(symbols)
    queries = {}
    for name, (t, pre, checks) in rows.items():
        guards = join(*t.conditions)
        for k, v in checks.items():
            h = pre if k == "exact_guard" else join(pre, guards)
            queries[name + "." + k] = join(h, app("not", v))
        queries[name + ".feasible"] = join(pre, guards)
    guards = [join(*rows[n][0].conditions) for n in branches]
    disjoint = [
        app("not", join(a, b)) for i, a in enumerate(guards) for b in guards[i + 1 :]
    ]
    queries["emission.partition"] = join(
        DOMAIN, app("not", join(app("or", *guards), *disjoint))
    )
    if selected:
        queries = {selected: queries[selected]}
    script = "".join(
        "(push)(assert " + value + ")(check-sat)(pop)\n" for value in queries.values()
    )
    return dict(zip(queries, solve(solver, text + script), strict=True))


MUTATIONS = [
    ("use_previous_budget", 0xB0DFB0, 0xF9400FE9, "published.token_and_budget"),
    ("lose_word_stride_after_first", 0xB0DFB4, 0xB8336B1B, "published.token_store"),
    ("overwrite_saved_frame", 0xB0DFB4, 0xF90023FB, "published.frame"),
    ("halve_nonfinite_code", 0xB0E028, 0xD349FC08, "nonfinite.error_record"),
    ("lose_logit_byte_extent", 0xB0DDFC, 0xF85E03B6, "nonfinite.reset_arguments"),
    ("skip_one_output_index", 0xB0E010, 0x91000A73, "continue.remaining"),
]


def run(elf, solver, negative):
    with elf.open("rb") as f:
        h = hashlib.file_digest(f, "sha256").hexdigest()
    require(h in IMAGES, "unrecognized service")
    entries = layouts()
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        integration.bind_code(elf, d, h, entries)
        raw = {n: (d / (n + ".bin")).read_bytes() for n in entries}
    rows, branches = groups(prog(raw))
    goals = prove(rows, branches, solver)
    require(
        all(
            v == ("sat" if k.endswith(".feasible") else "unsat")
            for k, v in goals.items()
        ),
        f"selector loop obligation: {[(k, v) for k, v in goals.items() if v != ('sat' if k.endswith('.feasible') else 'unsat')]}",
    )
    controls = []
    if negative:
        for name, pc, word, goal in MUTATIONS:
            edited = {**raw, "generate": patch(raw["generate"], BASE, pc, word)}
            mutated, arms = groups(prog(edited))
            require(
                prove(mutated, arms, solver, goal)[goal] == "sat",
                f"missing semantic counterexample: {name}",
            )
            controls.append(name)
    deps = [
        "generation-prefill-evidence.json",
        "first-max-evidence.json",
        "generation-emission-evidence.json",
        "generation-cleanup-evidence.json",
    ]
    pre, sel, emit, end = [json.loads((HERE / name).read_text()) for name in deps]
    require(
        all(
            any(x["elf_sha256"] == h for x in record["images"].values())
            for record in (pre, sel, emit, end)
        ),
        "predecessor ELF identity",
    )
    selector = sel["components"]
    require(
        selector["vocabulary"] == VOCAB
        and selector["success_x0"] == "(index << 32) | 0xa00"
        and selector["nonfinite_x0"] == "0xa01"
        and selector["caller_nonfinite_payload"] == 10
        and all(selector["symbols"][k] == entries[k] for k in ("first_max", "generate"))
        and all(
            selector["machine_cuts"][group][k] == "unsat"
            for group in ("success", "first_nonfinite")
            for k in ("untouched_abi", "no_memory_writes", "original_return")
        ),
        "wrong selector return contract",
    )
    require(
        pre["common_machine_results"]["semantic_goals"]["published_first_choice.frame"]
        == "unsat"
        and emit["checked_result"]["next_selection"] == hex(HEADER)
        and emit["checked_result"]["cut_after_selected_token_store"] == hex(PUBLISHED)
        and end["common_native_results"]["original_caller_sp_restored_bytes"] == 160,
        "incompatible prefill, emission or return proof",
    )
    return {
        "elf_sha256": h,
        "symbols_sha256": {n: entries[n]["sha256"] for n in entries},
        "dependencies": {
            p: hashlib.sha256((HERE / p).read_bytes()).hexdigest() for p in deps
        },
        "selector_header_pc": hex(HEADER),
        "selector_link_pc": hex(LINK),
        "published_pc": hex(PUBLISHED),
        "nonfinite_cleanup_pc": hex(CLEAR),
        "source_iteration_bound": "min(budget, capacity - prompt_length)",
        "semantic_goals": goals,
        "controls": controls,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
