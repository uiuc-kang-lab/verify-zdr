#!/usr/bin/env python3
"""Qualify the last head-scratch state and the public request cleanup on the cleared image."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path
from types import FunctionType

from check_writes import HERE, ROOT, integration, require

# isort: split
import generation_cleanup as generation
import kv_lifetime_owner as owner
from attention_stack import metadata
from check_large_zero import solve
from check_numerical import DECODER
from check_step_value import change, digest, rejects
from generation_zero import all_lengths
from native_profile import catalog
from session_bridge import graph, transfer
from session_lifetime import changes, footprint, last_caller, saved_simd


def at(fn, **bindings):
    return FunctionType(fn.__code__, {**fn.__globals__, **bindings}, fn.__name__)


def clean(raw, e, solver):
    g, r, m = [int(e[n]["pc"], 16) for n in ("generate", "decoder_reset", "memset")]
    go = at(
        generation.caller,
        GENERATE=g,
        RESET=r,
        MEMSET=m,
        CLEAR=g + 0x100,
        PRESERVE=g + 0x110,
        RET=g + 0x148,
    )
    post = at(
        generation.checked_bytes, OLD_SUFFIX=(generation.F - 848, generation.F - 336)
    )
    routes = {}
    for clear in (False, True):
        for empty in (False, True):
            events, sites = go(raw["generate"], raw["decoder_reset"], clear, empty)
            post(events, clear, empty, solver)
            routes[
                f"{'clear' if clear else 'keep'}_{'empty' if empty else 'nonempty'}_logits"
            ] = len(sites)
    reset = at(owner.reset, RESET=r, MEMSET=m)(raw["decoder_reset"])
    drop = at(
        owner.workspace,
        DROP=int(e["workspace_drop"]["pc"], 16),
        DEALLOCATE=int(e["deallocator"]["pc"], 16),
    )(raw["workspace_drop"], solver)
    return {
        "generation_routes": routes,
        "cache_and_owner_reset": reset,
        "zero_implementation": all_lengths(raw["memset"], solver),
        "workspace_destructor_to_allocator_calls": drop,
    }


def geometry(solver):
    # S is incoming bounded-chat SP. G, D and H are generation, decoder
    # and helper active SP. The initial 512-byte interval is H+32..H+544.
    src = """(set-logic QF_LIA)
(declare-const s Int)(declare-const byte Int)(declare-const store Int)
(assert (and (<= 1248 s)(< s 18446744073709551616)(= (mod s 16) 0)))
(define-fun chat () Int (- s 208))(define-fun gen () Int (- chat 160))
(define-fun decoder () Int (- gen 224))(define-fun helper () Int (- decoder 656))
(define-fun at () Int (+ helper 32 byte))
"""
    goals = {
        "chat_interval": "(and (= (+ helper 32) (- s 1216))(= (+ helper 544) (- s 704)))",
        "generation_interval": "(and (= (+ helper 32) (- gen 848))(= (+ helper 544) (- gen 336)))",
        "attention_overlap": "(= (- decoder 288) (+ helper 32 336))",
        "normal_post_step_frames": "(=> (and (<= 0 byte)(< byte 512)(>= store (- gen 192))) (< at store))",
        "normal_text_frames": "(=> (and (<= 0 byte)(< byte 512)(>= store (- chat 192))) (< at store))",
        "zero_and_reuse": "(= (+ 336 8 120 48) 512)",
    }
    answers = solve(
        solver,
        src
        + "(check-sat)"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values()),
    )
    require(answers == ["sat"] + ["unsat"] * len(goals), "bad nested frame geometry")
    return list(goals)


def run(reference, elf, solver, negative):
    blocked = json.loads((HERE / "step-value-evidence.json").read_text())
    require(
        all(digest(ROOT / p) == h for p, h in blocked["files_sha256"].items()),
        "changed decoder certificate inputs",
    )
    fixed = json.loads((HERE / "layout.json").read_text())
    new, old = elf.read_bytes(), reference.read_bytes()
    h = hashlib.sha256(new).hexdigest()
    oh = hashlib.sha256(old).hexdigest()
    require(
        h == fixed["sha256"] == blocked["candidate_elf_sha256"], "incorrect cleared ELF"
    )
    bind = {
        **fixed["entries"],
        **json.loads((HERE / "session-layout.json").read_text()),
    }
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, h, bind)
        raw = {n: (d / (n + ".bin")).read_bytes() for n in bind}
    prior = {}
    for n in (
        "first-max",
        "generation-prefill",
        "generation-emission",
        "generation-cleanup",
        "text-decode",
    ):
        p = DECODER / (n + "-evidence.json")
        r = json.loads(p.read_text())
        require(
            oh == r["images"]["original"]["elf_sha256"],
            "incorrect published reference ELF",
        )
        prior[n] = digest(p)
    transferred = {}
    for n in (
        "generate",
        "chat_bounded",
        "text_decode",
        "token_push",
        "max",
        "decoder_reset",
        "workspace_drop",
        "cancel",
        "poll",
        "memset",
        "cp",
        "cp_c",
        "sysret",
        "errno",
    ):
        tx, a, x = catalog(old, bind[n])
        ty, b, y = catalog(new, bind[n])
        transferred[n] = transfer(
            n, x, y, int(a["pc"], 16), int(b["pc"], 16), old, new, tx, ty
        )
    article = (HERE.parent / "direct-kv/step_slices.rs").read_text()
    last = last_caller(raw, bind, article)
    physical = footprint(raw, bind)
    bridge = graph(raw, bind, new)
    result = clean(raw, bind, solver)
    mutations = {}
    if negative:
        mutations = changes(raw, bind, article, change, rejects)

        def bad(k, v):
            return {**raw, k: v}

        original = raw["token_push"]
        n = "token_push"
        tx, a, x = catalog(old, bind[n])
        ty, b, y = catalog(new, bind[n])
        mutations["shift_vocabulary_base"] = rejects(
            lambda: transfer(
                n,
                x,
                change(original, 0xA8, bit=1 << 10),
                int(a["pc"], 16),
                int(b["pc"], 16),
                old,
                new,
                tx,
                ty,
            ),
            "different vocabulary table",
        )
        # A real reset instruction's count and a real chat frame decrement.
        r, m = [int(bind[k]["pc"], 16) for k in ("decoder_reset", "memset")]
        rs = at(owner.reset, RESET=r, MEMSET=m)
        mutations["change_caller_simd_restore"] = rejects(
            lambda: saved_simd(
                {**raw, "silu": change(raw["silu"], 0x3F0, bit=2)}, bind
            ),
            "different SIMD save/restore",
        )
        mutations["shorten_cache_reset"] = rejects(
            lambda: rs(change(raw["decoder_reset"], 28, word=0xD37FF902)),
            "cache zero span",
        )
        mutations["move_terminal_stack_into_retired_span"] = rejects(
            lambda: graph(
                bad("text_decode", change(raw["text_decode"], 0, bit=1 << 19)),
                bind,
                new,
            ),
            "unsupported stack/frame edge text_decode 0x4 -608",
        )
    return {
        "image": h,
        "historical_image": oh,
        "decoder_qualification_record": digest(HERE / "step-value-evidence.json"),
        "historical_contracts": prior,
        "session_machine_correspondence": transferred,
        "last_decoder_suffix": [[hex(k), v] for k, v in last.items()],
        "normal_decoder_and_chat_scratch": physical,
        "decoder_entry_simd_provenance": saved_simd(raw, bind),
        "stable_metadata": metadata(
            raw["attention"], int(bind["attention"]["pc"], 16), solver
        ),
        "terminal_control_flow": bridge,
        "geometry": geometry(solver),
        "owner_cleanup": result,
        "mutations": mutations,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.reference, a.elf, a.solver, a.controls), indent=2))
