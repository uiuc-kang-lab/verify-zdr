#!/usr/bin/env python3
"""Check addressed game submissions, their finite budgets and the underlying packet proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

import check_dummy_game
import check_executable_observer as base
import query_resources as resources

HERE = resources.HERE
DRIVER = HERE / "query_driver.rs"
VECTORS = HERE / "query_driver_vectors.rs"

# The old text must occur once and each edit must fail at a semantic obligation.
MUTATIONS = {
    "drop_forwarded_submission": ("dispatch", "p.submit(call);", "let _ = call;"),
    "charge_wrong_attempt_context": ("Driver::ask",
        "let ctx=if init {self.attempts.slots[id].owner} else {id};", "let ctx=id;"),
    "reuse_application_message_slot": ("Call::address",
        "self.message_slot() as u128 + 1", "self.message_slot() as u128 + 2"),
    "reopen_abandoned_lane": ("Driver::feedback", "{Phase::Open} else {Phase::Closed}",
        "{Phase::Open} else {Phase::Fresh}"),
    "responder_receive_fabricated_ack": ("Driver::responder_has_no_ack",
        "Feedback::Output=>!matches!(ch,Input::ResponderReceive),", "Feedback::Output=>true,"),
    "ignore_command_limit": ("bounded",
        "let n=if budget<commands.len() {budget} else {commands.len()};", "let n=commands.len();"),
    "miss_one_responder_port": ("resource_bound",
        "ensures traffic_count(xs)<=4*client_cap(e,c)+3*e", "ensures traffic_count(xs)<=4*client_cap(e,c)+2*e"),
}


def driver_phase(verus, rustc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        flags = [verus, "--crate-type", "lib", "--crate-name", "query_driver", "--num-threads", "1",
                 "--triggers-mode", "silent", "--out-dir", work]
        verified = base.strict([*flags, "--no-cheating", "--compile", DRIVER], work)
        if verified != 40:
            raise ValueError(f"unexpected number of verified driver obligations: {verified}")
        base.capture([rustc, "--edition=2021", VECTORS, "-L", f"dependency={verus.parent}",
                      "--extern", f"query_driver={work}/libquery_driver.rlib", "-o", work / "vectors"], work)
        runtime = json.loads(base.capture([work / "vectors"], work)[1])
        if runtime != {"zero_epochs_prefixes": 7, "interleaved_prefixes": 46, "zero_attempts_prefixes": 12}:
            raise ValueError(f"unexpected runtime coverage: {runtime}")

        rejected = {}
        source = DRIVER.read_text()
        for label, (function, before, after) in MUTATIONS.items():
            mutated = check_dummy_game.GAME.replace_once(source, before, after)
            article = work / DRIVER.name
            article.write_text(mutated)
            rc, log = base.capture([*flags, "--verify-root", "--verify-function", function, article], work, ok=False)
            diagnostic = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$", log, re.M)
            if (not rc or not diagnostic or not re.search(r"query_driver\.rs:\d+:\d+", log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                    or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
                raise ValueError(f"{label} did not fail its proof obligation\n{log}")
            rejected[label] = {"function": function, "diagnostic": diagnostic[1]}

    return {
        "verified": verified, "prefix_vectors": runtime, "semantic_controls": rejected,
        "rustc": base.capture([rustc, "--version"], HERE)[1].strip(),
        "tools_sha256": {n: base.sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")},
    }


def reject(thunk, message):
    try:
        thunk()
    except ValueError as exc:
        if message in str(exc):
            return
        raise
    raise ValueError("expected rejection: " + message)


def envelopes():
    packet = resources.underlying()
    cases = [
        # E, A, K, expected (n_C, n_S), per-port (client, responder), setup, traffic/total caps.
        (0, 7, None, (1, 1), (0, 0), (1, 0), (0, 1)),
        (3, 0, None, (3, 1), (0, 3), (1, 3), (9, 16)),
        (2, 3, 0, (2, 3), (0, 0), (0, 0), (0, 0)),
        (3, 5, 2, (3, 5), (2, 2), (1, 2), (2, 2)),
        (2, 3, None, (2, 3), (3, 2), (1, 2), (18, 23)),
    ]
    rows = []
    for e, a, k, (nc, ns), (client, responder), (boot, ctx), (traffic, total) in cases:
        result = resources.specialize(e, a, k)
        caps = {port: client if owner == "client" else responder for port, (_, owner) in resources.PORTS.items()}
        ranges = {"q_" + name: [0, caps[port]] for port, (name, _) in resources.PORTS.items()}
        if (result["replication"] != {"n_C": nc, "n_S": ns, "n_M": 1} or result["driver_query_caps"] != caps
                or result["setup_caps"] != {"c_start": boot, "c_new_context": ctx, "c_public_prologue": ctx}
                or result["finite_maximum_over_integer_query_bounds"] != ranges
                or (result["maximum_traffic_submissions"], result["maximum_all_submissions"]) != (traffic, total)):
            raise ValueError(f"wrong resource envelope for {(e, a, k)}")

        def expected(expr):
            for port, (name, _) in resources.PORTS.items():
                expr = expr.replace("#" + port, "q_" + name)
            for token, value in (("n_C", nc), ("n_S", ns), ("n_M", 1)):
                expr = re.sub(r"\b" + token + r"\b", str(value), expr)
            return expr

        if (result["bit_secrecy"] != expected(packet["bit_secrecy"])
                or result["time_aliases"] != {t: expected(expr) for t, expr in packet["time_aliases"].items()}):
            raise ValueError("resource specialization changed a non-budget term")
        rows.append({"budget": result["budget"], "replication": result["replication"],
                     "envelope_sha256": hashlib.sha256(json.dumps(result, sort_keys=True).encode()).hexdigest()})

    game, driver = resources.generate(), DRIVER.read_text()
    reject(lambda: resources.check_interface(game.replace("i_Nrs<=n_M", "i_Nrs<=n_S"), driver),
           "different replication")
    swapped = driver.replace('"c_config_initiator"', '"SWAP"').replace('"c_init2resp_recv"', '"c_config_initiator"').replace('"SWAP"', '"c_init2resp_recv"')
    reject(lambda: resources.check_interface(game, swapped), "different executable CryptoVerif port names")
    alias = min(packet["time_aliases"])
    removed = {t: expr for t, expr in packet["time_aliases"].items() if t != alias}
    reject(lambda: resources.check_aliases(packet | {"time_aliases": removed}), "cyclic or missing")
    cyclic = packet["time_aliases"] | {alias: alias}
    reject(lambda: resources.check_aliases(packet | {"time_aliases": cyclic}), "cyclic or missing")
    reject(lambda: resources.check_aliases(packet | {"bit_secrecy": packet["bit_secrecy"] + " + #c_extra"}), "different eligible")
    for bad in (-1, 2**64, True):
        reject(lambda: resources.specialize(1, 1, bad), "unsigned 64-bit")
    return {"cases": rows, "time_aliases": len(packet["time_aliases"]), "traffic_ports": sorted(resources.PORTS),
            "controls": ["changed_message_replication", "swapped_oracles", "missing_alias", "alias_cycle",
                         "extra_resource", "negative_budget", "oversized_budget", "boolean_budget"]}


def game_phase():
    original = resources.underlying()
    fresh = check_dummy_game.packet()
    # A bootstrapped verifier on another supported OS may have a different binary hash.
    if {k: v for k, v in fresh.items() if k != "tool_sha256"} != {k: v for k, v in original.items() if k != "tool_sha256"}:
        raise ValueError("fresh CryptoVerif results differ from the pinned packet receipt")
    return {k: fresh[k] for k in ("game_sha256", "queries_proved", "receipt_leaks_plaintext",
                                   "cryptoverif", "library_sha256", "tool_sha256")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--phase", choices=["driver", "game", "all"], default="all")
    opts = parser.parse_args()
    result = {"packet_receipt_sha256": resources.RECEIPT_SHA, "envelopes": envelopes()}
    if opts.phase in ("driver", "all"):
        if not opts.verus:
            parser.error("source scripts/env.sh or provide --verus")
        result["driver"] = driver_phase(opts.verus.resolve(), opts.rustc)
    if opts.phase in ("game", "all"):
        result["game"] = game_phase()
    inputs = [DRIVER, VECTORS, Path(__file__).resolve(), HERE / "query_resources.py", HERE / "check_dummy_game.py",
              HERE / "check_executable_observer.py", *[resources.ROOT / path for path in resources.underlying()["input_sha256"]]]
    result["inputs_sha256"] = {str(p.relative_to(resources.ROOT)): base.sha(p) for p in sorted(set(inputs))}
    print(json.dumps(result, indent=2, sort_keys=True))
