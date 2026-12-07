#!/usr/bin/env python3
"""Check the complete receive-counter table inventory and replay four source correspondences."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1] if (HERE / "issued_game.py").is_file() else Path(os.environ.get("ZDR_ROOT", Path.cwd())).resolve()
PROOF = ROOT / "proof/shared-responder-v2"
sys.path.insert(0, str(PROOF))
import check_receipt_game_term as term
import check_issued_membership as membership

issued = membership.issued
reify = term.stage.reify
TERM_PIN = "08da9a3a47c0bad0a272751479c0a23f220dabd7c1c8b44e0ed6a18cc13e5950"
ROLES = (("initiator", "i", "init", "i_Nir"), ("responder", "r", "resp", "i_Nrr"))
DECL = "table rcvd_counters(bitstring, counter_t)."
GET = "get rcvd_counters(=side_index, =counter_rcvd) in processmsgfail else"
INSERT = "insert rcvd_counters(side_index, counter_rcvd);"
DEFS = """event recv_cell_hit(bitstring,counter_t).
event recv_cell_insert(bitstring,counter_t).
event recv_table_seeded.
query event(recv_table_seeded) ==> false.
event recv_i_source(bitstring).
event recv_r_source(bitstring).
query key:bitstring; event(recv_i_source(key)) && event(recv_r_source(key)) ==> false.
query key:bitstring, count:counter_t; event(recv_cell_hit(key,count)) ==> event(recv_cell_insert(key,count)) && count = counter_0.
query key:bitstring, count:counter_t; event(recv_cell_insert(key,count)) ==> count=counter_0 && is_initiator <> is_responder && (event(recv_i_source(key)) || event(recv_r_source(key))).
"""
EXPECTED = (
    "RESULT Proved forall count: counter_t, key: bitstring; event(recv_cell_insert(key, count)) ==> ((count = counter_0) && (is_initiator <> is_responder) && (event(recv_i_source(key)) || event(recv_r_source(key))))",
    "RESULT Proved forall count: counter_t, key: bitstring; event(recv_cell_hit(key, count)) ==> (event(recv_cell_insert(key, count)) && (count = counter_0))",
    "RESULT Proved forall key: bitstring; event(recv_i_source(key)) && event(recv_r_source(key)) ==> false",
    "RESULT Proved event(recv_table_seeded) ==> false",
)


def sites(role, short, abbrev, replica):
    address = f"(context,is_{role}, i_N_{abbrev}_parties)"
    receive = (f"let processmsgsucc(plaintext_data_rcvd: bitstring) = process_msg({address}, "
               f"counter_rcvd, ciphertext_data_rcvd, T_{short}_recv) in")
    incoming = (f"! {replica}<=n_M in(c_N_{abbrev}_recv, "
                "(counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring));")
    plaintext = "plaintext_data" if short == "i" else "plaintext"
    send = (f"prepare_msg({address}, secret_bit_{short.upper()}, "
            f"{plaintext}_0, {plaintext}_1, counter, T_{short}_send)")
    return address, receive, incoming, send


def inventory(program, library):
    tokens = reify.tokens(program)
    calls = [sites(*role) for role in ROLES]
    usages = {
        "rcvd_counters": (DECL, GET, INSERT),
        "sent_counters": ("table sent_counters(bitstring,counter_t).",
                          "get sent_counters(=side_index,=counter) in preparemsgfail else",
                          "insert sent_counters(side_index,counter);"),
        "process_msg": ("letfun process_msg(", *(incoming + receive for _, receive, incoming, _ in calls)),
        "prepare_msg": ("letfun prepare_msg(", *(send for _, _, _, send in calls)),
    }
    for symbol, fragments in usages.items():
        found = {i for i, t in enumerate(tokens) if t == symbol}
        expected = {reify.one(tokens, f) + reify.tokens(f).index(symbol) for f in fragments}
        if found != expected or symbol in library:
            raise ValueError("source inventory differs for " + symbol)
    # The only receiving role invocations are in the original parallel root; both
    # actual receive-site occurrences are in the corresponding replicated role.
    bounds = [reify.one(tokens, mark) for mark in ("let initiator(", "let responder(", "process in(c_start,());")]
    for i, ((role, _, _, _), (_, receive, _, _)) in enumerate(zip(ROLES, calls)):
        if not bounds[i] < reify.one(tokens, receive) < bounds[i + 1]:
            raise ValueError("receive site outside " + role)
        reify.one(tokens, f"const is_{role}:side.")
    root_roles = "(initiator(i_C,key_hash,prologue,S_r_pub,secret_bit)|responder(i_C,key_hash,prologue,S_r_priv,S_r_pub,secret_bit))"
    root_at = reify.one(tokens, root_roles)
    for role in ("initiator", "responder"):
        if [i for i, t in enumerate(tokens) if t == role] != [
                reify.one(tokens, f"let {role}(") + 1, root_at + reify.tokens(root_roles).index(role)]:
            raise ValueError("extra role call: " + role)
    return {symbol: len(fragments) for symbol, fragments in usages.items()}


def monitor(program):
    start = "in(c_start, ());"
    changes = [(DECL, DECL + "\n" + DEFS),
               (start, start + "\n  get rcvd_counters(initial_key:bitstring, initial_counter:counter_t) in event_abort recv_table_seeded else"),
               (GET, GET.replace("in processmsgfail", "in (event recv_cell_hit(side_index,counter_rcvd); processmsgfail)")),
               (INSERT, INSERT + "\n  event recv_cell_insert(side_index,counter_rcvd);")]
    for role in ROLES:
        address, receive, _, _ = sites(*role)
        changes.append((receive, f"event recv_{role[1]}_source({address});\n      " + receive))
    model = program
    for old, new in changes:
        model = issued.once(model, old, new)
    restored = model
    for old, new in reversed(changes):
        restored = issued.once(restored, new, old)
    if restored != program:
        raise ValueError("monitor erasure differs from the original source")
    return model


def replay(work):
    parent, original = membership.entities()
    term_receipt = PROOF / "receipt-game-term-evidence.json"
    if issued.noise.digest(term_receipt) != TERM_PIN:
        raise ValueError("unexpected receipt-term parent")
    prior = json.loads(term_receipt.read_bytes())
    if (prior["issued_game_sha256"] != issued.digest(original)
            or prior["generated_source_sha256"] != issued.digest(term.stage.generated(original))):
        raise ValueError("different original game or receive rule")
    library = set(reify.tokens(issued.noise.LIBRARY.read_text(encoding="latin-1")))
    counts = inventory(original, library)
    queries = re.findall(r"(?ms)^query\b.*?\.", original)
    scripts = re.findall(r"(?s)\bproof\s*\{.*?\}", original)
    if len(queries) != 4 or len(scripts) != 1:
        raise ValueError("issued proof obligations differ")

    def run(bit):
        program = original if bit == "random" else issued.once(original, "new secret_bit : bool;", f"let secret_bit = {bit} in")
        if inventory(program, library) != counts or term.stage.generated(program) != term.stage.generated(original):
            raise ValueError("bit specialization changed receive accounting")
        full = monitor(program)
        model = full
        for query in queries:
            model = issued.once(model, query, "")
        model = issued.once(model, scripts[0], membership.SCRIPT)
        log = issued.run(work, bit, model)
        verdicts = [line for line in log.splitlines() if line.startswith("RESULT ")]
        if verdicts != list(EXPECTED) or log.splitlines().count("All queries proved.") != 1 or "\nError:" in log:
            raise ValueError("unexpected receive-cell verdicts: " + repr(verdicts))
        return bit, {"original": issued.digest(program), "full_with_monitor": issued.digest(full),
                     "structural_proof_view": issued.digest(model)}

    with ThreadPoolExecutor(max_workers=2) as workers:
        cases = dict(workers.map(run, ("random", "false", "true")))
    return {
        "schema": "issued-receive-counter-inventory-v1", "issued_game_sha256": issued.digest(original),
        "term_receipt_sha256": TERM_PIN, "computational_bounds_and_costs_sha256": prior["computational_bounds_and_costs_sha256"],
        "source_occurrence_counts": counts, "exact_verdicts": list(EXPECTED), "cases_sha256": cases,
        "receive_cell": ["context", "role tag", "party replica", "counter"],
        "scope": [
            "The original starting process has an empty receive table before issuance.",
            "Only the two addressed receive calls reach process_msg. Send calls use the separate sent_counters table.",
            "The two roles have disjoint receive-table addresses. The receive-input replica and ciphertext are absent from that address.",
            "The zero check precedes lookup. On a miss the monitored insertion completes before decryption, including when decryption fails.",
            "The monitored startup lookup has no reachable success branch. Erasing the monitors restores each complete original source.",
            "Physical or unjournaled calls, scheduler completeness and deployment starting state require independent evidence.",
        ],
        **{k: parent[k] for k in ("cryptoverif", "archive_sha256", "library_sha256", "tool_sha256")},
    }


def verify_evidence():
    with tempfile.TemporaryDirectory() as tmp:
        actual = replay(Path(tmp))
    if actual != json.loads((HERE / "receipt-cell-inventory.json").read_bytes()):
        raise ValueError("receive table inventory differs from archived evidence")
    return actual


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work", type=Path, help="retain fresh proof transcripts")
    args = cli.parse_args()
    if args.work:
        args.work.mkdir(parents=True)
        result = replay(args.work.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp))
    print(json.dumps(result, indent=2, sort_keys=True))
