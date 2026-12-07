#!/usr/bin/env python3
"""Replay the unaltered receive process on random and fixed issuing bits."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import tempfile

import stage_receipt_game_term as stage
import check_issued_membership as membership

issued = membership.issued
# These are bound event arguments. In the initiator role these last two keys
# are T_i_send and T_i_recv, in that order.
ARGS = ("pk, prologue, point1, payload1, tag1, point2, payload2, tag2, "
        "send_key, recv_key, counter, ciphertext, plaintext")
QUERY = ("query pk:G_t, prologue:bitstring, point1:G_t, payload1:bitstring, tag1:bitstring, "
         "point2:G_t, payload2:bitstring, tag2:bitstring, send_key:key_t, recv_key:key_t, "
         "counter:counter_t, ciphertext:bitstring, plaintext:bitstring, observed:bitstring;\n"
         f"event(issued_receipt({ARGS}, observed)) ==> event(rcvd_msg_initiator({ARGS})) && "
         "dec(ciphertext, empty_bitstring, recv_key, counter_to_nonce(counter)) = injbot(plaintext) && "
         "counter = counter_0 && observed = packet_frame(receipt_digest(ciphertext)).")
EXPECTED = ("RESULT Proved forall observed, plaintext, ciphertext, tag2, payload2, tag1, payload1, prologue: bitstring, "
            "counter: counter_t, recv_key, send_key: key_t, point2, point1, pk: G_t; "
            f"event(issued_receipt({ARGS}, observed)) ==> (event(rcvd_msg_initiator({ARGS})) && "
            "(dec(ciphertext, empty_bitstring, recv_key, counter_to_nonce(counter)) = injbot(plaintext)) && "
            "(counter = counter_0) && (observed = packet_frame(receipt_digest(ciphertext))))")


def replay(work):
    parent, original = membership.entities()
    if stage.terms.load_game(stage.ROOT) != original:
        raise ValueError("original cryptographic source differs")
    queries = re.findall(r"(?ms)^query\b.*?\.", original)
    scripts = re.findall(r"(?s)\bproof\s*\{.*?\}", original)
    if len(queries) != 4 or len(scripts) != 1 or sum("issued_receipt(" in q for q in queries) != 1:
        raise ValueError("changed issued process query set")
    source = stage.generated(original)
    model = original
    for q in queries:
        model = issued.once(model, q, QUERY if "issued_receipt(" in q else "")
    model = issued.once(model, scripts[0], membership.SCRIPT)
    def check(bit):
        case = model if bit == "random" else issued.once(model, "new secret_bit : bool;", f"let secret_bit = {bit} in")
        if stage.generated(case) != source:
            raise ValueError("specialization changed the extracted receive rule")
        log = issued.run(work, bit, case)
        proved = [line for line in log.splitlines() if line.startswith("RESULT ")]
        if proved != [EXPECTED] or log.splitlines().count("All queries proved.") != 1 or "\nError:" in log:
            raise ValueError("unexpected CryptoVerif receipt verdict: " + repr(proved))
        return bit, issued.digest(case)
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases = dict(pool.map(check, ("random", "false", "true")))
    record = {
        "schema": "issued-initiator-receipt-rule-v1",
        "issued_game_sha256": issued.digest(original),
        "issued_parent_sha256": membership.PARENT_PIN,
        "prior_bound_names": sorted(parent["computational_bounds"]),
        "computational_bounds_and_costs_sha256": issued.digest(json.dumps(
            {k: parent[k] for k in ("computational_bounds", "time_aliases")}, sort_keys=True, separators=(",", ":"))),
        "cases_sha256": cases, "query": QUERY, "exact_verdict": EXPECTED, "generated_source_sha256": issued.digest(source),
        "input_channel": "c_N_init_recv", "arguments": ["counter_rcvd", "ciphertext_data_rcvd"],
        "output_channel": "c_client_receipt", "output_term": "packet_frame(receipt_digest(ciphertext_data_rcvd))",
        "receive_counter_table_key": ["(context,is_initiator,i_N_init_parties)", "counter_rcvd"],
        "digest_sort": "bitstring -> bitstring", "interpretation": "C::digest over the received ciphertext body; frame uses BE32 length",
        "inputs_sha256": {p.name: issued.noise.digest(p) for p in stage.INPUTS if p.name != "receipt-game-term-evidence.json"},
        **{k: parent[k] for k in ("cryptoverif", "tool_sha256", "archive_sha256", "library_sha256")},
    }
    return source, record


def verify_evidence():
    with tempfile.TemporaryDirectory() as tmp:
        source, actual = replay(Path(tmp))
    if actual != json.loads((stage.HERE / "receipt-game-term-evidence.json").read_bytes()):
        raise ValueError("source-derived receipt record differs from the archived evidence")
    return source


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work", type=Path, help="retain the three fresh CryptoVerif games and transcripts")
    args = cli.parse_args()
    if args.work:
        work = args.work.resolve()
        work.mkdir(parents=True)
        _, result = replay(work)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            _, result = replay(Path(tmp))
    print(json.dumps(result, indent=2, sort_keys=True))
