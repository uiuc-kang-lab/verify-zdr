"""Check the initiator's handshake origin before any application operation."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKETS = HERE.parent / "noise-packets"
sys.path.insert(0, str(PACKETS))
import check_dummy_game as packets

TYPES = ["G_t", "bitstring", "G_t", "bitstring", "bitstring",
         "G_t", "bitstring", "bitstring", "key_t", "key_t"]
INIT = "context, S_r_pub, prologue, E_i_pub_sent, payload1, payload1_enc, E_r_pub_rcvd, payload2_rcvd, payload2_enc_rcvd, T_i_send, T_i_recv"
RESP = "context, S_r_pub, prologue, E_i_pub_rcvd, payload1_rcvd, payload1_enc_rcvd, E_r_pub_sent, payload2, payload2_enc, T_r_recv, T_r_send"


FIELDS = "pk, binding, ei, p1, tag1, er, p2, tag2, request_key, response_key"
QUERY = f"inj-event(accepted_nk(epoch, {FIELDS})) ==> inj-event(prepared_nk(epoch, {FIELDS}))"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(before)
    return source.replace(before, after)


def generate():
    source = packets.generate()
    if sha(source.encode()) != "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215":
        raise ValueError("changed parent game")
    packets.interface(source)
    fields = FIELDS.split(", ")
    declarations = "".join(f"event {name}(n_C, {', '.join(TYPES)}).\n" for name in ("accepted_nk","prepared_nk"))
    query = "query epoch <= n_C, " + ", ".join(f"{f}: {t}" for f,t in zip(fields,TYPES)) + ";\n"
    query += f"  {QUERY}.\n"
    source = once(source, "(* Authentication *)", "(* Authentication *)\n" + declarations + query)
    source = once(source, "    out(c_wait_before_2nd_part, Ok);",
                  f"    event accepted_nk({INIT});\n    out(c_wait_before_2nd_part, Ok);")
    site = "        out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok,"
    return once(source, site, f"        event prepared_nk({RESP});\n" + site)


def check(work):
    game = packets.GAME
    game.OUT = work
    receipt = json.loads((PACKETS / "length-dummy-evidence.json").read_text())["packet"]
    noise = game.noise
    if sha(noise.LIBRARY.read_bytes()) != receipt["library_sha256"]:
        raise ValueError("different CryptoVerif assumptions library")
    version = subprocess.check_output([noise.TOOL, "-help"], text=True).splitlines()[0]
    if not version.startswith("Cryptoverif 2.13."):
        raise ValueError(version)
    source = generate()
    record, output = game.model_proof("origin",source)
    targets = dict(game.TARGETS, handshake_origin=QUERY)
    results = game.noise.require_complete(output,targets)
    bound = results["handshake_origin"]
    aliases = dict(re.findall(r"^RESULT (time_\d+) = (.+)$", output, re.M))
    needed = set(re.findall(r"\btime_\d+\b", bound))
    times = {}
    while needed:
        key = needed.pop()
        if key not in times:
            times[key] = aliases[key]
            needed.update(re.findall(r"\btime_\d+\b", times[key]))
    wrong = once(source, f"event prepared_nk({RESP});", f"event prepared_nk({RESP.replace('T_r_recv, T_r_send','T_r_send, T_r_recv')});")
    _, failed = game.model_proof("wrong-direction", wrong)
    proved = noise.proven_targets(failed,targets)
    failures = [line for line in failed.splitlines() if line.startswith("RESULT Could not prove ")]
    if (set(proved) != set(game.TARGETS) - {"bit_secrecy"} or len(failures) != 1
            or QUERY not in failures[0] or game.TARGETS["bit_secrecy"] not in failures[0]):
        raise ValueError(f"swapped traffic keys: proved={list(proved)}, failures={failures}")
    return {"version":version, "tool_sha256":sha(noise.TOOL.read_bytes()), "library_sha256":receipt["library_sha256"],
            "query":QUERY,"time_aliases":dict(sorted(times.items())),"swapped_key_control_unproved":["bit_secrecy","handshake_origin"],
            "queries":sorted(results), "instrumented_game_sha256":record["model_sha256"],
            "handshake_origin":results["handshake_origin"]}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)), indent=2))
