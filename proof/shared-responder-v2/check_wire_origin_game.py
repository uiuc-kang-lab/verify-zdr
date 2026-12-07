#!/usr/bin/env python3
"""Check the issued game's epoch, handshake, ciphertext and plaintext correspondences."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import check_issued_game as issued
from wire_origin_game import CLIENT, model

HERE, ROOT = issued.HERE, issued.ROOT
PARENT = HERE/"issued-game-evidence.json"
TARGETS = {
    "agreement": {
        "key_directions": "event(client_keys(ctx, x, u, y, v, ki, kr)) && event(server_keys(ctx, x, u, y, v, si, sr)) ==> ((ki = si) && (kr = sr))",
        "request_correct": "event(request_wire(ctx, x, u, y, v, ct, msg)) && event(server_keys(ctx, x, u, y, v, si, sr)) ==> (dec(ct, empty_bitstring, si, counter_to_nonce(counter_0)) = injbot(msg))",
        "response_correct": "event(response_wire(ctx, x, u, y, v, ct, msg)) && event(client_keys(ctx, x, u, y, v, ki, kr)) ==> (dec(ct, empty_bitstring, kr, counter_to_nonce(counter_0)) = injbot(msg))",
        "send_after_flights": "event(wire_submit(ctx, id, x, u, y, v, ct)) ==> (event(wire_first(ctx, id, x, u)) && event(wire_finish(ctx, id, y, v)))",
        "same_registered_flights": "event(wire_first(ctx, id, a, b)) && event(wire_finish(ctx, id, c, d)) && event(wire_submit(ctx, id, x, u, y, v, ct)) ==> ((a = x) && (b = u) && (c = y) && (d = v))",
    },
    "origin": {
        name: f"inj-event({name}_open(ctx, x, u, y, v, ct, msg)) ==> inj-event({name}_wire(ctx, x, u, y, v, ct, msg))"
        for name in ("request","response")
    },
    "collision": {
        "first_owner": "event(wire_first(ctx, a, x, u)) && event(wire_first(ctx, b, x, u)) ==> (a = b)",
    },
}
COLLISION = "4 * #c_config_initiator^2 * Pcoll1rand(Z_t)"


def verdicts(output,mode):
    names = {v:k for k,v in TARGETS[mode].items()}
    passed, failed = {}, set()
    for line in output.splitlines():
        if not line.startswith(("RESULT Proved ","RESULT Could not prove ")):
            continue
        # CryptoVerif groups some unresolved queries on one verdict line.
        for part in line.split("; forall "):
            query,sep,bound = part.split("; ",1)[1].removesuffix(".").partition(" up to probability ")
            key = names[query]
            if key in passed or key in failed:
                raise ValueError("duplicate verdict for "+key)
            if line.startswith("RESULT Proved "):
                if bool(sep) != (mode!="agreement"):
                    raise ValueError("unexpected probability status for "+key)
                passed[key] = bound
            else:
                if sep:
                    raise ValueError("unexpected failed bound")
                failed.add(key)
    if ((set(passed)|failed)!=set(names.values()) or "\nError:" in output
            or output.splitlines().count("All queries proved.")!=int(not failed)):
        raise ValueError("incomplete CryptoVerif replay for "+mode)
    return passed,failed


def replay(work):
    prior = json.loads(PARENT.read_bytes())
    noise = issued.noise
    archive = ROOT/".tools/formal/cryptoverif2.13.tar.gz"
    if (noise.digest(PARENT)!="bf761c1107fa20f700300c7ed8c758322f34502c604937d9d189196a507e9f47"
            or issued.digest(issued.generate())!=prior["game_sha256"]
            or any(noise.digest(ROOT/path)!=pin for path,pin in prior["source_sha256"].items())
            or noise.digest(archive)!=prior["archive_sha256"] or noise.digest(noise.LIBRARY)!=prior["library_sha256"]
            or noise.digest(noise.TOOL)!=prior["tool_sha256"]
            or subprocess.check_output([noise.TOOL,"-help"],text=True).splitlines()[0]!=prior["cryptoverif"]):
        raise ValueError("different issued game, verifier or parent inputs")

    games = {mode:model(mode) for mode in TARGETS}
    records = {}
    for mode,source in games.items():
        output = issued.run(work,mode,source)
        bounds,failed = verdicts(output,mode)
        if failed or (mode=="collision" and bounds["first_owner"]!=COLLISION):
            raise ValueError("unexpected proof result for "+mode)
        records[mode] = {"game_sha256":issued.digest(source),"statements":TARGETS[mode]}
        if mode!="agreement":
            records[mode]["bounds"] = bounds
        if mode=="origin":
            records[mode]["time_aliases"] = issued.time_aliases(output,bounds)
    controls = {}
    for name,mode,before,after,expected in [
        ("no_random_collision_allowance","collision","proof { expand;","proof { allowed_collisions; expand;",{"first_owner"}),
        ("record_other_direction","agreement","client_keys("+CLIENT+",T_i_send,T_i_recv);",
         "client_keys("+CLIENT+",T_i_recv,T_i_send);",{"key_directions","response_correct"}),
    ]:
        source = issued.once(games[mode],before,after)
        _,failed = verdicts(issued.run(work,name,source),mode)
        if failed!=expected:
            raise ValueError(f"{name}: unexpected unproved statements {sorted(failed)}")
        controls[name] = {"game_sha256":issued.digest(source),"unproved":sorted(failed)}
    paths = [PARENT,HERE/"wire_origin_game.py",Path(__file__)]
    return {"games":records,"controls":controls,"issued_game_sha256":prior["game_sha256"],
            **{k:prior[k] for k in ("cryptoverif","library_sha256","archive_sha256","tool_sha256")},
            "source_sha256":{str(p.relative_to(ROOT)):noise.digest(p) for p in paths}}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",type=Path,help="retain full transcripts in a new directory")
    args = parser.parse_args()
    if args.work:
        work = args.work.resolve()
        work.mkdir(parents=True)
        print(json.dumps(replay(work),indent=2,sort_keys=True))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
