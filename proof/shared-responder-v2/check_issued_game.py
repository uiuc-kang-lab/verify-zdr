#!/usr/bin/env python3
"""Replay the V2 issued-key computational game and its erasable monitors."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import tempfile

from issued_events import STATEMENTS, instrument
from issued_game import HERE, PACKETS, generate, once, packet_game

ROOT = HERE.parents[1]
PARENT = PACKETS / "length-dummy-evidence.json"
spec = importlib.util.spec_from_file_location("issued_packet_checks", PACKETS/"check.py")
packet = importlib.util.module_from_spec(spec)
spec.loader.exec_module(packet)
noise = packet.noise

# Exercise the observed operation, leaving each asserted correspondence intact.
CONTROLS = {
    "reuse_issuer_state": ("get v2_spent(=previous) in yield else", "", "v2_advance"),
    "claim_a_second_peer": ("get v2_peer_used(=(context,is_responder)) in yield else", "", "v2_claim"),
    "offer_for_other_bytes": ("let offer = v2_offer(G_to_bitstring(S_r_pub),", "let offer = v2_offer(challenge,", "v2_published"),
    "use_receive_key_to_send": ("plaintext_1, counter, T_r_send) in", "plaintext_1, counter, T_r_recv) in", "v2_sent"),
}


def digest(source):
    return hashlib.sha256(source.encode()).hexdigest()


def run(work, name, source):
    directory = work/name
    directory.mkdir()
    model = directory/"game.cv"
    model.write_text(source)
    proof = directory/"proof.txt"
    log = directory/"run.log"
    with log.open("w") as stream:
        result = subprocess.run([noise.TOOL, "-lib", noise.LIBRARY.with_suffix(""), "-o", directory,
                                 "-oproof", proof, model], stdout=stream, stderr=subprocess.STDOUT, timeout=1800)
    if result.returncode or not proof.exists():
        raise ValueError(f"{name} failed: {log.read_text()[-1200:]}")
    return proof.read_text()


def correspondences(output):
    proved, failed = {}, {}
    for line in output.splitlines():
        if not line.startswith(("RESULT Proved ", "RESULT Could not prove ")):
            continue
        success = line.startswith("RESULT Proved ")
        statement = line.split("; ", 1)[1].removesuffix(".")
        name = re.match(r"(?:inj-)?event\((v2_\w+)\(", statement)[1]
        if name in proved or name in failed or name not in STATEMENTS or " up to probability " in statement:
            raise ValueError("unexpected correspondence verdict: "+line)
        (proved if success else failed)[name] = statement
    if (set(proved) | set(failed)) != set(STATEMENTS) or "\nError:" in output:
        raise ValueError("incomplete structural replay")
    if output.splitlines().count("All queries proved.") != int(not failed):
        raise ValueError("inconsistent structural summary")
    return proved, failed


def time_aliases(output, queries):
    definitions = dict(re.findall(r"^RESULT (time_\d+) = (.+)$", output, re.M))
    pending = set(re.findall(r"\btime_\d+\b", " ".join(queries.values())))
    closure = {}
    while pending:
        name = pending.pop()
        if name not in closure:
            closure[name] = definitions[name]
            pending.update(re.findall(r"\btime_\d+\b", closure[name]))
    if not closure:
        raise ValueError("missing resource accounting")
    return closure


def replay(work):
    prior = json.loads(PARENT.read_bytes())["packet"]
    if (noise.digest(PARENT) != "170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150"
            or digest(packet_game()) != prior["game_sha256"]
            or any(noise.digest(ROOT/p) != h for p,h in prior["input_sha256"].items())):
        raise ValueError("different length-dummy game or source dependencies")
    archive = ROOT/".tools/formal/cryptoverif2.13.tar.gz"
    version = subprocess.check_output([noise.TOOL, "-help"], text=True).splitlines()[0]
    if (not version.startswith("Cryptoverif 2.13.") or noise.digest(noise.LIBRARY) != prior["library_sha256"]
            or noise.digest(archive) != noise.LOCK["cryptoverif_archive"]["sha256"]):
        raise ValueError("different proof library, archive or verifier version")
    game = generate()
    positive = run(work,"issued",game)
    queries = noise.require_complete(positive,packet.TARGETS)
    monitored = instrument(game)
    truths, missing = correspondences(run(work,"correspondences",monitored))
    if missing:
        raise ValueError(f"unproved correspondences: {sorted(missing)}")
    rejections = {}
    for name,(old,new,expected) in CONTROLS.items():
        mutated = once(monitored,old,new)
        passed, failed = correspondences(run(work,name,mutated))
        if set(failed) != {expected} or passed | failed != truths:
            raise ValueError("unexpected control results for "+name)
        rejections[name] = {"game_sha256":digest(mutated),"unproved":expected}

    # This test-only output reveals the artificial comparison bit itself.
    broken = once(game, "v2_anchor(issuer_seed),v2_genesis));", "v2_anchor(issuer_seed),v2_genesis,secret_bit));")
    output = run(work,"visible_selector",broken)
    failed = [line for line in output.splitlines() if line.startswith("RESULT Could not prove ")]
    if (failed != ["RESULT Could not prove bit secrecy of secret_bit."] or "All queries proved." in output
            or "\nError:" in output or set(noise.proven_targets(output,packet.TARGETS)) != set(queries)-{"bit_secrecy"}):
        raise ValueError("visible comparison bit did not lose exactly secrecy")
    rejections["visible_selector"] = {"game_sha256":digest(broken),"unproved":"bit_secrecy"}
    inputs = [PARENT,Path(__file__),HERE/"issued_game.py",HERE/"issued_process.cv.in",HERE/"issued_setup.cv.in",
              HERE/"issued_events.py",HERE/"issued_events.cv.in"]
    return {"game_sha256":digest(game),"monitored_game_sha256":digest(monitored),"computational_bounds":queries,
            "time_aliases":time_aliases(positive,queries),"correspondences":truths,"controls":rejections,
            "cryptoverif":version,"tool_sha256":noise.digest(noise.TOOL),"library_sha256":noise.digest(noise.LIBRARY),
            "archive_sha256":noise.digest(archive),"source_sha256":{str(p.relative_to(ROOT)):noise.digest(p) for p in inputs}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="save generated games and full transcripts in a new directory")
    args = parser.parse_args()
    if args.work:
        work = args.work.resolve()
        work.mkdir(parents=True)
        print(json.dumps(replay(work),indent=2,sort_keys=True))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
