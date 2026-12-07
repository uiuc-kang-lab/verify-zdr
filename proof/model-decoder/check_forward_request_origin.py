#!/usr/bin/env python3
"""Replay the forward Noise packet query and the selected-checkpoint reduction."""

import argparse
from contextlib import redirect_stdout
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from check_adaptive_receipt_origin import CLIENT, QUERY, SERVER
from check_application_receipt import write_modules
from check_application_source import MODULES, verified
from check_approved_checkpoint import check_predecessors
from check_decoder import HERE, ROOT

ARTICLE = "forward_request_origin"
CLIENT_SEND = (*CLIENT[:-3], "counter", "ciphertext_data_send", "plaintext_data_send")
SERVER_OPEN = (*SERVER[:-3], "counter_rcvd", "ciphertext_data_rcvd", "plaintext_data_rcvd")
MUTATIONS = {
    "change_original_request_tag": ("original_request", "Some(seq![1u8]+id@+body@)", "Some(seq![2u8]+id@+body@)"),
    "associate_other_client_plaintext": ("forward_origin", "f.plaintext==outgoing->Encrypted_plaintext", "true"),
    "associate_other_server_opening": ("forward_origin", "server.incoming(v.send.input)==Some(g.plaintext)", "true"),
    "accept_ambiguous_sender": ("forward_origin", "==> j==sent", "==> true"),
    "discard_the_attested_session": ("model_from_binding", "self.started.session()==transport.session()", "true"),
    "different_server_binding_hash": ("model_from_binding", "S::digest(binding)==P::digest(binding)", "true"),
    "ignore_collision_in_outer_hash": ("model_from_binding", "|| binding_collision::<P>(outer::<P>", "|| false && binding_collision::<P>(outer::<P>"),
    "ignore_collision_in_inner_hash": ("model_from_binding", "binding_collision::<P>(preimage::deployment_input", "false && binding_collision::<P>(preimage::deployment_input"),
    "omit_pattern_distribution_gap": ("finite_checkpoints", "+public::excess_sum(local,remote,local)", ""),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def packet(controls):
    path = ROOT / "proof/noise-packets/check_receipt_hybrid.py"
    spec = importlib.util.spec_from_file_location("hybrid", path)
    hybrid = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hybrid)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        hybrid.OUT = hybrid.game.OUT = out
        with redirect_stdout(sys.stderr):
            hybrid.packet()
        report = json.loads((out / "packet.json").read_bytes())
        source = (out / "packet/game.cv").read_text()
        flat = "".join(source.split())
        args = ",".join(QUERY)
        for expression in (
            f"inj-event(rcvd_msg_responder({args}))==>inj-event(sent_msg_initiator({args})).",
            "eventsent_msg_initiator(" + ",".join(CLIENT_SEND) + ");",
            "letprocessmsgsucc(plaintext_data_rcvd:bitstring)=process_msg((context,is_responder,i_N_resp_parties),counter_rcvd,ciphertext_data_rcvd,T_r_recv)ineventrcvd_msg_responder("
            + ",".join(SERVER_OPEN) + ")",
        ):
            if flat.count(expression) != 1:
                raise ValueError("changed forward query or executed event: " + expression)
        bound = report["queries"]["responder_receives"]
        times = {}
        missing = set(re.findall(r"\btime_\d+\b", bound))
        while missing:
            name = missing.pop()
            if name not in times:
                times[name] = report["time_aliases"][name]
                missing.update(re.findall(r"\btime_\d+\b", times[name]))
        rejected = {}
        if controls:
            for tag, event, original, altered in (
                ("wrong_server_plaintext", "rcvd_msg_responder", "plaintext_data_rcvd)", "empty_bitstring)"),
                ("wrong_client_ciphertext", "sent_msg_initiator", "ciphertext_data_send, plaintext_data_send)", "payload1_enc, plaintext_data_send)"),
            ):
                line, = [x for x in source.splitlines() if x.startswith("      event " + event + "(")]
                changed = hybrid.game.replace_once(line, original, altered)
                record, proof = hybrid.game.model_proof(tag, hybrid.game.replace_once(source, line, changed))
                proved = hybrid.game.noise.proven_targets(proof, hybrid.game.TARGETS)
                lost = set(hybrid.game.TARGETS) - proved.keys()
                failures = [q for q in proof.splitlines() if q.startswith("RESULT Could not prove ")]
                if ("responder_receives" not in lost or "receipt" not in proved or "initiator_receives" not in proved
                        or len(failures) != 1 or any(hybrid.game.TARGETS[k] not in failures[0] for k in lost)
                        or "All queries proved." in proof or "\nError:" in proof):
                    raise ValueError(f"unexpected result of {tag}: {sorted(proved)}")
                rejected[tag] = {"lost": sorted(lost), "retained": sorted(proved), "game_sha256": record["model_sha256"]}
        return {
            "version": report["version"], "game_sha256": sha(out / "packet/game.cv"),
            "proof_sha256": sha(out / "packet/proof.txt"), "inputs": report["input_hashes"],
            "all_queries": sorted(report["queries"]), "query_field_order": QUERY,
            "initiator_send": CLIENT_SEND, "responder_open": SERVER_OPEN,
            "responder_receives_bound": bound, "time_aliases": dict(sorted(times.items())),
            "negative_games": rejected,
        }


def mutations(cmd, producer, env, cwd):
    path = producer / (ARTICLE + ".rs")
    source = path.read_text()
    rejected = {}
    for name, (function, old, new) in MUTATIONS.items():
        if source.count(old) != 1:
            raise ValueError("changed mutation site: " + name)
        path.write_text(source.replace(old, new))
        result = subprocess.run(
            [*cmd, "--verify-only-module", ARTICLE, "--verify-function", function, producer / "lib.rs"],
            cwd=cwd, env=env, text=True, capture_output=True, timeout=300,
        )
        log = result.stderr + result.stdout
        total = re.search(r"verification results:: 0 verified, (\d+) errors?", log)
        if (not result.returncode or not total or not int(total[1]) or ARTICLE + ".rs:" not in log
                or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)", log)
                or re.search(r"timed? ?out|resource limit|rlimit|internal error|error\[E", log, re.I)):
            raise ValueError(f"missing semantic rejection in {function} for {name}\n{log}")
        rejected[name] = {"function": function, "errors": int(total[1])}
    return rejected


def source(verus, controls):
    check_predecessors()
    parents = {"approved-checkpoint": "inputs_sha256", "adaptive-receipt-origin": "proof_inputs_sha256"}
    files = {Path(__file__).resolve(), HERE / (ARTICLE + ".rs")}
    for name, key in parents.items():
        evidence = HERE / (name + "-evidence.json")
        files.add(evidence)
        for item, expected in json.loads(evidence.read_bytes())[key].items():
            if sha(ROOT / item) != expected:
                raise ValueError("different input to " + name + ": " + item)
    env = os.environ | {"RUST_MIN_STACK": "67108864", "ZDR_VERUS": str(verus)}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inf, prod, exports = (work / n for n in ("inference", "producer", "imports"))
        shutil.copytree(ROOT / "src", inf)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        shutil.copytree(ROOT / "tee/producer/src", prod)
        write_modules(inf, MODULES)
        with (inf / "lib.rs").open("a") as f:
            f.write('\n#[cfg(verus_keep_ghost)] mod production {pub use crate::tokenizer::verified_decode::{width,continuation};}\n')
        write_modules(prod, ("application_record", "application_receipt", "adaptive_receipt_origin", "approved_checkpoint_receipt", ARTICLE))
        subprocess.run(["bash", ROOT / "scripts/verify-stdlib.sh", exports], cwd=work, env=env, check=True, stdout=subprocess.DEVNULL)
        opts = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]

        def dep(name, vir):
            return ["--import", f"{name}={exports}/{vir}.vir", "--extern", f"{name}={exports}/lib{name}.rlib"]

        std = [*dep("tokenizer_std_specs", "std"), "-L", f"dependency={exports}"]
        counts = {}
        for name, entry, flags in (
            ("confined_inference", inf / "lib.rs", [*std, "--cfg", 'feature="decoder"', "--cfg", 'feature="tokenizer"']),
            ("confined_boundary", ROOT / "tee/boundary/src/lib.rs", []),
        ):
            counts[name] = verified([*opts, "--crate-name", name, *flags, "--no-cheating", "--compile",
                                     "--export", exports / (name + ".vir"), "--out-dir", exports, entry], env, work)
        cmd = [*opts, "--crate-name", "confined_producer", *std]
        for name in ("confined_inference", "confined_boundary"):
            cmd.extend(dep(name, name))
        counts["confined_producer"] = verified([*cmd, "--no-cheating", prod / "lib.rs"], env, work)
        if {k: v["verified"] for k, v in counts.items()} != {"confined_inference": 521, "confined_boundary": 682, "confined_producer": 54}:
            raise ValueError("unexpected complete-crate totals: " + repr(counts))
        return {
            "strict": counts, "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in sorted(files)},
            "verus_tools_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "z3", "vstd.vir")},
            "rejected_controls": mutations(cmd, prod, env, work) if controls else {},
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("source", "packet"), required=True)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus")
    args = parser.parse_args()
    result = source(args.verus.resolve(), args.controls) if args.phase == "source" else packet(args.controls)
    print(json.dumps(result, sort_keys=True, indent=2))
