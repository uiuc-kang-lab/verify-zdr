#!/usr/bin/env python3
"""Check the replicated Noise receipt query and its finite, reached-source event reduction."""

import argparse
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

from check_application_receipt import MODULES, verified, write_modules
from check_decoder import HERE, ROOT

QUERY = (
    "S_r_context",
    "prologue_context",
    "E_i_pub",
    "payload1",
    "payload1_enc",
    "E_r_pub",
    "payload2",
    "payload2_enc",
    "T_r_recv",
    "T_r_send",
    "counter",
    "ciphertext",
    "plaintext",
)
CLIENT = (
    "S_r_pub",
    "prologue",
    "E_i_pub_sent",
    "payload1",
    "payload1_enc",
    "E_r_pub_rcvd",
    "payload2_rcvd",
    "payload2_enc_rcvd",
    "T_i_send",
    "T_i_recv",
    "counter_rcvd",
    "ciphertext_data_rcvd",
    "plaintext_data_rcvd",
)
SERVER = (
    "S_r_pub",
    "prologue",
    "E_i_pub_rcvd",
    "payload1_rcvd",
    "payload1_enc_rcvd",
    "E_r_pub_sent",
    "payload2",
    "payload2_enc",
    "T_r_recv",
    "T_r_send",
    "counter",
    "ciphertext_data_send",
    "plaintext_data_send",
)
CONTROLS = {
    "omit_private_plaintext_from_correspondence": (
        "different_plaintexts",
        "events[j]==Event::Send(f)",
        "events[j] is Send && events[j]->Send_0.selector()==f.selector()",
    ),
    "accept_ambiguous_source_send": (
        "ambiguous_send",
        "events[j]->Send_0.selector()==issued.selector() ==> j==t",
        "events[j]->Send_0.selector()==issued.selector() ==> true",
    ),
    "identify_channels_without_prologue": (
        "channel_prologue",
        "t.session().binding@==self.prologue",
        "true",
    ),
    "reuse_game_send_twice": ("replay_violates", "==> pick(i)!=pick(j)", "==> true"),
    "drop_game_origin_loss": (
        "combine_masses",
        "gaps*game_weight + cv_bad*source_weight + variation",
        "gaps*game_weight + variation",
    ),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def packet_control(out, source):
    directory = ROOT / "proof/noise-packets"
    sys.path.insert(0, str(directory))
    spec = importlib.util.spec_from_file_location("packet_controls", directory / "check.py")
    model = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    model.OUT = out
    name = "receipt-for-empty"
    old, new, expected = model.MODEL_CONTROLS[name]
    altered = model.replace_once(source, old, new)
    record, proof = model.model_proof(name, altered)
    proved = model.noise.proven_targets(proof, model.TARGETS)
    missing = [line for line in proof.splitlines() if line.startswith("RESULT Could not prove ")]
    if (set(proved) != set(model.TARGETS) - expected or len(missing) != 1
            or any(model.TARGETS[k] not in missing[0] for k in expected)
            or "All queries proved." in proof or "\nError:" in proof):
        raise ValueError("altered digest did not lose the expected CryptoVerif queries")
    return {name: {"game_sha256": record["model_sha256"], "unproved": sorted(expected),
                   "proved": sorted(proved)}}


def packet(controls):
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        script = ROOT / "proof/noise-packets/check_receipt_hybrid.py"
        subprocess.run(
            [sys.executable, script, "--phase", "packet"],
            env=os.environ | {"ZDR_PROOF_OUTPUT": str(out)},
            cwd=ROOT,
            check=True,
            stdout=subprocess.DEVNULL,
            timeout=1800,
        )
        report = json.loads((out / "packet.json").read_bytes())
        generated = (out / "packet/game.cv").read_text()
        flat = "".join(generated.split())
        args = ",".join(QUERY)
        required = (
            f"inj-event(issued_receipt({args},observed))==>inj-event(sent_msg_responder({args}))"
            "&&observed=packet_frame(receipt_digest(ciphertext)).",
            "eventissued_receipt(" + ",".join(CLIENT) + ",wire_receipt);",
            "eventsent_msg_responder(" + ",".join(SERVER) + ");",
            "letwire_receipt=packet_frame(receipt_digest(ciphertext_data_rcvd))in",
        )
        for marker in required:
            if flat.count(marker) != 1:
                raise ValueError("changed packet-game correspondence: " + marker)
        bound = report["queries"]["receipt"]
        times = {}
        names = set(re.findall(r"\btime_\d+\b", bound))
        while names:
            name = names.pop()
            if name not in times:
                times[name] = report["time_aliases"][name]
                names.update(re.findall(r"\btime_\d+\b", times[name]))
        if (
            not times
            or not bound
            or not report["version"].startswith("Cryptoverif 2.13.")
        ):
            raise ValueError("missing versioned symbolic receipt bound")
        return {
            "version": report["version"],
            "game_sha256": sha(generated.encode()),
            "query_fields": QUERY,
            "client_fields": CLIENT,
            "server_fields": SERVER,
            "receipt_bound": bound,
            "receipt_time_aliases": dict(sorted(times.items())),
            "input_hashes": report["input_hashes"],
            "proved_queries": sorted(report["queries"]),
            "rejected_controls": packet_control(out, generated) if controls else {},
        }


def source(verus, controls):
    parent = json.loads((HERE / "application-receipt-evidence.json").read_bytes())
    old_path = ROOT / parent["predecessor"]["path"]
    if sha(old_path.read_bytes()) != parent["predecessor"]["sha256"]:
        raise ValueError("different native application result")
    for inputs in (
        parent["proof_inputs_sha256"],
        json.loads(old_path.read_bytes())["inputs_sha256"],
    ):
        for path, want in inputs.items():
            if sha((ROOT / path).read_bytes()) != want:
                raise ValueError("different reached-receipt proof input: " + path)
    env = os.environ | {"RUST_MIN_STACK": "67108864", "ZDR_VERUS": str(verus)}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inf = work / "src"
        prod = work / "producer"
        exports = work / "exports"
        shutil.copytree(ROOT / "src", inf)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        shutil.copytree(ROOT / "tee/producer/src", prod)
        write_modules(inf, MODULES)
        with (inf / "lib.rs").open("a") as f:
            f.write(
                "\n#[cfg(verus_keep_ghost)] mod production {pub use crate::tokenizer::verified_decode::{width,continuation};}\n"
            )
        write_modules(
            prod,
            ("application_record", "application_receipt", "adaptive_receipt_origin"),
        )
        subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", exports],
            env=env,
            cwd=work,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        base = [
            verus,
            "--crate-type",
            "lib",
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]

        def import_crate(name, vir):
            return [
                "--import",
                f"{name}={exports}/{vir}.vir",
                "--extern",
                f"{name}={exports}/lib{name}.rlib",
            ]

        std = [
            *import_crate("tokenizer_std_specs", "std"),
            "-L",
            f"dependency={exports}",
        ]
        counts = {}
        for name, entry, options in (
            (
                "confined_inference",
                inf / "lib.rs",
                [*std, "--cfg", 'feature="decoder"', "--cfg", 'feature="tokenizer"'],
            ),
            ("confined_boundary", ROOT / "tee/boundary/src/lib.rs", []),
        ):
            counts[name] = verified(
                [
                    *base,
                    "--crate-name",
                    name,
                    "--no-cheating",
                    *options,
                    "--compile",
                    "--export",
                    exports / (name + ".vir"),
                    "--out-dir",
                    exports,
                    entry,
                ],
                env,
                work,
            )
        cmd = [*base, "--crate-name", "confined_producer", *std]
        for name in ("confined_inference", "confined_boundary"):
            cmd += import_crate(name, name)
        counts["confined_producer"] = verified(
            [*cmd, "--no-cheating", prod / "lib.rs"], env, work
        )
        failures = {}
        path = prod / "adaptive_receipt_origin.rs"
        original = path.read_text()
        if controls:
            for name, (target, old, new) in CONTROLS.items():
                if original.count(old) != 1:
                    raise ValueError("bad mutation selector: " + name)
                path.write_text(original.replace(old, new))
                p = subprocess.run(
                    [
                        *cmd,
                        "--verify-only-module",
                        "adaptive_receipt_origin",
                        "--verify-function",
                        target,
                        prod / "lib.rs",
                    ],
                    env=env,
                    cwd=work,
                    capture_output=True,
                    text=True,
                    timeout=1800,
                )
                log = p.stdout + p.stderr
                summary = re.search(
                    r"verification results:: (\d+) verified, (\d+) errors?", log
                )
                if (
                    not p.returncode
                    or not summary
                    or not int(summary[2])
                    or not re.search(r"adaptive_receipt_origin\.rs:\d+:\d+", log)
                    or not re.search(
                        "postcondition not satisfied|precondition not satisfied|assertion failed",
                        log,
                    )
                    or re.search(
                        "resource limit|timed out|rlimit|internal error", log, re.I
                    )
                ):
                    raise ValueError(
                        "missing semantic failure for " + name + "\n" + log
                    )
                failures[name] = {
                    "function": target,
                    "verified": int(summary[1]),
                    "errors": int(summary[2]),
                }
        return {"strict": counts, "rejected_controls": failures}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--phase", choices=("packet", "source"), required=True)
    p.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(
        json.dumps(
            packet(args.controls)
            if args.phase == "packet"
            else source(args.verus.resolve(), args.controls),
            indent=2,
        )
    )
