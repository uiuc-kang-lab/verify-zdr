#!/usr/bin/env python3
"""Verify the selected checkpoint, successful client opening and finite history bound."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_application_receipt import write_modules
from check_application_source import MODULES, verified
from check_decoder import HERE, ROOT

ARTICLE = "approved_checkpoint_receipt"
CONTROLS = {
    "load_tokenizer_policy_slot": (
        "artifact_loader::load(loader,expected,maximum,&deployment[1])",
        "artifact_loader::load(loader,expected,maximum,&deployment[2])",
        "load_selected",
    ),
    "use_another_native_model": (
        "self.loader_after==self.loader_before+v.model",
        "self.loader_before.len()<=self.loader_after.len()",
        "wrong_checkpoint",
    ),
    "accept_another_client_request": (
        "v.origin() ==> v.send.event->Encrypted_before.incoming(v.send.input)==Some(client_request(v))",
        "true",
        "wrong_checkpoint",
    ),
    "accept_another_offer": (
        "v.origin() ==> same_model_field(issued,v.offer)",
        "true",
        "actual_hash",
    ),
    "unapproved_selected_bytes": (
        "L::hash_model(selected)==v.policy.deployment@[1]",
        "true",
        "actual_hash",
    ),
    "charge_unequal_hashes": (
        "left!=right && L::hash_model(left)==L::hash_model(right)",
        "left!=right && L::hash_model(left)!=L::hash_model(right)",
        "load_selected",
    ),
    "alter_the_client_opening": (
        "Completion::Complete(bytes.len() as usize),plaintext,v.capacity)",
        "Completion::Complete(bytes.len() as usize),plaintext.push(0u8),v.capacity)",
        "checkpoint_agreement",
    ),
    "omit_origin_mass": (
        "if missing_origin(t) {1nat} else {0nat}",
        "0nat",
        "wrong_mass",
    ),
    "omit_collision_mass": (
        "if collision::<L,P,S>(t,selected) {1nat} else {0nat}",
        "0nat",
        "wrong_mass",
    ),
}


def check_predecessors():
    counts = {}
    for name, key in (
        ("application-result", "inputs_sha256"),
        ("application-receipt", "proof_inputs_sha256"),
    ):
        record = json.loads((HERE / (name + "-evidence.json")).read_bytes())
        inputs = record[key]
        for item, expected in inputs.items():
            if hashlib.sha256((ROOT / item).read_bytes()).hexdigest() != expected:
                raise ValueError("different input to " + name + ": " + item)
        counts[name] = len(inputs)
    return counts


def mutated(producer, prod, work, env):
    path = prod / (ARTICLE + ".rs")
    source = path.read_text()
    totals = {}
    for key, (old, new, theorem) in CONTROLS.items():
        if source.count(old) != 1:
            raise ValueError("changed mutation site: " + key)
        changed = source.replace(old, new)
        path.write_text(changed)
        run = subprocess.run(
            [*producer, "--verify-module", ARTICLE, prod / "lib.rs"],
            env=env,
            cwd=work,
            text=True,
            capture_output=True,
            check=False,
            timeout=1800,
        )
        log = run.stdout + run.stderr
        total = re.search(r"verification results:: (\d+) verified, (\d+) errors?", log)
        # Require a semantic failure in the intended function, not a type/import
        # failure or a rejection elsewhere in the article.
        lines = changed.splitlines()
        starts = [
            i + 1
            for i, line in enumerate(lines)
            if re.search(r"^pub (?:proof )?fn ", line)
        ]
        lo = next(
            i + 1
            for i, line in enumerate(lines)
            if re.search(r"^pub (?:proof )?fn " + theorem + r"[<(]", line)
        )
        hi = next((i for i in starts if i > lo), len(lines) + 1)
        offsets = [int(n) for n in re.findall(ARTICLE + r"\.rs:(\d+):\d+", log)]
        if (
            not run.returncode
            or not total
            or int(total[2]) == 0
            or not any(lo <= n < hi for n in offsets)
            or not re.search(
                r"postcondition not satisfied|precondition not satisfied|assertion failed",
                log,
            )
            or re.search(
                r"timed out|resource limit|rlimit|internal error", log, re.IGNORECASE
            )
        ):
            raise ValueError(
                "missing semantic rejection at " + theorem + " for " + key + "\n" + log
            )
        totals[key] = {"function": theorem, "errors": int(total[2])}
    path.write_text(source)
    return totals


def verify(verus, controls):
    counts = check_predecessors()
    env = os.environ | {"RUST_MIN_STACK": "67108864", "ZDR_VERUS": str(verus)}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inf, prod, imports = (
            work / name for name in ("inference", "producer", "imports")
        )
        shutil.copytree(ROOT / "src", inf)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        shutil.copytree(ROOT / "tee/producer/src", prod)
        write_modules(inf, MODULES)
        with (inf / "lib.rs").open("a") as f:
            f.write(
                "\n#[cfg(verus_keep_ghost)] mod production {pub use crate::tokenizer::verified_decode::{width,continuation};}\n"
            )
        write_modules(prod, ("application_record", "application_receipt", ARTICLE))
        subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", imports],
            env=env,
            cwd=work,
            check=True,
            stdout=subprocess.DEVNULL,
        )

        def dependency(name, vir, rlib):
            return [
                "--import",
                f"{name}={imports / vir}",
                "--extern",
                f"{name}={imports / rlib}",
            ]

        std = [
            *dependency(
                "tokenizer_std_specs", "std.vir", "libtokenizer_std_specs.rlib"
            ),
            "-L",
            f"dependency={imports}",
        ]
        base = [
            verus,
            "--crate-type",
            "lib",
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]
        strict = {}
        for name, options, entry in (
            (
                "confined_inference",
                [*std, "--cfg", 'feature="decoder"', "--cfg", 'feature="tokenizer"'],
                inf / "lib.rs",
            ),
            ("confined_boundary", [], ROOT / "tee/boundary/src/lib.rs"),
        ):
            strict[name] = verified(
                [
                    *base,
                    "--crate-name",
                    name,
                    *options,
                    "--no-cheating",
                    "--compile",
                    "--export",
                    imports / (name + ".vir"),
                    "--out-dir",
                    imports,
                    entry,
                ],
                env,
                work,
            )
        producer = [*base, "--crate-name", "confined_producer", *std]
        for name in ("confined_inference", "confined_boundary"):
            producer.extend(dependency(name, name + ".vir", "lib" + name + ".rlib"))
        strict["confined_producer"] = verified(
            [*producer, "--no-cheating", prod / "lib.rs"], env, work
        )
        before = json.loads((HERE / "application-receipt-evidence.json").read_text())[
            "strict_and_controls"
        ]["strict"]
        expected = {name: record["verified"] for name, record in before.items()}
        expected["confined_producer"] += 7
        if {name: record["verified"] for name, record in strict.items()} != expected:
            raise ValueError(
                "different number of verified functions in the complete crates"
            )
        files = [
            HERE / "application-result-evidence.json",
            HERE / "application-receipt-evidence.json",
            Path(__file__).resolve(),
            HERE / (ARTICLE + ".rs"),
            ROOT / "tee/producer/src/startup.rs",
            ROOT / "tee/boundary/src/artifact_loader.rs",
            ROOT / "tee/boundary/src/client.rs",
            ROOT / "tee/boundary/src/policy.rs",
        ]
        return {
            "predecessor_inputs": counts,
            "inputs_sha256": {
                str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in files
            },
            "tools_sha256": {
                n: hashlib.sha256((verus.parent / n).read_bytes()).hexdigest()
                for n in ("verus", "rust_verify", "z3", "vstd.vir")
            },
            "strict": strict,
            "rejected_controls": mutated(producer, prod, work, env) if controls else {},
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(verify(args.verus.resolve(), args.controls), indent=2))
