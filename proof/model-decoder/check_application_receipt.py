#!/usr/bin/env python3
"""Verify the native-success to private client opening and public receipt bridge."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_application_source import MODULES, verified
from check_decoder import HERE, ROOT

CONTROLS = {
    "skip_packet_origin": (
        "requires v.ready::<D>(), v.origin(),",
        "requires v.ready::<D>(),",
    ),
    "accept_another_server_input": (
        "incoming(self.send.input)==Some(self.packet)",
        "incoming(self.send.input).is_some()",
    ),
    "hash_opened_plaintext": (
        "Some(effects::frame(D::digest(self.send.event.bytes())@))",
        "Some(effects::frame(D::digest(self.opened())@))",
    ),
    "assume_completed_socket_write": (
        ".take(r.public().accepted as int)",
        ".take(16777216)",
    ),
    "discard_origin_failure_mass": ("if v.origin() {0nat} else {1nat}", "0nat"),
}


def write_modules(target, names):
    for name in names:
        code = (HERE / (name + ".rs")).read_text()
        if name == "chat_format_utf8":
            code = "pub use crate::tokenizer::verified_format::format_bytes;\n" + code
        (target / (name + ".rs")).write_text(code)
    with (target / "lib.rs").open("a") as f:
        for name in names:
            f.write(f"\n#[cfg(verus_keep_ghost)] pub mod {name};\n")


def run(verus, controls):
    record = json.loads((HERE / "application-result-evidence.json").read_bytes())
    for p, want in record["inputs_sha256"].items():
        if hashlib.sha256((ROOT / p).read_bytes()).hexdigest() != want:
            raise ValueError("different native application proof input: " + p)
    env = os.environ | {"RUST_MIN_STACK": "67108864", "ZDR_VERUS": str(verus)}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inf, prod, imports = (work / s for s in ("src", "producer", "imports"))
        shutil.copytree(ROOT / "src", inf)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        shutil.copytree(ROOT / "tee/producer/src", prod)
        write_modules(inf, MODULES)
        with (inf / "lib.rs").open("a") as f:
            f.write(
                "\n#[cfg(verus_keep_ghost)] mod production {"
                "pub use crate::tokenizer::verified_decode::{width,continuation}; }\n"
            )
        write_modules(prod, ("application_record", "application_receipt"))
        subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", imports],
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

        def load(name, vir, rlib):
            return [
                "--import",
                f"{name}={imports / vir}",
                "--extern",
                f"{name}={imports / rlib}",
            ]

        std = load("tokenizer_std_specs", "std.vir", "libtokenizer_std_specs.rlib") + [
            "-L",
            f"dependency={imports}",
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
            producer += load(name, name + ".vir", "lib" + name + ".rlib")
        strict["confined_producer"] = verified(
            [*producer, "--no-cheating", prod / "lib.rs"], env, work
        )
        mutations = {}
        if controls:
            path = prod / "application_receipt.rs"
            code = path.read_text()
            for name, (old, new) in CONTROLS.items():
                if code.count(old) != 1:
                    raise ValueError("changed mutation site: " + name)
                path.write_text(code.replace(old, new))
                p = subprocess.run(
                    [
                        *producer,
                        "--verify-module",
                        "application_receipt",
                        prod / "lib.rs",
                    ],
                    env=env,
                    cwd=work,
                    text=True,
                    capture_output=True,
                    timeout=1800,
                )
                log = p.stdout + p.stderr
                proof_error = re.search(
                    r"verification results:: (\d+) verified, (\d+) errors?", log
                )
                if (
                    not p.returncode
                    or not proof_error
                    or not int(proof_error[2])
                    or not re.search(
                        r"(postcondition not satisfied|precondition not satisfied|assertion failed)",
                        log,
                    )
                    or not re.search(r"application_receipt\.rs:\d+:\d+", log)
                    or re.search(
                        r"timed out|resource limit|rlimit|internal error", log, re.I
                    )
                ):
                    raise ValueError(
                        "missing semantic rejection of " + name + "\n" + log
                    )
                mutations[name] = {
                    "verified": int(proof_error[1]),
                    "errors": int(proof_error[2]),
                }
        return {"strict": strict, "rejected_controls": mutations}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.verus.resolve(), a.controls), indent=2))
