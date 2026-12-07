#!/usr/bin/env python3
"""Verify the native generation-to-text join in the production decoder and tokenizer crate."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT


def native_handoff():
    generation_path = HERE / "generation-result-evidence.json"
    text_path = HERE / "text-decode-evidence.json"
    generation = json.loads(generation_path.read_bytes())
    text = json.loads(text_path.read_bytes())
    generated = generation["common_native_result"]
    decoded = text["common_machine_results"]
    images = {
        name: data["elf_sha256"] for name, data in generation["selected_images"].items()
    }
    if images.keys() != {"original", "framed"} or images != {
        name: data["elf_sha256"] for name, data in text["images"].items()
    }:
        raise ValueError("generation and text image identities differ")
    if (
        generated["symbols_sha256"]["generate"]
        != decoded["symbols"]["generate"]["sha256"]
    ):
        raise ValueError("chat calls a different generator")
    if not all(
        generated["dependencies"][key] == value
        for key, value in decoded["generation_evidence"].items()
    ):
        raise ValueError("different native generation components")
    for field in (
        "generate_call.generate_args",
        "generate_call.capture",
        "generation_error.record",
        "generation_overcount_trap.no_decode",
    ):
        if decoded["proofs"][field] != "unsat":
            raise ValueError("missing chat caller check " + field)
    if generated["completion_specification"] != "generation_verified::authorized":
        raise ValueError("different authorization predicate")
    for proof, field, path in (
        (generation, "checked_inputs_sha256", ROOT / "src/generation_verified.rs"),
        (text, "verification_inputs", HERE / "text_decode_folds.rs"),
    ):
        if (
            proof[field][str(path.relative_to(ROOT))]
            != hashlib.sha256(path.read_bytes()).hexdigest()
        ):
            raise ValueError("different source contract " + path.name)
    return {
        "images": images,
        "generator_sha256": decoded["symbols"]["generate"]["sha256"],
        "generation_record_sha256": hashlib.sha256(
            generation_path.read_bytes()
        ).hexdigest(),
        "text_record_sha256": hashlib.sha256(text_path.read_bytes()).hexdigest(),
    }


def run(verus, controls):
    env = {**os.environ, "ZDR_VERUS": str(verus), "RUST_MIN_STACK": "67108864"}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "src"
        shutil.copytree(ROOT / "src", src)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        for mod in ("text_decode_folds", "greedy_text"):
            shutil.copyfile(HERE / (mod + ".rs"), src / (mod + ".rs"))
            with (src / "lib.rs").open("a") as f:
                f.write(f"\n#[cfg(verus_keep_ghost)]\nmod {mod};\n")
        exports = work / "imports"
        shim = subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", exports],
            text=True,
            capture_output=True,
            check=False,
            env=env,
            timeout=600,
        )
        if shim.returncode or "verified, 0 errors" not in shim.stdout:
            raise ValueError(shim.stderr + shim.stdout)
        args = [
            verus,
            "--crate-type",
            "lib",
            "--cfg",
            'feature="decoder"',
            "--cfg",
            'feature="tokenizer"',
            "--import",
            f"tokenizer_std_specs={exports / 'std.vir'}",
            "--extern",
            f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]

        def check(options):
            return subprocess.run(
                [*args, *options, src / "lib.rs"],
                text=True,
                capture_output=True,
                check=False,
                cwd=work,
                env=env,
                timeout=3600,
            )

        selected = ["--verify-module", "greedy_text"]
        direct = check(selected)
        if direct.returncode or "1 verified, 0 errors" not in direct.stdout:
            raise ValueError(direct.stderr + direct.stdout)
        strict = check(["--no-cheating"])
        verified = re.search(
            r"verification results:: (\d+) verified, 0 errors", strict.stdout
        )
        if strict.returncode or not verified or "partial verification" in strict.stdout:
            raise ValueError(strict.stderr + strict.stdout)
        target = src / "greedy_text.rs"
        source = target.read_text()
        rejected = []
        if controls:
            for name, old, new in [
                (
                    "render the full token buffer",
                    "sequence(weights,prompt,completion.generated as nat)",
                    "sequence(weights,prompt,generated.len())",
                ),
                (
                    "ignore the byte policy",
                    "                        if byte_limit < physical {byte_limit} else {physical}),",
                    "physical),",
                ),
                (
                    "render a reordered token stream",
                    "next_token(states[i],generated[i],",
                    "next_token(states[i],generated[0],",
                ),
            ]:
                if source.count(old) != 1:
                    raise ValueError("ambiguous mutation " + name)
                target.write_text(source.replace(old, new))
                bad = check(selected)
                if not bad.returncode or not any(
                    t in bad.stderr + bad.stdout
                    for t in (
                        "precondition not satisfied",
                        "postcondition not satisfied",
                        "assertion failed",
                    )
                ):
                    raise ValueError(
                        f"expected a semantic witness for {name}: {bad.stderr}{bad.stdout}"
                    )
                rejected.append(name)
        return {
            "strict_verified": int(verified[1]),
            "greedy_text_lemmas": 1,
            "native_handoff": native_handoff(),
            "controls": rejected,
            "greedy_text_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.verus, a.controls), indent=2))
