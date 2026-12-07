#!/usr/bin/env python3
"""Verify greedy completion over the raw per-call decoder and selector observations."""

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

MODULES = ("decoder_composition", "decoder_sequence", "generation_replay")
MUTATIONS = (
    (
        "choose the first emitted token at every decision",
        "calls[prompt.len() + i - 1].logits, emitted[i]",
        "calls[prompt.len() + i - 1].logits, emitted[0]",
    ),
    (
        "choose from stale scores",
        "calls[prompt.len() + i - 1].logits, emitted[i]",
        "calls[0].logits, emitted[i]",
    ),
    (
        "give the budget priority over EOS",
        "if gv::eos(emitted.last()) {0u8} else if generated == maximum {1}",
        "if generated == maximum {1u8} else if gv::eos(emitted.last()) {0}",
    ),
    ("publish a nonzero output tail", "as nat, |i: int| 0u32", "as nat, |i: int| 1u32"),
    (
        "overwrite the first output slot on every choice",
        "buffers[i].update(i,emitted[i])\n",
        "buffers[i].update(0,emitted[i])\n",
    ),
    (
        "discard cancellation at zero budget",
        "if cancelled {3u8} else if maximum == 0 {1}",
        "if maximum == 0 {1u8} else if cancelled {3}",
    ),
)


def run(verus, controls):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        crate = directory / "src"
        shutil.copytree(ROOT / "src", crate)
        lib = crate / "lib.rs"
        with lib.open("a") as f:
            for module in MODULES:
                f.write(f"\n#[cfg(verus_keep_ghost)]\nmod {module};\n")
                shutil.copyfile(HERE / (module + ".rs"), crate / (module + ".rs"))

        checked = {}
        for module in MODULES:
            name = module + ".rs"
            checked[str((HERE / name).relative_to(ROOT))] = hashlib.sha256(
                (crate / name).read_bytes()
            ).hexdigest()
        for name in (
            "decoder_model.rs",
            "decoder_cache.rs",
            "generation_verified.rs",
            "generation.rs",
            "kernels.rs",
        ):
            checked["src/" + name] = hashlib.sha256(
                (crate / name).read_bytes()
            ).hexdigest()

        def verify(options):
            return subprocess.run(
                [
                    verus,
                    "--crate-type",
                    "lib",
                    "--cfg",
                    'feature="decoder"',
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    *options,
                    str(lib),
                ],
                cwd=directory,
                capture_output=True,
                text=True,
                check=False,
                env={**os.environ, "RUST_MIN_STACK": "67108864"},
                timeout=3600,
            )

        selected = ["--verify-module", "generation_replay"]
        strict = verify(["--no-cheating"])
        results = re.search(
            r"verification results:: (\d+) verified, 0 errors", strict.stdout
        )
        if strict.returncode or not results or "partial verification" in strict.stdout:
            raise ValueError(strict.stdout + strict.stderr)
        positive = verify(selected)
        if (
            positive.returncode
            or "verification results:: 4 verified, 0 errors" not in positive.stdout
        ):
            raise ValueError(positive.stdout + positive.stderr)
        target = crate / "generation_replay.rs"
        source = target.read_text()
        rejected = []
        if controls:
            for name, before, after in MUTATIONS:
                if source.count(before) != 1:
                    raise ValueError(
                        f"mutation no longer selects one expression: {name}"
                    )
                target.write_text(source.replace(before, after))
                bad = verify(selected)
                if not bad.returncode or not any(
                    message in bad.stderr + bad.stdout
                    for message in (
                        "postcondition not satisfied",
                        "precondition not satisfied",
                        "assertion failed",
                    )
                ):
                    raise ValueError(
                        f"expected a failed theorem for {name}: {bad.stdout}{bad.stderr}"
                    )
                rejected.append(name)
    return {
        "strict_verified": int(results.group(1)),
        "completion_lemmas": 4,
        "semantic_controls": rejected,
        "checked_source_sha256": checked,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.verus, a.controls), indent=2))
