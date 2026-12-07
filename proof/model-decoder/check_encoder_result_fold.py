#!/usr/bin/env python3
"""Verify the complete native encoder fold and tokenizer implementation in one crate."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from check_decoder import ROOT, HERE
from kv_lifetime_machine import require


def run(verus, controls=True):
    env = os.environ | {"ZDR_VERUS": str(verus), "RUST_MIN_STACK": "67108864"}
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        src = work / "src"
        src.mkdir()
        for f in (ROOT / "src").glob("tokenizer*.rs"):
            shutil.copy2(f, src)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        modules = (
            "chat_format_utf8",
            "encode_driver_fold",
            "nfc_induction",
            "bpe_induction",
            "piece_fold",
            "encoder_result_fold",
        )
        for name in modules:
            body = (HERE / (name + ".rs")).read_text()
            if name == "chat_format_utf8":
                body = "use crate::tokenizer::verified_format::format_bytes;\n" + body
            (src / (name + ".rs")).write_text(body)
        (src / "lib.rs").write_text(
            "#![no_std]\nmod tokenizer;\n"
            + "".join("#[cfg(verus_keep_ghost)] mod " + m + ";\n" for m in modules)
        )
        exports = work / "exports"
        subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", exports],
            env=env,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        cmd = [
            verus,
            "--crate-type",
            "lib",
            "--import",
            f"tokenizer_std_specs={exports / 'std.vir'}",
            "--extern",
            f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]

        def verify(options):
            return subprocess.run(
                [*cmd, *options, src / "lib.rs"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                timeout=1800,
            )

        full = verify(["--no-cheating"])
        require(
            full.returncode == 0
            and "verified, 0 errors" in full.stdout
            and "partial verification" not in full.stdout,
            full.stdout + full.stderr,
        )
        good = next(
            line
            for line in full.stdout.splitlines()
            if "verification results::" in line
        )
        rejected = []
        if controls:
            path = src / "encoder_result_fold.rs"
            original = path.read_text()
            for name, old, new in [
                (
                    "ignore_remaining_token_space",
                    "segments(b.skip(n as int),sc,(room-1) as nat)",
                    "segments(b.skip(n as int),sc,room)",
                ),
                (
                    "hide_bpe_scratch_error",
                    "Err(err)=>Some(Err(err)), Ok(ids)=>",
                    "Err(_)=>Some(Err(TokenizerError::OutputTooSmall)), Ok(ids)=>",
                ),
                (
                    "suppress_partial_segment_error",
                    "None=>None, Some(Err(err))=>Some(Err(err)),",
                    "None=>None, Some(Err(_))=>Some(Ok(Seq::empty())),",
                ),
            ]:
                require(old in original, "stale encoder mutation")
                path.write_text(original.replace(old, new, 1))
                p = verify(["--verify-module", "encoder_result_fold"])
                require(
                    p.returncode != 0
                    and any(
                        s in p.stderr + p.stdout
                        for s in (
                            "postcondition not satisfied",
                            "precondition not satisfied",
                            "assertion failed",
                        )
                    ),
                    "undetected encoder mutation " + name + "\n" + p.stderr + p.stdout,
                )
                rejected.append(name)
        return {"strict": good, "semantic_controls": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(run(args.verus.resolve()), indent=2))
