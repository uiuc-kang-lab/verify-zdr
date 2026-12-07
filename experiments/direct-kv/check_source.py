#!/usr/bin/env python3
"""Verify the candidate's actual cache modules and reject altered publishers."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

MODULES = (
    "session",
    "cache",
    "layered_cache",
    "native_float",
    "decoder_cache",
    "float_bits",
)
FIXED_TREE = "49183ae8a4706b31a9d7a4dba6ebda34e6beef0b"


def replay(source, verus, controls):
    if (
        subprocess.check_output(["git", "-C", source, "write-tree"], text=True).strip()
        != FIXED_TREE
    ):
        raise ValueError("wrong reconstructed candidate source tree")
    modules = [f"src/{m}.rs" for m in MODULES]
    subprocess.run(["git", "-C", source, "diff", "--quiet", "--", *modules], check=True)
    results = {}
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        main = d / "model.rs"
        main.write_text("#![no_std]\n" + "".join(f"pub mod {m};\n" for m in MODULES))
        for m in MODULES:
            shutil.copyfile(source / f"src/{m}.rs", d / f"{m}.rs")

        def check():
            return subprocess.run(
                [
                    verus,
                    "--crate-type",
                    "lib",
                    "--no-cheating",
                    main,
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                ],
                cwd=d,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )

        baseline = check()
        count = re.search(
            r"verification results:: (\d+) verified, 0 errors", baseline.stdout
        )
        if baseline.returncode or not count or int(count[1]) < 1:
            raise ValueError(baseline.stdout)
        if controls:
            for label, old, new, diagnostic in [
                (
                    "wrong-key-bits",
                    "k[i].to_bits()",
                    "k[i].to_bits() ^ 1",
                    "postcondition not satisfied",
                ),
                (
                    "repeat-first-word",
                    "self.append(words.word(i))",
                    "self.append(words.word(0))",
                    "invariant not satisfied",
                ),
            ]:
                p = d / "session.rs"
                original = p.read_text()
                if original.count(old) != 1:
                    raise ValueError(f"unexpected {label} target")
                p.write_text(original.replace(old, new))
                out = check()
                p.write_text(original)
                if (
                    not out.returncode
                    or diagnostic not in out.stdout
                    or "session.rs" not in out.stdout
                ):
                    raise ValueError(
                        f"missing expected {label} diagnosis:\n{out.stdout}"
                    )
                results[label] = diagnostic
    return {
        "tree": FIXED_TREE,
        "source_sha256": {
            m: hashlib.sha256((source / m).read_bytes()).hexdigest() for m in modules
        },
        "strict_verified": int(count[1]),
        "controls": results,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--verus", type=Path, required=True)
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(
        json.dumps(replay(a.source.resolve(), a.verus.resolve(), a.controls), indent=2)
    )
