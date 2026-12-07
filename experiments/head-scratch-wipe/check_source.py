#!/usr/bin/env python3
"""Verify the isolated source tree and test the ordering of the head scratch clear."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


TREE = "4e22df1331d193623c090ffdf7d45b6205e1f36e"
WIPE = "        *core::hint::black_box(&mut normalized) = [0.0f32; 128];\n"
ROTATE = "        rotary_at(&normalized, position, x, start);\n"


def require(test, message):
    if not test:
        raise ValueError(message)


def normal(source):
    result = subprocess.run(
        [
            "bash",
            "scripts/verify.sh",
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ],
        cwd=source,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    count = re.findall(
        r"verification results:: (\d+) verified, 0 errors", result.stdout
    )
    require(
        result.returncode == 0
        and count
        and "partial verification" not in result.stdout,
        result.stdout,
    )
    return [int(k) for k in count]


def wrong_order(source):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        dest = directory / "src"
        shutil.copytree(source / "src", dest)
        path = dest / "transformer.rs"
        text = path.read_text()
        require(
            text.count(WIPE) == 1 and text.count(ROTATE) == 1,
            "unrecognized clear or rotation",
        )
        path.write_text(text.replace(WIPE, "").replace(ROTATE, WIPE + ROTATE))
        result = subprocess.run(
            [
                "bash",
                "-c",
                'source "$1/scripts/env.sh" && shift && exec "$ZDR_VERUS" "$@"',
                "verus",
                str(source),
                "--crate-type",
                "lib",
                "--cfg",
                'feature="decoder"',
                "--verify-only-module",
                "transformer",
                "--verify-function",
                "*head_norm_rope",
                "--num-threads",
                "1",
                "--triggers-mode",
                "silent",
                str(dest / "lib.rs"),
            ],
            cwd=directory,
            env={**os.environ, "RUST_MIN_STACK": "67108864"},
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        require(
            result.returncode != 0
            and "error: assertion failed" in result.stdout
            and "transformer.rs" in result.stdout,
            result.stdout,
        )
        return "earlier clear violates the verified head transform"


def check(source, controls):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True).strip()

    require(git("write-tree") == TREE, "different candidate tree")
    require(
        git("diff", "--name-only") == "",
        "candidate working files differ from its index",
    )
    tracked = set(git("ls-files", "src").splitlines())
    actual = {
        str(p.relative_to(source)) for p in (source / "src").rglob("*") if p.is_file()
    }
    require(tracked == actual, "missing or extra source module")
    for file in ("scripts/verify.sh", "scripts/verify-stdlib.sh", "scripts/env.sh"):
        require(file in git("ls-files", file).splitlines(), "missing verifier entry")
    article = (source / "src/transformer.rs").read_text()
    require(
        article.count(WIPE) == 1
        and article.count(ROTATE) == 1
        and article.index(ROTATE) < article.index(WIPE),
        "different execution order",
    )
    result = normal(source)
    result_controls = [wrong_order(source)] if controls else []
    return {
        "tree": TREE,
        "transformer_sha256": hashlib.sha256(article.encode()).hexdigest(),
        "strict_verifier_counts": result,
        "controls": result_controls,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.source.resolve(), args.controls), indent=2))
