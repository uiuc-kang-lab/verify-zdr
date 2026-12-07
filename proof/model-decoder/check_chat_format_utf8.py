#!/usr/bin/env python3
"""Check UTF-8 closure on the exact production format_bytes specification."""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path
from check_decoder import HERE, ROOT


def run(verus, controls):
    text = (ROOT / "src/tokenizer_format.rs").read_text()
    start = text.index("pub open spec fn format_bytes(")
    body = text[start : text.index("pub open spec fn system_bytes(", start)].strip()
    proof = (HERE / "chat_format_utf8.rs").read_text()

    def check(d, f):
        p = d / "claims.rs"
        p.write_text(f.replace("verus! {", "verus! {\n" + body + "\n", 1))
        return subprocess.run(
            [
                verus,
                "--crate-type",
                "lib",
                "--num-threads",
                "1",
                "--triggers-mode",
                "silent",
                p,
            ],
            cwd=d,
            capture_output=True,
            text=True,
            env=os.environ | {"RUST_MIN_STACK": "67108864"},
            timeout=120,
        )

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        a = check(d, proof)
        if a.returncode or "verified, 0 errors" not in a.stdout:
            raise ValueError(a.stdout + a.stderr)
        results = {}
        if controls:
            for name, src, bad in [
                ("arbitrary_user_bytes", "requires valid_utf8(user),", "requires"),
                (
                    "arbitrary_system_bytes",
                    "Some(s) => valid_utf8(s), None => true",
                    "Some(_) => true, None => true",
                ),
            ]:
                if proof.count(src) != 1:
                    raise ValueError("source mutation mismatch")
                b = check(d, proof.replace(src, bad))
                if (
                    b.returncode == 0
                    or "precondition not satisfied" not in b.stderr + b.stdout
                ):
                    raise ValueError(
                        "lost UTF-8 control: " + name + b.stdout + b.stderr
                    )
                results[name] = "precondition not satisfied"
    return {
        "format_spec_sha256": hashlib.sha256(body.encode()).hexdigest(),
        "verus": next(s for s in a.stdout.splitlines() if "verified, 0 errors" in s),
        "controls": results,
    }


if __name__ == "__main__":
    c = argparse.ArgumentParser(description=__doc__)
    c.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    c.add_argument("--controls", action="store_true")
    a = c.parse_args()
    print(json.dumps(run(a.verus, a.controls), indent=2))
