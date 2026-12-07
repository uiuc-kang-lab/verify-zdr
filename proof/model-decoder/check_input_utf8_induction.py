#!/usr/bin/env python3
"""Verify scalar rules and loop invariants against vstd's Unicode-scalar specification."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE
from input_utf8_spec import production
from kv_lifetime_machine import require


def run(verus, negative):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path / "lib.rs").write_text(
            "#![no_std]\nmod production;\nmod input_utf8_induction;\n"
        )
        (path / "production.rs").write_text(
            "use vstd::prelude::*;\nverus! {\n"
            + "\n".join(x[0] for x in production().values())
            + "\n}\n"
        )
        work = path / "input_utf8_induction.rs"
        source = (HERE / work.name).read_text()
        work.write_text(source)

        def verify():
            return subprocess.run(
                [
                    verus,
                    "--no-cheating",
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    "--crate-type",
                    "lib",
                    "lib.rs",
                ],
                check=False,
                cwd=path,
                capture_output=True,
                text=True,
                timeout=240,
            )

        p = verify()
        require(
            not p.returncode
            and "verified, 0 errors" in p.stdout
            and "partial verification" not in p.stdout,
            p.stdout + p.stderr,
        )
        controls = {}
        if negative:
            for name, old, new in [
                (
                    "accept_invalid_second",
                    "else if !second { 1 }",
                    "else if !second { 4 }",
                ),
                (
                    "preserve_wrong_scalar_prefix",
                    "index+width(bytes[index])",
                    "index+1",
                ),
                (
                    "drop_third_byte_error_detail",
                    "else if !third { 2 }",
                    "else if !third { 1 }",
                ),
                (
                    "claim_invalid_final_prefix",
                    "ensures u::valid_utf8(bytes),",
                    "ensures !u::valid_utf8(bytes),",
                ),
            ]:
                require(source.count(old) == 1, "stale source mutation")
                work.write_text(source.replace(old, new))
                q = verify()
                require(
                    q.returncode
                    and (
                        "postcondition not satisfied" in q.stderr
                        or "assertion failed" in q.stderr
                    ),
                    "no semantic source failure: " + name + q.stderr,
                )
                controls[name] = "failed semantic obligation"
        return {"strict": p.stdout.strip(), "rejected": controls}


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    a.add_argument("--controls", action="store_true")
    args = a.parse_args()
    print(json.dumps(run(args.verus, args.controls), indent=2))
