"""Check the all-vocabulary prefix induction using the unmodified production specifications."""

import hashlib
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT
from logit_return import require


def declaration(file, name):
    s = file.read_text()
    markers = [f"pub open spec fn {name}(", f"pub proof fn {name}("]
    matches = [s.index(m) for m in markers if m in s]
    require(len(matches) == 1, "missing or ambiguous production declaration: " + name)
    start = matches[0]
    return s[start : s.index("\n}", start) + 2]


def harness():
    modules = []
    for n, deps, items in [
        (
            "kernels",
            "use vstd::float::FloatBitsProperties;",
            "score_key nan_bits is_first_max",
        ),
        (
            "generation_verified",
            "use crate::kernels; use vstd::float::FloatBitsProperties;",
            "choice unique_choice",
        ),
    ]:
        defs = [declaration(ROOT / f"src/{n}.rs", f) for f in items.split()]
        modules.append(
            f"pub mod {n} {{ use vstd::prelude::*; {deps} verus! {{\n"
            + "\n".join(defs)
            + "\n} }"
        )
    proof = (HERE / "first_max_induction.rs").read_text()
    return "\n".join(modules) + "\npub mod native_selection {\n" + proof + "\n}\n"


def source_proof(verus, negative):
    source = harness()
    out = {}
    variants = [("production", source)]
    if negative:
        for label, a, b in [
            ("last_equal_wins", "if key(s,b)<key(s,n-1)", "if key(s,b)<=key(s,n-1)"),
            (
                "scan_stops_before_full_vocabulary",
                "finite_prefix(s,i+1)",
                "finite_prefix(s,i)",
            ),
            (
                "return_last_token_unconditionally",
                "as int == fold(s,151936)",
                "as int == 151935",
            ),
        ]:
            require(source.count(a) == 1, "bad source mutation selector")
            variants.append((label, source.replace(a, b)))
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        p = d / "choice.rs"
        for label, text in variants:
            p.write_text(text)
            v = subprocess.run(
                [
                    verus,
                    "--crate-type",
                    "lib",
                    "--no-cheating",
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    p,
                ],
                check=False,
                cwd=d,
                capture_output=True,
                text=True,
                timeout=90,
            )
            msg = v.stdout + v.stderr
            if label == "production":
                require(
                    v.returncode == 0
                    and "verification results:: 9 verified, 0 errors" in msg
                    and "partial verification" not in msg,
                    msg,
                )
                out[label] = v.stdout.strip()
            else:
                require(
                    v.returncode != 0
                    and "postcondition not satisfied" in msg
                    and "resource limit" not in msg.lower(),
                    msg,
                )
                out[label] = "failed source postcondition"
    return {
        "strict_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "checks": out,
    }
