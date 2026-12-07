"""Replay finite-law comparison and its endpoint control under strict Verus."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "comparison.rs"
MIXTURE = HERE.parent / "padded-v2-public-timing-mixture/mixture.rs"
CONTROLS = (
    ("drop_the_common_slow_component_error", "approximate_at_counts",
     "    only_one*k + common_fast*df + common_slow*ds",
     "    only_one*k + common_fast*df"),
    ("credit_only_the_lower_endpoint_of_the_mixture_range", "endpoint_controls_every_mixture",
     "    max(cap(2*n,2*low,low+high,k,df,ds),cap(2*n,2*high,low+high,k,df,ds))",
     "    cap(2*n,2*low,low+high,k,df,ds)"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("approximate_mixture", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    strict = ["--no-cheating", "--compile"]
    parent = MIXTURE.with_name("evidence.json")
    receipt = json.loads(parent.read_bytes())
    if receipt["strict_flags"] != strict or receipt["verified"] <= 0 or receipt["toolchain"] != identity:
        raise ValueError("expected the strict public mixture receipt from this toolchain")
    pins = dict(receipt["inputs_sha256"])
    for source in (SOURCE, parent, Path(__file__).resolve(), RANK, REJECT, rank["BOUNDARY_CHECK"],
                   HERE / "evaluate.py", HERE / "test_evaluate.py"):
        name = str(source.relative_to(ROOT))
        digest = rank["sha"](source)
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    def authenticate():
        for name, digest in pins.items():
            path = Path(name)
            if path.is_absolute() or ".." in path.parts or rank["sha"](ROOT / path) != digest:
                raise ValueError(f"proof input changed: {name}")

    authenticate()
    if pins.get(str(MIXTURE.relative_to(ROOT))) != rank["sha"](MIXTURE):
        raise ValueError("missing pin for public mixture source")
    with tempfile.TemporaryDirectory(prefix="v2-approximate-mixture-") as temp:
        work = Path(temp)
        lib = work / "lib.rs"
        lib.write_text("pub mod mixture;\npub mod comparison;\n")
        shutil.copyfile(MIXTURE, work / MIXTURE.name)
        article = work / SOURCE.name
        shutil.copyfile(SOURCE, article)
        flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1"]
        reject = runpy.run_path(str(REJECT))["require_rejection"]
        rejected = [reject(driver, [*flags, "--verify-only-module", "comparison", "--verify-function", method, lib],
                           work, article, name, method, old, new)
                    for name, method, old, new in CONTROLS]
        count = driver.strict([*flags, *strict, lib], work)

    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(HERE)],
                           check=True, capture_output=True, text=True)
    test_count = int(next(line for line in tests.stderr.splitlines() if line.startswith("Ran ")).split()[1])
    if test_count == 0:
        raise ValueError("expected evaluator tests")
    authenticate()
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity, "evaluator_tests": test_count}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
