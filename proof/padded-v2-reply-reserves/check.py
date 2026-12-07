"""Verify per-reply transport ceilings and their simultaneous reserve optimum."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "reserves.rs"
TRANSPORT = PROOF / "padded-v2-transport-cut/transport.rs"
CONTROLS = (
    ("discard_the_original_positive_reply_mass", "paired_mass_le_minimum",
     "    minimum(reply_mass(supply,left,reply),reply_mass(demand,right,reply))", "    0"),
    ("claim_optimality_without_per_reply_saturation", "saturating_coupling_optimal",
     "            paired_mass(witness,left,right,allowed,reply) == class_cap(supply,demand,left,right,reply)\n"
     "        },\n    ensures score",
     "            paired_mass(witness,left,right,allowed,reply) <= class_cap(supply,demand,left,right,reply)\n"
     "        },\n    ensures score"),
    ("infer_saturation_from_an_ordinary_upper_bound", "unit_score_saturates",
     "        score(classes,a,unit_reserve()) == score(classes,b,unit_reserve()),",
     "        score(classes,a,unit_reserve()) <= score(classes,b,unit_reserve()),"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("reply_reserves", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    strict = ["--no-cheating", "--compile"]
    parent = TRANSPORT.with_name("evidence.json")
    receipt = json.loads(parent.read_bytes())
    if receipt["strict_flags"] != strict or receipt["verified"] <= 0 or receipt["toolchain"] != identity:
        raise ValueError("expected the strict transport cut receipt from this toolchain")
    pins = dict(receipt["inputs_sha256"])
    for source in (SOURCE, parent, Path(__file__).resolve(), RANK, REJECT, rank["BOUNDARY_CHECK"],
                   HERE / "prepare_branch.py", HERE / "test_prepare.py"):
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
    if pins.get(str(TRANSPORT.relative_to(ROOT))) != rank["sha"](TRANSPORT):
        raise ValueError("missing pin for transport cut source")
    with tempfile.TemporaryDirectory(prefix="v2-reply-reserves-") as temp:
        work = Path(temp)
        lib = work / "lib.rs"
        lib.write_text("pub mod transport;\npub mod reserves;\n")
        shutil.copyfile(TRANSPORT, work / TRANSPORT.name)
        article = work / SOURCE.name
        shutil.copyfile(SOURCE, article)
        flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1"]
        reject = runpy.run_path(str(REJECT))["require_rejection"]
        rejected = [reject(driver, [*flags, "--verify-only-module", "reserves", "--verify-function", method, lib],
                           work, article, name, method, old, new)
                    for name, method, old, new in CONTROLS]
        count = driver.strict([*flags, *strict, lib], work)

    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(HERE),
                            "-p", "test_prepare.py"], check=True, capture_output=True, text=True)
    test_count = int(next(line for line in tests.stderr.splitlines() if line.startswith("Ran ")).split()[1])
    if test_count == 0:
        raise ValueError("expected branch preparation tests")
    authenticate()
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity, "preparation_tests": test_count}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
