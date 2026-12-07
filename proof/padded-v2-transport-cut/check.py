"""Replay the transport cut, exact coupling optimality, and pairing tests."""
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
SOURCE = HERE / "transport.rs"
CONTROLS = (
    ("omit_capacity_from_left_outside_the_cut", "good_subflow_le_cut",
     "    capacity(supply,|i:int| !l(i),supply.len()) + capacity(demand,r,demand.len())",
     "    capacity(demand,r,demand.len())"),
    ("allow_good_edges_to_cross_the_cut", "good_subflow_le_cut",
     "    requires subflow(edges,supply,demand,good), closed_cut(supply,demand,good,l,r),",
     "    requires subflow(edges,supply,demand,good),"),
    ("claim_optimality_without_attaining_the_cut", "cut_witness_is_optimal",
     "        closed_cut(supply,demand,good,l,r), retained(witness,good) == cut(supply,demand,l,r),",
     "        closed_cut(supply,demand,good,l,r),"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("transport_cut", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    inputs = (SOURCE, Path(__file__).resolve(), RANK, REJECT, rank["BOUNDARY_CHECK"],
              HERE / "pairing.py", HERE / "build_action.py", HERE / "test_pairing.py",
              PROOF / "padded-v2-serial-release-bound/branch_audit.py",
              PROOF / "padded-v2-pricing-evidence/check.py", PROOF / "padded-v2-release-pricing/check.py")
    pins = {str(path.relative_to(ROOT)): rank["sha"](path) for path in inputs}
    with tempfile.TemporaryDirectory(prefix="v2-transport-cut-") as temp:
        work = Path(temp)
        article = work / SOURCE.name
        shutil.copyfile(SOURCE, article)
        flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1"]
        reject = runpy.run_path(str(REJECT))["require_rejection"]
        rejected = [reject(driver, [*flags, "--verify-root", "--verify-function", method, article],
                           work, article, name, method, old, new)
                    for name, method, old, new in CONTROLS]
        strict = ["--no-cheating", "--compile"]
        count = driver.strict([*flags, *strict, article], work)

    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(HERE), "-p", "test_pairing.py"],
                           check=True, capture_output=True, text=True)
    test_count = int(next(line for line in tests.stderr.splitlines() if line.startswith("Ran ")).split()[1])
    if test_count == 0:
        raise ValueError("expected pairing tests")
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"proof input changed: {name}")
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity, "pairing_tests": test_count}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
