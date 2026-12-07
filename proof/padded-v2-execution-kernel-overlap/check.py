"""Verify normalized finite joint overlap and replay the kernel audit tests."""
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
SOURCE = HERE / "overlap.rs"
AUDIT = PROOF / "padded-v2-serial-release-bound"
CONTROLS = (
    ("ignore_the_shared_complete_outcome_mass", "any_exact_coupling_has_residual_mismatch",
     "        if a <= b { a } else { b }",
     "        0"),
    ("omit_the_residual_product", "margin",
     "    |i:nat,j:nat| shared_at(h,i)(j) + left_residual(h)(i)*right_residual(h)(j)",
     "    |i:nat,j:nat| shared_at(h,i)(j)"),
    ("erase_the_coupling_scale_at_zero_residual", "attain_exact_overlap",
     "    if residual(h) > 0 { residual(h) } else { 1 }",
     "    if residual(h) > 0 { residual(h) } else { 0 }"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("execution_kernel_overlap", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    inputs = (SOURCE, Path(__file__).resolve(), RANK, REJECT, rank["BOUNDARY_CHECK"],
              AUDIT / "execution_kernel_audit.py", AUDIT / "test_execution_kernel_audit.py",
              PROOF / "padded-v2-pricing-evidence/check.py", PROOF / "padded-v2-release-pricing/check.py")
    pins = {str(path.relative_to(ROOT)): rank["sha"](path) for path in inputs}
    with tempfile.TemporaryDirectory(prefix="v2-execution-kernel-overlap-") as temp:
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

    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(AUDIT),
                            "-p", "test_execution_kernel_audit.py"], check=True, capture_output=True, text=True)
    test_count = int(next(line for line in tests.stderr.splitlines() if line.startswith("Ran ")).split()[1])
    if test_count == 0:
        raise ValueError("expected kernel audit tests")
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"proof input changed: {name}")
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity, "kernel_audit_tests": test_count}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
