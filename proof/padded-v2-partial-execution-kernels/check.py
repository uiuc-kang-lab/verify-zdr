"""Replay auditable partial deployment-kernel coupling and graph credit."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "partial.rs"
LOCAL = PROOF / "padded-v2-execution-kernel-graph"
TRANSFER = PROOF / "padded-v2-execution-law-transfer"
RELEASE = PROOF / "padded-v2-serial-release-bound"
CONTROLS = (
    ("overcredit_the_larger_lower_bound", "residual_masses",
     "b.lower_left <= b.lower_right", "b.lower_left >= b.lower_right"),
    ("mark_the_uncertified_product_as_matched", "tensor_valid",
     "Node { left: l, right: r, matched: false }", "Node { left: l, right: r, matched: true }"),
    ("omit_residual_normalization", "exact_coupling",
     "common(rows) + tensor(left_residual(rows),right_residual(rows),1real/r)",
     "common(rows) + tensor(left_residual(rows),right_residual(rows),1real)"),
    ("drop_credit_when_residual_is_zero", "exact_coupling",
     "if r == 0real {\n        common(rows)", "if r == 0real {\n        seq![]"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("partial_execution_kernels", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"],
                         RELEASE / "partial_kernel_graph.py", RELEASE / "test_partial_kernel_graph.py")}

    local_receipt = LOCAL / "evidence.json"
    local_data = json.loads(local_receipt.read_bytes())
    if local_data["toolchain"] != identity:
        raise ValueError("inconsistent verifier inputs for execution law transfer")
    pins[str(local_receipt.relative_to(ROOT))] = sha(local_receipt)
    for name, digest in local_data["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    target = work / SOURCE.name
    shutil.copyfile(SOURCE, target)
    shutil.copyfile(TRANSFER / "transfer.rs", work / "transfer.rs")
    shutil.copyfile(LOCAL / "graph.rs", work / "graph.rs")
    lib = work / "lib.rs"
    lib.write_text("pub mod transfer;\npub mod graph;\npub mod partial;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*partial, "--verify-function", method, lib],
                       work, target, name, method, old, new)
                for name, method, old, new in CONTROLS]
    authenticate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="partial-execution-kernels-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
