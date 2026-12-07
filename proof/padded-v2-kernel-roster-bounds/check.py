"""Replay finite original weighted roster bounds on execution-kernel classes."""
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
SOURCE = HERE / "roster_bounds.rs"
PARTIAL = PROOF / "padded-v2-partial-execution-kernels"
LOCAL = PROOF / "padded-v2-execution-kernel-graph"
TRANSFER = PROOF / "padded-v2-execution-law-transfer"
RELEASE = PROOF / "padded-v2-serial-release-bound"
CONTROLS = (
    ("allow_a_label_to_disagree_with_its_original_outcome", "one_class",
     "==> labels[rows[j].id] == truth(rows[j].outcome)", "==> true"),
    ("normalize_without_the_final_original_occurrence", "draw_normalized",
     "count(rows,all())", "count(rows.drop_last(),all())"),
    ("count_an_occurrence_as_one_unit_more_than_its_weight", "exact_probability",
     "if f(x) { x.weight } else { 0 }", "if f(x) { x.weight + 1 } else { 0 }"),
    ("sum_a_duplicate_class_claim_twice", "distinct_partition",
     "requires keys.no_duplicates(),\n    ensures sum_assigned",
     "requires true,\n    ensures sum_assigned"),
    ("normalize_without_full_positive_class_coverage", "complete_class_partition",
     "==> keys.contains(truth(rows[j].outcome))", "==> true"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("kernel_roster_bounds", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"],
                         RELEASE / "kernel_graph_rosters.py", RELEASE / "test_kernel_graph_rosters.py")}

    local_receipt = PARTIAL / "evidence.json"
    local_data = json.loads(local_receipt.read_bytes())
    if local_data["toolchain"] != identity:
        raise ValueError("inconsistent verifier inputs for partial execution kernels")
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
    shutil.copyfile(PARTIAL / "partial.rs", work / "partial.rs")
    lib = work / "lib.rs"
    lib.write_text("pub mod transfer;\npub mod graph;\npub mod partial;\npub mod roster_bounds;\n")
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
    with tempfile.TemporaryDirectory(prefix="kernel-roster-bounds-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
