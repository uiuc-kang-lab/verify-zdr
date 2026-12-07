"""Replay the sharp interval-constrained host tape cap."""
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
SOURCE = HERE / "intervals.rs"
CONTROLS = (
    ("ignore_a_category_upper_limit", "greedy_feasible",
     "smaller(surplus, room(rows, k))", "if k == 0 { 0 } else { surplus }"),
    ("use_the_smaller_cap_first", "cap_weighted_prefix",
     "(#[trigger] rows[i]).cap <= rows[i-1].cap",
     "(#[trigger] rows[i]).cap >= rows[i-1].cap"),
    ("double_a_signed_gap_term", "gap_bound",
     "p[k-1] * gaps[k-1]", "2 * p[k-1] * gaps[k-1]"),
    ("use_the_lower_endpoint_for_positive_threshold_terms", "threshold_prefix",
     "if row.cap >= threshold { row.upper } else { row.lower }",
     "if row.cap >= threshold { row.lower } else { row.upper }"),
)



def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("host_law_intervals", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"])}

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    target = work / SOURCE.name
    shutil.copyfile(SOURCE, target)
    lib = work / "lib.rs"
    lib.write_text("pub mod intervals;\n")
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
    with tempfile.TemporaryDirectory(prefix="host-law-intervals-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
