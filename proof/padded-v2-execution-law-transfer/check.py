"""Replay adaptive deployment-to-model execution law transfer."""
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
SOURCE = HERE / "transfer.rs"
RELEASE = PROOF / "padded-v2-serial-release-bound"
CONTROLS = (
    ("forget_per_history_retention", "tree",
     "&&& (s.matched ==> expect(j,match_vote()) >= keep(i))", ""),
    ("allow_a_mismatch_to_regain_credit", "tree",
     "next.matched ==> s.matched && agreed(next)", "next.matched ==> agreed(next)"),
    ("omit_terminal_ballot_agreement", "tree",
     "==> left_test(s.left) == right_test(s.right)", "==> true"),
    ("drop_the_ideal_arm_discrepancy", "deployment_gap",
     "+(1real-arm_retained(ideal_arm,end))", ""),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("execution_law_transfer", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"],
                         RELEASE / "execution_law_transfer.py", RELEASE / "test_execution_law_transfer.py")}

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    target = work / SOURCE.name
    shutil.copyfile(SOURCE, target)
    lib = work / "lib.rs"
    lib.write_text("pub mod transfer;\n")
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
    with tempfile.TemporaryDirectory(prefix="execution-law-transfer-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
