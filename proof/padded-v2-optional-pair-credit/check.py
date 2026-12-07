"""Replay compact credit safety against the original optional-ticket pairing."""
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
PARENT = PROOF / "padded-common-host-envelope/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "pair_credit.rs"
MODULES = ("adaptive_law", "paired_law", "ticket_pairing")


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("optional_pair_credit", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    sha = rank["sha"]
    previous = json.loads(PARENT.read_bytes())
    if previous["toolchain"] != toolkit:
        raise ValueError("the original pairing was checked with a different toolchain")
    modules = [PROOF / "response-token-budget" / (stem + ".rs") for stem in MODULES]
    pins = {str(path.relative_to(ROOT)): previous["inputs_sha256"][str(path.relative_to(ROOT))]
            for path in modules}
    for path in (PARENT, RANK, REJECT, SOURCE, HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    lib = work / "lib.rs"
    with lib.open("w") as root:
        for path in (*modules, SOURCE):
            shutil.copyfile(path, work / path.name)
            root.write(f"pub mod {path.stem};\n")
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*args, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output)
        validate()
        return output.strip()
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*args, *mode, lib], work)
    rejected = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        rejected(driver, [*partial, "--verify-function", target, lib], work, work / SOURCE.name,
                 name, target, old, new)
        for name, target, old, new in (
            ("ignore_wrong_left_successor", "fixed_overlap", "==> tickets[i].0 == successor", "==> true"),
            ("credit_absence_as_a_full_reply", "absence_has_zero_credit",
             "(law::volume(width, remaining) - law::edge(pairs, stop, history, width, remaining)(p)) as nat",
             "law::volume(width, remaining)"),
            ("double_credit_a_complete_reply", "at_most_one",
             "forall|i: int, j: int| 0 <= i < j < claims.len() ==> (#[trigger] claims[i]).row != (#[trigger] claims[j]).row",
             "true"),
        )
    ]
    validate()
    return {"verified": count, "rejected": controls, "strict_flags": mode, "article_threads": 1,
            "toolchain": toolkit, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="optional-pair-credit-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
