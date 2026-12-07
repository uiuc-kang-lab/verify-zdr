"""Replay exact inversion of the original weighted clipped packet headroom."""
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
SOURCE = HERE / "weighted.rs"
LOCAL = PROOF / "padded-v2-packet-headroom"
CONTROLS = (
    ("discard_preceding_selected_occurrences", "split_original",
     "+ selected_mass(rows.drop_last(), selected)", ""),
    ("ignore_fixed_caps_of_other_tapes", "split_original",
     "b.population * fixed(key)", "0"),
    ("treat_negative_local_target_as_zero", "exact_count",
     "if target < 0 {\n        None", "if target < 0 {\n        Some(0)"),
    ("drop_the_certified_bad_floor", "joint_feasibility",
     "if known_bad(key) < floor { floor } else { known_bad(key) }", "floor"),
    ("extend_a_tape_whose_cap_changes", "extension_preserves_aggregate",
     "if local::scaled_cap(budgets(key), n) == local::scaled_cap(budgets(key), counts(key)) {",
     "if true {"),
)



def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("weighted_packet_headroom", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"])}

    local_receipt = LOCAL / "evidence.json"
    local_data = json.loads(local_receipt.read_bytes())
    if local_data["toolchain"] != identity:
        raise ValueError("inconsistent verifier inputs for local headroom")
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
    shutil.copyfile(LOCAL / "headroom.rs", work / "headroom.rs")
    lib = work / "lib.rs"
    lib.write_text("pub mod headroom;\npub mod weighted;\n")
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
    with tempfile.TemporaryDirectory(prefix="weighted-packet-headroom-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
