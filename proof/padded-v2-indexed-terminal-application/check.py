"""Replay the weighted application bound for one indexed terminal source."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARM = PROOF / "padded-v2-optional-ticket-arm/check.py"
ALL_APP = PROOF / "padded-v2-all-policy-optional-application"
BALLOTS = PROOF / "padded-v2-same-row-ballot-bound"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SAME_ROW = PROOF / "padded-v2-all-policy-same-row-ballots"
SELECTED = PROOF / "padded-v2-policy-selected-terminal-source"
CLIPPED = PROOF / "padded-v2-clipped-tape-allowances"
SOURCE = HERE / "indexed_application.rs"
MODULE = SOURCE.stem
CONTROLS = (
    ("replace_the_original_callback_without_agreement", "same_admissible",
     "    requires terminal::fresh(s) ==> original(s.gate, host::host_view(s.timed.journal))\n"
     "        == selected::selected(p, source)(s.gate, host::host_view(s.timed.journal)),\n", ""),
    ("allow_a_positive_original_tape_outside_support", "original_tape_in_support",
     "        forall|j: int| 0 <= j < tapes.len() && (#[trigger] tapes[j]).1 > 0 ==> support.contains(tapes[j].0),\n", ""),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    for parent in (SAME_ROW, SELECTED, CLIPPED):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if (data["toolchain"] != identity
                or ("exports_sha256" in data and data["exports_sha256"] != exports)
                or data["strict_flags"] != ["--no-cheating", "--compile"]
                or data.get("verified_joined_graph", data.get("verified", 0)) <= 0):
            raise ValueError(f"wrong verifier inputs for {parent.name}")
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", SOURCE):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    modules = (
        PROOF / "padded-v2-optional-ticket-application/optional_application.rs",
        PROOF / "padded-scored-host-tape-mixture/mixture.rs",
        PROOF / "padded-v2-optional-ticket-host-mixture/optional_host_mixture.rs",
        PROOF / "padded-v2-optional-pair-credit/pair_credit.rs",
        PROOF / "padded-v2-optional-action-minimum/action_minimum.rs",
        PROOF / "padded-v2-optional-ticket-uniform/uniform.rs",
        PROOF / "padded-v2-selected-release-soundness/soundness.rs",
        PROOF / "padded-v2-all-policy-action-certification/all_policy.rs",
        ALL_APP / "all_policy_application.rs", BALLOTS / "ballot_application.rs",
        SELECTED / "selected_source.rs", CLIPPED / "clipped.rs", SOURCE,
    )
    with lib.open("a") as stream:
        for source in (*modules, BALLOTS / "ballots.rs", SAME_ROW / "same_row.rs"):
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unqualified staged module: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            if source in modules:
                stream.write(f"pub mod {source.stem};\n")
    for parent, child in (("hybrid", "ballots"), ("all_policy_application", "same_row")):
        with lib.with_name(parent + ".rs").open("a") as stream:
            stream.write(f'\n#[path="{child}.rs"] pub mod {child};\n')
    strict = ["--no-cheating", "--compile"]
    partial = [*flags, "--verify-only-module", MODULE]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib], work, lib.with_name(SOURCE.name),
               label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 1,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-indexed-terminal-application-") as work:
        result = check(Path(work), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
