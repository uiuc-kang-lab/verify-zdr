"""Replay the normalized V2 application with one all-policy exterior certificate."""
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
APP = PROOF / "padded-v2-optional-ticket-application/optional_application.rs"
MIX = PROOF / "padded-scored-host-tape-mixture/mixture.rs"
OPT = PROOF / "padded-v2-optional-ticket-host-mixture/optional_host_mixture.rs"
PAIR = PROOF / "padded-v2-optional-pair-credit/pair_credit.rs"
ACTIONS = PROOF / "padded-v2-optional-action-minimum/action_minimum.rs"
UNIFORM = PROOF / "padded-v2-optional-ticket-uniform/uniform.rs"
SELECTED = PROOF / "padded-v2-selected-release-soundness"
ALL_POLICY = PROOF / "padded-v2-all-policy-action-certification"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "all_policy_application.rs"
CONTROLS = (
    ("replace_the_selected_adaptive_policy", "original_policy_and_test", "timed::Setup { policy, ..base }", "base"),
    ("omit_original_packet_cut_coverage", "qualify_side",
     "&&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && (original.source.packet_covered)(rows[i].0)\n"
     "        ==> legal(rows[i].0)", "&&& true"),
)


def check(work, boundary, roster, focus):
    predecessor = runpy.run_path(str(ARM))
    lib, flags, pins, exports, identity, verifier, authenticate = predecessor["stage"](work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    for article in (SELECTED, ALL_POLICY):
        receipt = article / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if (data["toolchain"] != identity
                or any(exports.get(name) != digest for name, digest in data["exports_sha256"].items())):
            raise ValueError(f"wrong verifier inputs for {article.name}")
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", SOURCE):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    modules = (APP, MIX, OPT, PAIR, ACTIONS, UNIFORM, SELECTED / "soundness.rs",
               ALL_POLICY / "all_policy.rs", SOURCE)
    with lib.open("a") as stream:
        for source in modules:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unqualified staged module: {source}")
            staged = lib.with_name(source.name)
            if staged.exists():
                raise ValueError(f"duplicate staged proof module: {source.name}")
            shutil.copyfile(source, staged)
            stream.write(f"pub mod {source.stem};\n")
    partial = [*flags, "--verify-only-module", SOURCE.stem]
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
    strict = ["--no-cheating", "--compile"]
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-all-policy-optional-application-") as work:
        result = check(Path(work), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
