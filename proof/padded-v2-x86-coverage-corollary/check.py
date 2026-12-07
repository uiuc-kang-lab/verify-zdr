"""Replay the original fixed-x86 five- and seven-unit conditional corollaries."""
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
SAME_ROW = PROOF / "padded-v2-all-policy-same-row-ballots"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "corollary.rs"
AUDITED = PROOF / "padded-v2-audited-exterior"
TRANSFER = PROOF / "padded-v2-execution-law-transfer"
FIXED = PROOF / "padded-v2-fixed-profile"
SERIAL_PROFILE = PROOF / "padded-v2-serial-profile"
MODULE = SOURCE.stem
COROLLARIES = {
    "five_across_class": {"numerator": 5, "denominator": 65536},
    "seven_on_original_tapes": {"numerator": 7, "denominator": 65536},
}
CONTROLS = (
    ("omit_ideal_uncovered_charge_ceiling", "compact_fits",
     "&&& resolution() * audit.uncovered_ideal <= packet.roster * b.total", ""),
    ("allow_losing_mass_on_multiple_transfer_cuts", "one_miss_product",
     "            keep(i) == 1real", "            keep(i) >= 65535real/65536real"),
    ("omit_exact_ideal_model_correspondence", "seven_from_original_row",
     "&&& transfer::model(source.ideal,policy,tape,fuel) == numerical_rate(row.ideal)", ""),
    ("normalize_without_all_original_tape_occurrences", "normalizes_original_tapes",
     "original_draw(tapes,1real/(f::weight(tapes) as real))",
     "original_draw(tapes,1real/(f::weight(tapes.drop_last()) as real))"),
)


def replay_profiles(pins, sha):
    confirmed = {}
    for name, article, inputs in (("fixed", FIXED, "input_sha256"),
                                  ("serial", SERIAL_PROFILE, "inputs_sha256")):
        selector = article / "check.py"
        receipt = article / "evidence.json"
        expected = json.loads(receipt.read_bytes())
        replayed = runpy.run_path(str(selector))["select"]()
        if replayed != expected or replayed["architecture"] != "x86_64":
            raise ValueError(f"original {name} x86 profile did not replay")
        for path, digest in replayed[inputs].items():
            if pins.setdefault(path, digest) != digest:
                raise ValueError(f"conflicting profile input: {path}")
        for path in (selector, receipt):
            pins[str(path.relative_to(ROOT))] = sha(path)
        confirmed[name] = {"selector_sha256": sha(selector), "receipt_sha256": sha(receipt)}
    return confirmed


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    for parent in (AUDITED, TRANSFER):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity or data.get("exports_sha256", exports) != exports:
            raise ValueError(f"wrong verifier inputs for {parent.name}")
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", SOURCE):
        pins[str(path.relative_to(ROOT))] = sha(path)
    profiles = replay_profiles(pins, sha)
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
        ALL_APP / "all_policy_application.rs", BALLOTS / "ballot_application.rs", AUDITED / "audited_exterior.rs",
        TRANSFER / "transfer.rs", SOURCE,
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
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 1,
            "conditional_corollaries": COROLLARIES, "replayed_x86_profiles": profiles,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-x86-coverage-corollary-") as work:
        result = check(Path(work), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
