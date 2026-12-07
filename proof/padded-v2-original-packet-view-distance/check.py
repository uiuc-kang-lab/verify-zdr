"""Replay the original singleton packet middle through exact journal distance."""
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
RANK = PROOF / "padded-rank-joint-law/check.py"
PROMPT = PROOF / "padded-prompt-acceptance/check.py"
SUBSTITUTION = PROOF / "padded-v2-terminal-test-substitution"
SUBSTITUTION_SHA256 = "6bcb1231a3c6b1395e910114e1270fbc2b60b13cd770d7a506175e37c39f064d"
ABSENCE = PROOF / "padded-v2-terminal-view-bound/absence.rs"
BALLOTS = PROOF / "padded-v2-same-row-ballot-bound/ballots.rs"
DISTANCE = PROOF / "padded-v2-terminal-view-distance/distance.rs"
DISTANCE_SHA256 = "b33efa1ebc607ee5b626212188278c0f596d0d97d7916af4743005a8a4bac9dc"
DISTANCE_RECEIPT = DISTANCE.with_name("evidence.json")
DISTANCE_RECEIPT_SHA256 = "1d53222225ec3fe38b882de4ba9aa918e662e3dc38fcbdca12c90bc58b54221b"
APPLICATION = PROOF / "padded-v2-optional-ticket-application/optional_application.rs"
APPLICATION_RECEIPT = APPLICATION.with_name("evidence.json")
APPLICATION_RECEIPT_SHA256 = "92c859d687d5d18d82c6f4b86cd1a731d263f60272cfe2d6ec49f590f9cb3a81"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "packet_distance.rs"
BRIDGE = HERE / "application_gap.rs"
CONTROLS = (
    ("packet_distance", "grouped_test", "accept_incomplete_positive_class_key_coverage",
     "==> keys.contains(#[trigger] values(i))", "==> (#[trigger] values(i)) == values(i)"),
    ("packet_distance", "common_mass_scale", "drop_a_positive_original_class_excess",
     "distance::positive((b.left as int)-(b.right as int))", "0nat"),
    ("application_gap", "compose", "cross_original_real_packet_orientation",
     "&&& packet.real == hybrid::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,true)",
     "&&& packet.real == hybrid::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,false)"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]

    def pin(path, expected=None):
        key = str(path.relative_to(ROOT))
        digest = sha(path)
        if (expected is not None and digest != expected) or pins.setdefault(key, digest) != digest:
            raise ValueError(f"changed staged input: {key}")

    receipt = SUBSTITUTION / "evidence.json"
    pin(receipt, SUBSTITUTION_SHA256)
    previous = json.loads(receipt.read_bytes())
    if (previous["strict_flags"] != STRICT or previous["verified_joined_graph"] <= 0
            or previous["toolchain"] != identity or previous["exports_sha256"] != exports):
        raise ValueError("unexpected original terminal substitution receipt")
    for key, digest in previous["inputs_sha256"].items():
        if pins.setdefault(key, digest) != digest:
            raise ValueError(f"conflicting original driver input: {key}")

    for receipt, receipt_hash, source in ((DISTANCE_RECEIPT, DISTANCE_RECEIPT_SHA256, DISTANCE),
                                          (APPLICATION_RECEIPT, APPLICATION_RECEIPT_SHA256, APPLICATION)):
        pin(receipt, receipt_hash)
        upstream = json.loads(receipt.read_bytes())
        count = upstream.get("verified_joined_graph", upstream.get("verified", 0))
        if (upstream["strict_flags"] != STRICT or count <= 0 or upstream["toolchain"] != identity
                or upstream.get("exports_sha256", exports) != exports):
            raise ValueError(f"unexpected predecessor receipt: {receipt}")
        pin(source, upstream["inputs_sha256"][str(source.relative_to(ROOT))])

    pin(HERE / "check.py")
    pin(SOURCE)
    pin(BRIDGE)
    pin(DISTANCE, DISTANCE_SHA256)
    locate = b"pub open spec fn agrees_on_reached_absences"
    limit = b"proof fn equal_sums"
    source = ABSENCE.read_bytes()
    if source.count(locate) != 1 or source.count(limit) != 1:
        raise ValueError("changed exact reached-absence fragment")
    pin(ABSENCE)
    body = source[source.index(locate):source.index(limit)]
    lib.with_name("reached.rs").write_bytes(
        b"use crate::adaptive_law as law;\nuse vstd::prelude::*;\nverus! {\n" + body + b"}\n")
    pin(BALLOTS)
    shutil.copyfile(BALLOTS, lib.with_name(BALLOTS.name))
    with lib.with_name("hybrid.rs").open("a") as output:
        output.write('\n#[path = "ballots.rs"] pub mod ballots;\n')
    modules = ("substitution", "covered_absence", "packet_views")
    for name in modules:
        path = SUBSTITUTION / (name + ".rs")
        pin(path)
        shutil.copyfile(path, lib.with_name(path.name))
    shutil.copyfile(DISTANCE, lib.with_name(DISTANCE.name))
    shutil.copyfile(APPLICATION, lib.with_name(APPLICATION.name))
    shutil.copyfile(SOURCE, lib.with_name(SOURCE.name))
    shutil.copyfile(BRIDGE, lib.with_name(BRIDGE.name))
    with lib.open("a") as output:
        output.writelines(f"pub mod {name};\n" for name in (
            "reached", *modules, "distance", APPLICATION.stem, SOURCE.stem, BRIDGE.stem))
    authenticate()

    if focus:
        partial = [*flags, "--verify-only-module", focus, "--multiple-errors", "8"]
        partial[partial.index("--rlimit") + 1] = "3"
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()

    reject = runpy.run_path(str(PROMPT))["require_rejection"]
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", module, "--verify-function", method, lib],
               work, lib.with_name(module + ".rs"), label, method, before, after)
        for module, method, label, before, after in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const=SOURCE.stem, choices=(SOURCE.stem, BRIDGE.stem))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-original-packet-view-distance-") as temp:
        result = check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
