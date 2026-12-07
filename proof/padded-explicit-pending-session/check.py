"""Verify the source-licensed pending cut over the authenticated session graph."""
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
SCORED = PROOF / "padded-auxiliary-scored-driver"
AUX = PROOF / "padded-auxiliary-packet-cuts"
FEED = PROOF / "padded-typed-raw-choice"
HELD = PROOF / "padded-held-scored-observations"
SESSION = PROOF / "padded-session-typed-driver"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("fabricate_a_pending_notice_without_a_permit", "raw_hold_without_license_stops",
     "Some(next) => Some((next, Notice::Pending)),\n                None => None,",
     "Some(next) => Some((next, Notice::Pending)),\n                None => Some((state, Notice::Pending)),"),
    ("forget_the_matching_raw_hold", "license_without_matching_raw_hold_stops",
     "s.raw.problem.is_some() || !(s.raw.held matches Some(turn) && turn_action(turn) == action),",
     "s.raw.problem.is_some(),"),
    ("permit_fresh_policy_to_mint_pending", "fresh_policy_cannot_mint_pending",
     "Some(aux::Action::Auxiliary(Request::Pending(_))) => None,",
     "Some(aux::Action::Auxiliary(Request::Pending(a))) => Some(aux::Action::Auxiliary(Request::Pending(a))),"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("pending_session", rank["BOUNDARY_CHECK"])
    native = rank["load"]("pending_session_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = SESSION / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the pending session requires its qualified toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (HERE / "check.py", HERE / "pending_cut.rs", receipt):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in exports.items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    stage = runpy.run_path(str(STAGE))["stage"]
    with native.checkout_reads() as reads:
        lib, parents = stage(work, native)
    for path in {*parents, *reads, STAGE, RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")

    modules = (AUX / "auxiliary.rs", SCORED / "scored.rs", FEED / "feed.rs", HELD / "held.rs",
               SESSION / "session.rs", HERE / "pending_cut.rs")
    for source in modules:
        shutil.copyfile(source, lib.with_name(source.name))
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "2"
    partial = [*flags, "--verify-only-module", "pending_cut"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, lib.with_name("pending_cut.rs"), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 2,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins,
            "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-explicit-pending-session-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
