"""Verify ordinary authorized observations during one outstanding scored V2 receive."""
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
NATIVE = PROOF / "padded-native-stop-successor"
ROWS = PROOF / "padded-native-typed-stop-rows"
SUPPORTED = PROOF / "padded-supported-reply-envelope"
HELD = PROOF / "padded-held-scored-observations"
SESSION = PROOF / "padded-session-typed-driver"
TYPED = PROOF / "padded-generic-scored-application"
SESSION_APP = PROOF / "padded-session-typed-application"
INVOCATION = PROOF / "padded-native-pending-invocation"
NATIVE_SCORED = PROOF / "padded-native-pending-scored"
REPOLL = PROOF / "padded-native-pending-repoll"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("invent_an_ordinary_observation_without_authority", "rejected_observation_stops",
     "Some((next, native::Notice::Observed(value))) => Some((request, next, value)),\n                    _ => None,",
     "Some((next, native::Notice::Observed(value))) => Some((request, next, value)),\n"
     "                    _ => Some((request, body.auxiliary, arbitrary())),"),
    ("forget_the_latest_pending_sample_during_an_ordinary_observation", "observation_first_return",
     "repoll::State { inner: native::State { body, ..s.inner }, ..s }",
     "repoll::State { inner: native::State { body, ..s.inner }, last_sample: None }"),
    ("continue_on_an_outer_stop", "outer_stop",
     "choose: |s| if observe_at(p, outer, s).is_some() { Some(m::Command::Local) } else { (base.choose)(s) },",
     "choose: |s| if observe_at(p, outer, s).is_some() || outer(p.tape, host::host_view(s.inner.body.history)).is_none()"
     " { Some(m::Command::Local) } else { (base.choose)(s) },"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("native_pending_auxiliary", rank["BOUNDARY_CHECK"])
    native = rank["load"]("native_pending_auxiliary_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = REPOLL / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the active observation proof requires its qualified predecessor toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (HERE / "check.py", HERE / "active_aux.rs", receipt):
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
    modules = (
        AUX / "auxiliary.rs", SCORED / "scored.rs", FEED / "feed.rs",
        HELD / "held.rs", SESSION / "session.rs", TYPED / "typed_application.rs", SESSION_APP / "session_application.rs",
        ROWS / "rows.rs", NATIVE / "successor.rs", INVOCATION / "invocation.rs", NATIVE_SCORED / "native_scored.rs",
        REPOLL / "repoll.rs", HERE / "active_aux.rs",
    )
    if not (lib.parent / "supported.rs").is_file():
        modules = (SUPPORTED / "supported.rs", *modules)
    for path in {*parents, *reads, *modules, STAGE, RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")

    for source in modules:
        shutil.copyfile(source, lib.with_name(source.name))
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "1"
    partial = [*flags, "--verify-only-module", "active_aux"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, lib.with_name("active_aux.rs"), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 1,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins,
            "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-native-pending-auxiliary-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
