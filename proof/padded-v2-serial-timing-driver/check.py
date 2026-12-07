"""Verify the source-qualified serial timing driver."""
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
TIMED = PROOF / "padded-native-scored-timed-return"
REPOLL = PROOF / "padded-native-pending-repoll"
SCORER = PROOF / "padded-native-pending-scored"
INVOCATION = PROOF / "padded-native-pending-invocation"
TIMING = PROOF / "padded-native-timing-aware-session"
SERIAL = PROOF / "padded-v2-serial-schedule"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("permit_a_step_after_the_gate_is_terminal", "terminal_prevents_resume",
     "if gate.mode != serial::Mode::Open || !timing::coherent(at) || action.is_none() {",
     "if !timing::coherent(at) || action.is_none() {"),
    ("lose_the_failure_retirement_latch", "failure_is_silent_and_terminal",
     "Plan::Retire(gate) if event is Local => State { gate, ..s },",
     "Plan::Retire(_) if event is Local => s,"),
    ("discard_the_reached_pending_token_at_a_host_stop", "stop_keeps_score",
     "State { gate: serial::step(s.gate, serial::Input::Stop, false), ..s }",
     "State { gate: serial::State { pending: None, ..serial::step(s.gate, serial::Input::Stop, false) }, ..s }"),
    ("reuse_an_old_native_request_ordinal", "old_native_request_cannot_enter",
     "&& token.address == token.original.request.address && later_native_request(gate, token) =>",
     "&& token.address == token.original.request.address =>"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("serial_timing", rank["BOUNDARY_CHECK"])
    native = rank["load"]("serial_timing_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    exports = None
    for predecessor in (TIMING, SERIAL):
        receipt = predecessor / "evidence.json"
        previous = json.loads(receipt.read_bytes())
        if previous["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {predecessor.name}")
        if "exports_sha256" in previous:
            if exports is not None and exports != previous["exports_sha256"]:
                raise ValueError("predecessor receipts disagree on their warm exports")
            exports = previous["exports_sha256"]
        for name, digest in previous["inputs_sha256"].items():
            if pins.get(name, digest) != digest:
                raise ValueError(f"conflicting predecessor input: {name}")
            pins[name] = digest
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", HERE / "serial_timing.rs"):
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
        ROWS / "rows.rs", NATIVE / "successor.rs", INVOCATION / "invocation.rs",
        SCORER / "native_scored.rs", TIMED / "timed_return.rs", REPOLL / "repoll.rs",
        TIMING / "timing_session.rs", SERIAL / "serial.rs", HERE / "serial_timing.rs",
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
    partial = [*flags, "--verify-only-module", "serial_timing"]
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
               work, lib.with_name("serial_timing.rs"), label, target, old, new)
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-timing-driver-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
