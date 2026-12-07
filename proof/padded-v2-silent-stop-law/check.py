"""Verify the optional-ticket law for qualified V2 silent stops."""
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
SERIAL_TIMING = PROOF / "padded-v2-serial-timing-driver"
DIRECT = PROOF / "padded-v2-serial-direct-receive"
TERMINAL = PROOF / "padded-v2-serial-prepending-terminal"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("forget_the_silent_stop_source_license", "absent_ticket_is_a_licensed_stop",
     "&&& (guide.licensed_stop)(model, history, a, t.0)", "&&& true"),
    ("invent_a_reply_for_an_absent_ticket", "world_keeps_reply_or_absence",
     "None => None,\n            }))", "None => Some(host::Round { action, reply: arbitrary::<host::Reply<H, E>>() }),\n            }))"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("silent_stop", rank["BOUNDARY_CHECK"])
    native = rank["load"]("serial_silent_stop_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = TERMINAL / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the silent-stop law requires its qualified predecessor toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (HERE / "check.py", HERE / "silent_stop.rs", receipt):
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
        TIMING / "timing_session.rs", SERIAL / "serial.rs", SERIAL_TIMING / "serial_timing.rs",
        DIRECT / "direct_receive.rs", TERMINAL / "prepending_terminal.rs", HERE / "silent_stop.rs",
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
    partial = [*flags, "--verify-only-module", "silent_stop"]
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
               work, lib.with_name("silent_stop.rs"), label, target, old, new)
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-silent-stop-law-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
