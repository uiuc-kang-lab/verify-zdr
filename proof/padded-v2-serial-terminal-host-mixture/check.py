"""Verify early-terminal serial application coverage over the original host tapes."""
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
PARTIAL = PROOF / "padded-partial-packet-realization"
GAP = PROOF / "padded-bounded-packet-rate-gap"
APPLICATION = PROOF / "padded-v2-serial-direct-host-mixture"
DRIVER = PROOF / "padded-v2-serial-terminal-application"
MODULES = (
    "padded-auxiliary-packet-cuts/auxiliary.rs",
    "padded-auxiliary-scored-driver/scored.rs",
    "padded-typed-raw-choice/feed.rs",
    "padded-held-scored-observations/held.rs",
    "padded-session-typed-driver/session.rs",
    "padded-generic-scored-application/typed_application.rs",
    "padded-session-typed-application/session_application.rs",
    "padded-native-typed-stop-rows/rows.rs",
    "padded-native-stop-successor/successor.rs",
    "padded-native-pending-invocation/invocation.rs",
    "padded-native-pending-scored/native_scored.rs",
    "padded-native-scored-timed-return/timed_return.rs",
    "padded-native-pending-repoll/repoll.rs",
    "padded-native-timing-aware-session/timing_session.rs",
    "padded-bounded-packet-rate-gap/gap.rs",
    "padded-partial-packet-realization/partial_application.rs",
    "padded-timing-aware-application/timing_application.rs",
    "padded-scored-host-tape-mixture/mixture.rs",
    "padded-timing-aware-host-mixture/host_mixture.rs",
    "padded-v2-serial-schedule/serial.rs",
    "padded-v2-serial-timing-driver/serial_timing.rs",
    "padded-v2-serial-application/serial_application.rs",
    "padded-v2-serial-host-mixture/serial_host_mixture.rs",
    "padded-v2-serial-direct-receive/direct_receive.rs",
    "padded-v2-serial-direct-application/direct_application.rs",
    "padded-v2-serial-direct-host-mixture/direct_host_mixture.rs",
    "padded-v2-serial-prepending-terminal/prepending_terminal.rs",
    "padded-v2-serial-terminal-application/terminal_application.rs",
    "padded-v2-serial-terminal-host-mixture/terminal_host_mixture.rs",
)
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("discard_the_original_host_tape", "fixed_enrollment",
     "    let fixed = on_tape(p, tape);\n    app::experiment",
     "    let fixed = p;\n    app::experiment"),
    ("skip_terminal_coverage_for_a_conditioned_attachment", "uses_terminal_coverage",
     "covered: app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, side.covered, bit),",
     "covered: side.covered,"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("terminal_host_mixture", rank["BOUNDARY_CHECK"])
    native = rank["load"]("terminal_host_mixture_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    exports = None
    for parent in (APPLICATION, DRIVER):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {parent.name}")
        if "exports_sha256" in data:
            if exports is not None and data["exports_sha256"] != exports:
                raise ValueError("predecessor receipts disagree on warm exports")
            exports = data["exports_sha256"]
        for path, digest in data["inputs_sha256"].items():
            if pins.setdefault(path, digest) != digest:
                raise ValueError(f"conflicting proof input: {path}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", HERE / "terminal_host_mixture.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    proof = PARTIAL / "partial.rs"
    modules = [PROOF / name for name in MODULES]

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
    for path in {*parents, *reads, STAGE, RANK, REJECT, proof, *modules}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged proof input: {path}")
    shutil.copyfile(proof, lib.with_name(proof.name))
    with lib.with_name("raw_application.rs").open("a") as out:
        out.write('\n#[path="partial.rs"] pub mod partial;\n')
    with lib.open("a") as out:
        for source in modules:
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate proof module: {source.name}")
            if source.parent == GAP:
                text = source.read_text()
                old = "composition as combined"
                if text.count(old) != 1:
                    raise ValueError("unexpected standalone packet gap module import")
                dest.write_text(text.replace(old, "host_composition as combined"))
            else:
                shutil.copyfile(source, dest)
            out.write(f"pub mod {source.stem};\n")

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "1"
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", "terminal_host_mixture", lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*flags, "--verify-only-module", "terminal_host_mixture", "--verify-function", target, lib],
               work, lib.with_name("terminal_host_mixture.rs"), label, target, old, new)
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-terminal-host-mixture-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
