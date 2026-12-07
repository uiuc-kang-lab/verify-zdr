"""Verify accumulated work for the actual serial controller and public journal."""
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
REQUEST = PROOF / "padded-causal-prompt-request/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENTS = {
    "padded-v2-serial-public-controller": "bac848efacd688e9ca72a2c99eb9c890c623c264313885ab10a6a15966aa8fca",
    "padded-v2-public-history-cost": "bb9744144e69c078a8ac474644f68b8266fbccfaac555e58cea0f4fcb58bf783",
}
STRICT = ["--no-cheating", "--compile"]
MODULE = "serial_work"
SOURCE = HERE / "work.rs"
MODULES = {
    "controller": PROOF / "padded-v2-streaming-prompt-controller/controller.rs",
    "serial_dispatch": PROOF / "padded-v2-serial-dispatch-cost/dispatch.rs",
    "response_choice": PROOF / "padded-v2-public-response-choice/response_choice.rs",
    "serial_controller": PROOF / "padded-v2-serial-public-controller/serial_controller.rs",
    "public_history": PROOF / "padded-v2-public-history-cost/public_history.rs",
    MODULE: SOURCE,
}
CONTROLS = (
    ("record_cut", "omit_original_dispatch_work", "self.cuts+=1;", "self.cuts+=0;"),
    ("flags", "omit_positive_send_attempt_work",
     "dispatch::Decision::Send { enabled:true,.. } => true", "dispatch::Decision::Send { enabled:true,.. } => false"),
    ("raw_reconcile", "discard_original_raw_row",
     "prior.push(history::Row::Seen(history::Public::Original(public::row(after.last()))))", "prior"),
)


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("response_choice_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("response_choice_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    pins = {}
    exports = None

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting verified input: {name}")

    for folder, digest in PARENTS.items():
        receipt = PROOF / folder / "evidence.json"
        if sha(receipt) != digest:
            raise ValueError(f"changed verified predecessor receipt: {folder}")
        previous = json.loads(receipt.read_bytes())
        if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
            raise ValueError(f"unexpected predecessor toolchain: {folder}")
        if exports is None:
            exports = previous["exports_sha256"]
        elif exports != previous["exports_sha256"]:
            raise ValueError("predecessors used different exports")
        for name, hash_value in previous["inputs_sha256"].items():
            pin(name, hash_value)
        pin(str(receipt.relative_to(ROOT)), digest)
    for path in (HERE / "check.py", SOURCE):
        pin(str(path.relative_to(ROOT)), sha(path))

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof dependency: {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed proof export: {name}")

    authenticate()
    with native.checkout_reads() as reads:
        lib, staged = runpy.run_path(str(REQUEST))["stage"](work, native)
    for path in {REQUEST, RANK, REJECT, *MODULES.values(), *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    target = lib.with_name(MODULE + ".rs")
    with lib.open("a") as out:
        for name, source in MODULES.items():
            shutil.copyfile(source, lib.with_name(name + ".rs"))
            out.write(f"pub mod {name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", MODULE,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", MODULE, "--verify-function", function, lib],
               work, target, label, function, old, new)
        for function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-controller-work-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
