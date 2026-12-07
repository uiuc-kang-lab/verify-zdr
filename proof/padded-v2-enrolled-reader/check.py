"""Verify one nonblocking read outcome at the enrolled V2 prompt gate."""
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
COMMON = PROOF / "padded-v2-prompt-wire-gate/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENTS = {"padded-v2-enrolled-notice-count": ("694e67a906dd7b2154774658c19f41be19e74cd0d54010e9feb8a3aaff492d1c", "verified_joined_graph")}
STRICT = ["--no-cheating", "--compile"]
MODULE = "enrolled_reader"
SOURCE = HERE / "read.rs"
NOTICE = PROOF / "padded-v2-enrolled-notice-count/notice.rs"
MODULES = {"notice_count": NOTICE, MODULE: SOURCE}
CONTROLS = (
    ("apply", "retire_on_interrupted_or_pending_read", "Poll::Wait => (PollStatus::Open,None)", "Poll::Wait => (PollStatus::Closed,None)"),
    ("apply", "accept_a_partial_eof", "if partial { PollStatus::Invalid }", "if partial { PollStatus::Closed }"),
    ("apply", "omit_the_reached_data", "notice_count::feed(stream,bytes)", "notice_count::feed(stream,&[])"),
    ("apply", "ignore_last_read_size", "READ_LIMIT as nat+room(s)", "1nat+room(s)"),
)


def staged_notice():
    source = NOTICE.read_text()
    anchor = "        out.0==final(stream).current(),"
    if source.count(anchor) != 1:
        raise ValueError("original notice feed contract changed")
    return source.replace(anchor, anchor + """
        final(stream).input()==if old(stream).live() {old(stream).input()+bytes@} else {old(stream).input()},
        final(stream).live()==(old(stream).live() && !(out.0 is Stopped)),
        final(stream).slots()==if old(stream).live() {
            crate::wire_gate::receive_slots(old(stream).slots(),old(stream).parsed(),out.0)
        } else { old(stream).slots() },""")


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("wire_count_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("wire_count_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    pins = {}
    exports = None

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting verified input: {name}")

    for folder, (digest, count_field) in PARENTS.items():
        receipt = PROOF / folder / "evidence.json"
        if sha(receipt) != digest:
            raise ValueError(f"changed verified predecessor receipt: {folder}")
        previous = json.loads(receipt.read_bytes())
        if (previous["strict_flags"] != STRICT or previous[count_field] <= 0
                or previous["toolchain"] != toolchain):
            raise ValueError(f"unexpected predecessor toolchain: {folder}")
        if "exports_sha256" in previous:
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
        lib, staged, _ = runpy.run_path(str(COMMON))["stage"](work, native)
    for path in {COMMON, RANK, REJECT, *MODULES.values(), *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    target = lib.with_name(MODULE + ".rs")
    with lib.open("a") as out:
        for name, source in MODULES.items():
            shutil.copyfile(source, lib.with_name(name + ".rs"))
            out.write(f"pub mod {name};\n")
    lib.with_name("notice_count.rs").write_text(staged_notice())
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-enrolled-reader-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
