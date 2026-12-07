"""Verify the enrolled descriptor read through delivery into the fixed serial controller."""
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
    "padded-v2-serial-route": "61077d1d3d38e302b5790f6033897e6e25af14c43b2f95b1573eef50587ad1a0",
    "padded-v2-enrolled-reader": "f668ec68ff94cff640cd968875db30687406c63fe108d4f754f0534dd44ac8cb",
}
STRICT = ["--no-cheating", "--compile"]
MODULE = "enrolled_controller"
SOURCE = HERE / "delivery.rs"
MODULES = {
    "controller": PROOF / "padded-v2-streaming-prompt-controller/controller.rs",
    "serial_dispatch": PROOF / "padded-v2-serial-dispatch-cost/dispatch.rs",
    "response_choice": PROOF / "padded-v2-public-response-choice/response_choice.rs",
    "serial_controller": PROOF / "padded-v2-serial-public-controller/serial_controller.rs",
    "public_history": PROOF / "padded-v2-public-history-cost/public_history.rs",
    "serial_work": PROOF / "padded-v2-serial-controller-work/work.rs",
    "host_consult": PROOF / "padded-v2-serial-host-consult/consult.rs",
    "reserved_history": PROOF / "padded-v2-reserved-public-history/reserved.rs",
    "reserved_serial_controller": PROOF / "padded-v2-reserved-serial-controller/integrated.rs",
    "streaming_ingress": PROOF / "padded-v2-streaming-prompt-controller/ingress.rs",
    "wire": PROOF / "padded-v2-prompt-wire-gate/wire.rs",
    "wire_gate": PROOF / "padded-v2-prompt-wire-gate/wire_gate.rs",
    "wire_identity": PROOF / "padded-v2-prompt-wire-gate/wire_identity.rs",
    "notice_count": PROOF / "padded-v2-enrolled-notice-count/notice.rs",
    "enrolled_reader": PROOF / "padded-v2-enrolled-reader/read.rs",
    "serial_route": PROOF / "padded-v2-serial-route/route.rs",
    MODULE: SOURCE,
}
CONTROLS = (
    ("poll", "read_from_a_foreign_enrollment", "if address!=self.address", "if false"),
    ("poll", "retain_the_reader_after_retirement", "self.open=matches!(status,reader::PollStatus::Open);", "self.open=true;"),
    ("permits", "advance_after_a_fatal_read", "address==self.address && !self.aborted", "address==self.address"),
    ("poll", "deliver_the_opposite_prompt_bit", "seat.notice::<G>(n,", "seat.notice::<G>(gate::Notice{session:0,accepted:!n.accepted},"),
)


def check(work, boundary, roster, focus, compiled_library=None):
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
    route = runpy.run_path(str(PROOF / "padded-v2-serial-route/check.py"))
    with lib.open("a") as out:
        for name, source in MODULES.items():
            destination = lib.with_name(name + ".rs")
            if name == "serial_work":
                code = source.read_text()
                for lemma in ("raw_reconcile", "notice_raw", "selection_raw"):
                    anchor = f"\nproof fn {lemma}("
                    if code.count(anchor) != 1:
                        raise ValueError(f"changed original private reconciliation lemma: {lemma}")
                    code = code.replace(anchor, f"\npub proof fn {lemma}(")
                destination.write_text(code)
            elif name == "notice_count":
                destination.write_text(runpy.run_path(str(PROOF / "padded-v2-enrolled-reader/check.py"))["staged_notice"]())
            elif name == "serial_controller":
                destination.write_text(route["seat_accessor"](source.read_text()))
            elif name == "reserved_serial_controller":
                code = route["ready_router"](source.read_text())
                anchor = "ensures retained==(!old(self).seen() && n.session==0),"
                if code.count(anchor) != 1:
                    raise ValueError("original controller notice contract changed")
                destination.write_text(code.replace(anchor, anchor + """
            final(self).own_cache()==old(self).own_cache(),
            retained ==> final(self).slots()[0]==gate::Gate::Ready(n.accepted),"""))
            else:
                shutil.copyfile(source, destination)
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
    output = [] if compiled_library is None else ["-o", str(compiled_library.resolve())]
    count = verifier.strict([*flags, *STRICT, *output, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    parser.add_argument("--compiled-library", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-enrolled-controller-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.compiled_library)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
