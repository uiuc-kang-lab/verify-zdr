"""Verify scheduler and outside work for the direct-return V2 tester."""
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
DIRECT = PROOF / "padded-v2-serial-direct-application"
SINGLETON = PROOF / "padded-v2-serial-singleton-cost"
WORK = PROOF / "padded-interleaved-primitive-work"
PARTIAL = PROOF / "padded-partial-packet-realization"
GAP = PROOF / "padded-bounded-packet-rate-gap"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("omit_the_receive_for_an_intercepted_reply", "intercepted_reply_counts",
     "=>\n            1 + receives(x, h, true, z, m::publish(z, state, x.focus, direction, frame), remaining),",
     "=>\n            receives(x, h, true, z, m::publish(z, state, x.focus, direction, frame), remaining),"),
    ("meter_the_wrong_machine_fuel", "frozen_experiment",
     "(p, boundary, source, roster, body, epoch, address, fuel)\n}",
     "(p, boundary, source, roster, body, epoch, address, fuel + 1)\n}"),
)



def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("v2_serial_direct_tester_work", rank["BOUNDARY_CHECK"])
    native = rank["load"]("v2_serial_direct_tester_work_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipts = [directory / "evidence.json" for directory in (DIRECT, SINGLETON)]
    pins = {}
    exports = None
    for receipt in receipts:
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {receipt.parent.name}")
        if "exports_sha256" in data:
            if exports is not None and exports != data["exports_sha256"]:
                raise ValueError("different qualified imports in the serial graph")
            exports = data["exports_sha256"]
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting qualified input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", HERE / "direct_work.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    proof = PARTIAL / "partial.rs"
    serial_check = DIRECT / "check.py"
    inputs = runpy.run_path(str(serial_check))["MODULES"]
    sources = [(PROOF / name, Path(name).stem) for name in inputs]
    sources.extend((
        (PROOF / "padded-interleaved-roster/work.rs", "tester_work"),
        (WORK / "scans.rs", "scans"),
        (WORK / "setup.rs", "worker_setup"),
        (SINGLETON / "singleton_cost.rs", "singleton_cost"),
        (HERE / "direct_work.rs", "direct_work"),
    ))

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
    for path in {*parents, *reads, STAGE, RANK, REJECT, proof, serial_check, *(path for path, _ in sources)}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged proof input: {path}")
    shutil.copyfile(proof, lib.with_name(proof.name))
    with lib.with_name("raw_application.rs").open("a") as out:
        out.write('\n#[path="partial.rs"] pub mod partial;\n')
    with lib.open("a") as out:
        for source, module in sources:
            dest = lib.with_name(module + ".rs")
            if dest.exists():
                raise ValueError(f"duplicate proof module: {source.name}")
            if source.parent == GAP:
                text = source.read_text()
                old = "composition as combined"
                if text.count(old) != 1:
                    raise ValueError("unexpected standalone packet gap module import")
                dest.write_text(text.replace(old, "host_composition as combined"))
            elif module == "scans":
                text = source.read_text()
                old = "use crate::{machine::*,tester,work};"
                if text.count(old) != 1:
                    raise ValueError("unexpected packet work module import")
                dest.write_text(text.replace(old, "use crate::{machine::*,tester,tester_work as work};"))
            else:
                shutil.copyfile(source, dest)
            out.write(f"pub mod {module};\n")

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "1"
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", "direct_work", lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*flags, "--verify-only-module", "direct_work", "--verify-function", target, lib],
               work, lib.with_name("direct_work.rs"), label, target, old, new)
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-direct-tester-work-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
