"""Stage and focus-check the weighted optional-ticket arm attachment."""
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
SILENT = PROOF / "padded-v2-silent-stop-law"
GAP = PROOF / "padded-bounded-packet-rate-gap"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PROOF_SOURCE = HERE / "optional_arm.rs"
CONTROLS = (
    ("erase_original_uncovered_weight", "attached",
     "* f::expectation(rows, |x: X| if licensed(x) { 0nat } else { 1nat })", "* 0nat"),
    ("omit_exterior_charge", "compare_row",
     "retained: (n - loss) as nat,", "retained: n,"),
)


def stage(work, boundary, roster):
    rank = runpy.run_path(str(RANK))
    upstream = runpy.run_path(str(SILENT / "check.py"))
    verifier = rank["load"]("weighted_optional_arm", rank["BOUNDARY_CHECK"])
    native = rank["load"]("weighted_optional_arm_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    for parent in (SILENT, GAP):
        receipt = parent / "evidence.json"
        previous = json.loads(receipt.read_bytes())
        if previous["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {parent.name}")
        for name, digest in previous["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        if parent == SILENT:
            exports = previous["exports_sha256"]
    for path in (HERE / "check.py", PROOF_SOURCE):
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
    with native.checkout_reads() as reads:
        lib, parents = runpy.run_path(str(STAGE))["stage"](work, native)
    predecessors = (
        ("AUX", "auxiliary"), ("SCORED", "scored"), ("FEED", "feed"),
        ("HELD", "held"), ("SESSION", "session"), ("TYPED", "typed_application"),
        ("SESSION_APP", "session_application"), ("ROWS", "rows"), ("NATIVE", "successor"),
        ("INVOCATION", "invocation"), ("SCORER", "native_scored"), ("TIMED", "timed_return"),
        ("REPOLL", "repoll"), ("TIMING", "timing_session"), ("SERIAL", "serial"),
        ("SERIAL_TIMING", "serial_timing"), ("DIRECT", "direct_receive"),
        ("TERMINAL", "prepending_terminal"),
    )
    modules = tuple(upstream[key] / (stem + ".rs") for key, stem in predecessors)
    modules += (SILENT / "silent_stop.rs", GAP / "gap.rs")
    if not lib.with_name("supported.rs").is_file():
        modules = (upstream["SUPPORTED"] / "supported.rs", *modules)
    for path in {*parents, *reads, *modules, PROOF_SOURCE, STAGE, RANK, REJECT, SILENT / "check.py"}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged proof input: {path}")
    for source in (*modules, PROOF_SOURCE):
        dest = lib.with_name(source.name)
        if source.parent == GAP:
            upstream_gap = source.read_text()
            old = "composition as combined"
            if upstream_gap.count(old) != 1:
                raise ValueError("changed standalone packet gap import")
            dest.write_text(upstream_gap.replace(old, "host_composition as combined"))
        else:
            shutil.copyfile(source, dest)
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)
        out.write("pub use raw_application::optional_arm;\n")
    with lib.with_name("raw_application.rs").open("a") as out:
        out.write('\n#[path="optional_arm.rs"] pub mod optional_arm;\n')
    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "1"
    return lib, flags, pins, exports, identity, verifier, authenticate


def controls(work, lib, flags, verifier):
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    partial = [*flags, "--verify-only-module", "raw_application::optional_arm"]
    return [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, lib.with_name(PROOF_SOURCE.name), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-optional-ticket-arm-") as temp:
        work = Path(temp)
        lib, flags, _, _, _, verifier, authenticate = stage(work, args.boundary.resolve(), args.roster.resolve())
        if args.controls:
            print(json.dumps(controls(work, lib, flags, verifier), sort_keys=True, indent=2))
        else:
            code, output = verifier.run([*flags, "--verify-only-module", "raw_application::optional_arm", lib], work)
            if code:
                raise ValueError(output[-20000:])
            print(output.strip())
        authenticate()
