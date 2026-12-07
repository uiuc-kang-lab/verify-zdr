"""Verify the original-mass bound for partial packet realization."""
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
PREDECESSOR = PROOF / "padded-session-typed-application"
GAP = PROOF / "padded-bounded-packet-rate-gap"
TYPED = PROOF / "padded-generic-scored-application/typed_application.rs"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("raw_application::partial", "partial.rs", "discard_unresolved_roster_weight", "roster_gap",
     "if licensed(x) { 0nat } else { 1nat }",
     "0nat"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("partial_packet_realization", rank["BOUNDARY_CHECK"])
    native = rank["load"]("partial_packet_realization_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PREDECESSOR / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError(f"wrong qualified toolchain for {PREDECESSOR.name}")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    gap_receipt = GAP / "evidence.json"
    gap_data = json.loads(gap_receipt.read_bytes())
    if gap_data["toolchain"] != identity:
        raise ValueError("wrong qualified toolchain for the packet gap")
    for name, digest in gap_data["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")
    proof = HERE / "partial.rs"
    modules = (TYPED, GAP / "gap.rs", HERE / "partial_application.rs")
    for path in (receipt, gap_receipt, HERE / "check.py", proof, HERE / "partial_application.rs"):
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
    flags[flags.index("--num-threads") + 1] = "2"
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", "partial_application", lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*flags, "--verify-only-module", module, "--verify-function", target, lib],
               work, lib.with_name(source), label, target, old, new)
        for module, source, label, target, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *strict, lib], work)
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
    with tempfile.TemporaryDirectory(prefix="padded-partial-packet-realization-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
