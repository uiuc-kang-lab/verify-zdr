"""Check exact weighted same-row ballot charges against the original serial V2 driver."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARM = PROOF / "padded-v2-optional-ticket-arm/check.py"
APP = PROOF / "padded-v2-optional-ticket-application"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("compare_the_same_bit_twice", "stratum",
     "h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, true))",
     "h::point::<N, S>(pre, last, after, z, initial, fuel, u, j, true, false))"),
    ("omit_the_focused_strata_from_the_bound", "telescope",
     "+ w::integrate(h::laws(pre), |u: w::Rows| masses(pre.len(), after, u))", "+ 0nat"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    receipt = APP / "evidence.json"
    parent = json.loads(receipt.read_bytes())
    if parent["toolchain"] != identity or parent["exports_sha256"] != exports:
        raise ValueError("wrong qualified verifier or exports for the original application")
    for name, digest in parent["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")
    for source in (receipt, HERE / "check.py", HERE / "ballots.rs", HERE / "ballot_application.rs"):
        pins[str(source.relative_to(ROOT))] = sha(source)
    authenticate()
    modules = (APP / "optional_application.rs", HERE / "ballot_application.rs", HERE / "ballots.rs")
    with lib.open("a") as stream:
        for source in modules:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            if source.name != "ballots.rs":
                name = source.stem
                stream.write(f'#[path="{source.name}"] pub mod {name};\n')
    with lib.with_name("hybrid.rs").open("a") as stream:
        stream.write('\n#[path="ballots.rs"] pub mod ballots;\n')
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", focus, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*flags, "--verify-only-module", "hybrid::ballots", "--verify-function", method, lib],
                       work, lib.with_name("ballots.rs"), name, method, old, new)
                for name, method, old, new in CONTROLS]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 1,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-same-row-ballot-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
