"""Check the original singleton packet disagreement envelope."""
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
APP = PROOF / "padded-v2-optional-ticket-application/optional_application.rs"
BALLOTS = PROOF / "padded-v2-same-row-ballot-bound"
MODELED = PROOF / "padded-v2-modeled-ballot-source"
SYNC = PROOF / "padded-v2-synchronized-ballots"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
UNIFORM = PROOF / "padded-v2-uniform-singleton-middle"
ARTICLE = HERE / "policy_disagreement.rs"
CONTROLS = (
    ("omit_the_policy_indexed_row_premise", "row_unit",
     "    requires disagreement::<N,S,C,A,H,E>(game,worker,j) > 0 ==> charged(j),\n", ""),
    ("ignore_the_original_roster_multiplicity", "original_packet",
     "uniform::unresolved_mass(worker,resolved(charged))", "0nat"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    receipt = UNIFORM / "evidence.json"
    parent = json.loads(receipt.read_bytes())
    if parent["toolchain"] != identity or parent["exports_sha256"] != exports:
        raise ValueError("wrong qualified verifier or exports for the singleton middle")
    for name, digest in parent["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")
    for source in (receipt, HERE / "check.py", ARTICLE):
        pins[str(source.relative_to(ROOT))] = sha(source)
    authenticate()
    modules = (APP, BALLOTS / "ballot_application.rs", BALLOTS / "ballots.rs", MODELED / "modeled.rs",
               SYNC / "synchronized.rs", UNIFORM / "uniform_middle.rs", ARTICLE)
    with lib.open("a") as stream:
        for source in modules:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            if source.name != "ballots.rs":
                stream.write(f"pub mod {source.stem};\n")
    with lib.with_name("hybrid.rs").open("a") as stream:
        stream.write('\n#[path="ballots.rs"] pub mod ballots;\n')
    partial = [*flags, "--verify-only-module", ARTICLE.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*partial, "--verify-function", method, lib],
                       work, lib.with_name(ARTICLE.name), name, method, old, new)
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
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-policy-disagreement-envelope-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
