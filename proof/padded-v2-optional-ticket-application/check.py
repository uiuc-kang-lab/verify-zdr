"""Verify both weighted optional arms and the actual terminal packet fee."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARM_CHECK = PROOF / "padded-v2-optional-ticket-arm/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROL = (
    "treat_an_unresolved_actual_terminal_cut_as_covered", "unresolved_is_uncovered",
    "&&& forall|n: nat| n <= game.fuel ==> {", "&&& forall|n: nat| false ==> {",
)


def check(work, boundary, roster, focus=False):
    predecessor = runpy.run_path(str(ARM_CHECK))
    lib, flags, pins, exports, identity, verifier, authenticate = predecessor["stage"](work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    article = HERE / "optional_application.rs"
    for path in (HERE / "check.py", ARM_CHECK, article):
        digest = sha(path)
        name = str(path.relative_to(ROOT))
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting staged application input: {name}")
    authenticate()
    staged = lib.with_name(article.name)
    shutil.copyfile(article, staged)
    with lib.open("a") as stream:
        stream.write("pub mod optional_application;\n")
    partial = [*flags, "--verify-only-module", "optional_application"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    rejected = list(predecessor["controls"](work, lib, flags, verifier))
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    label, target, old, new = CONTROL
    rejected.append(reject(verifier, [*partial, "--verify-function", target, lib], work, staged,
                           label, target, old, new))
    strict = ["--no-cheating", "--compile"]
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-optional-ticket-application-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
