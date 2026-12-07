"""Verify the uniform optional-ticket serial V2 bound and conservative compact pricing."""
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
MIX = PROOF / "padded-scored-host-tape-mixture/mixture.rs"
OPT = PROOF / "padded-v2-optional-ticket-host-mixture"
PAIR = PROOF / "padded-v2-optional-pair-credit"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("substitute_template_weights_for_the_original_tape_law", "keeps_original_weights",
     "tape: original.0, weight: original.1, ..conditional(original.0)",
     "tape: original.0, ..conditional(original.0)"),
    ("erase_the_uncovered_allowance_in_compact_pricing", "compact_budget_is_conservative",
     "packet, audit.uncovered_real, audit.uncovered_ideal)", "packet, 0nat, 0nat)"),
)


def check(work, boundary, roster, focus=False):
    predecessor = runpy.run_path(str(ARM))
    lib, flags, pins, exports, identity, verifier, authenticate = predecessor["stage"](work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    for parent in (OPT, PAIR):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity or data.get("exports_sha256", exports) != exports:
            raise ValueError(f"wrong verifier inputs for {parent.name}")
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting predecessor proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    article = HERE / "uniform.rs"
    for path in (HERE / "check.py", article):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    with lib.open("a") as stream:
        for source in (APP, MIX, OPT / "optional_host_mixture.rs", PAIR / "pair_credit.rs", article):
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged proof input: {source}")
            staged = lib.with_name(source.name)
            if staged.exists():
                raise ValueError(f"duplicate staged uniform proof module: {source.name}")
            shutil.copyfile(source, staged)
            stream.write(f"pub mod {source.stem};\n")
    partial = [*flags, "--verify-only-module", article.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib], work, lib.with_name(article.name),
               label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-optional-ticket-uniform-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
