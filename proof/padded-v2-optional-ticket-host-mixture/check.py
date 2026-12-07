"""Verify the optional-ticket serial V2 bound in the original host mixture."""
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
MIX_RECEIPT = PROOF / "padded-v2-serial-terminal-host-mixture/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("discard_the_original_host_tape", "preserves_tape",
     "let native = scored::Setup { tape, ..p.native };", "let native = p.native;"),
    ("permit_a_crossed_attachment_tape", "keeps_original_attachment_tape",
     "==> (side.cuts.map)(rows[i].0).2 == tape", "==> true"),
)


def check(work, boundary, roster, focus=False):
    predecessor = runpy.run_path(str(ARM))
    lib, flags, pins, exports, identity, verifier, authenticate = predecessor["stage"](work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    mix = json.loads(MIX_RECEIPT.read_bytes())
    if mix["toolchain"] != identity or mix["exports_sha256"] != exports:
        raise ValueError("optional and mixture proof graphs disagree on verifier inputs")
    name = str(MIX.relative_to(ROOT))
    if pins.setdefault(name, mix["inputs_sha256"][name]) != mix["inputs_sha256"][name]:
        raise ValueError("changed original host-mixture input")
    article = HERE / "optional_host_mixture.rs"
    for path in (HERE / "check.py", APP, article, MIX_RECEIPT):
        name, digest = str(path.relative_to(ROOT)), sha(path)
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting staged optional mixture input: {name}")
    authenticate()
    with lib.open("a") as stream:
        for source in (APP, MIX, article):
            staged = lib.with_name(source.name)
            if staged.exists():
                raise ValueError(f"duplicate staged optional mixture module: {source.name}")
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-optional-ticket-host-mixture-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
