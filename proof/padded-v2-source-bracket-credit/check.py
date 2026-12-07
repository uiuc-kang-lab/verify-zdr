"""Replay source-qualified brackets against the original optional V2 application."""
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
UNIFORM = PROOF / "padded-v2-optional-ticket-uniform"
AGREEMENT = PROOF / "padded-reply-bracket-agreement"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
ARTICLE = HERE / "source_bracket.rs"
CONTROLS = (
    ("trust_uncertain_matching_ticket", "uncertain_matching_ticket_charges_all",
     "if qualified_claim(a, x, map, policy, left, right, c) { c }", "if true { c }"),
    ("treat_entry_as_a_committed_return_deadline", "pending_entry_alone_is_uncertain",
     "None => None,", "None => Some(o.entry),"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    for parent in (UNIFORM, AGREEMENT):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity or data.get("exports_sha256", exports) != exports:
            raise ValueError(f"wrong qualified inputs for {parent.name}")
        for name, digest in data["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting predecessor source pin: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for source in (HERE / "check.py", ARTICLE):
        pins[str(source.relative_to(ROOT))] = sha(source)
    authenticate()
    upper = runpy.run_path(str(UNIFORM / "check.py"))
    sources = (upper["APP"], upper["MIX"], upper["OPT"] / "optional_host_mixture.rs",
               upper["PAIR"] / "pair_credit.rs", UNIFORM / "uniform.rs",
               AGREEMENT / "agreement.rs", ARTICLE)
    with lib.open("a") as stream:
        for source in sources:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged proof module: {source.name}")
            shutil.copyfile(source, dest)
            stream.write(f"pub mod {source.stem};\n")
    partial = [*flags, "--verify-only-module", ARTICLE.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib], work, lib.with_name(ARTICLE.name),
               name, target, old, new)
        for name, target, old, new in CONTROLS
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-source-bracket-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
