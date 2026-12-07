"""Check indexed terminal admissibility in the original packet experiment."""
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
PACKET = PROOF / "padded-v2-all-policy-packet-coverage/packet_coverage.rs"
INDEXED = PROOF / "padded-v2-policy-selected-terminal-source/selected_source.rs"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "indexed_terminal.rs"
CONTROLS = (
    ("freeze_the_old_lookup_before_forcing_the_action", "scoped_receipt_is_admissible",
     "        let scoped = indexed::selected(forced,end);\n        let plan =",
     "        let scoped = indexed::selected(p,end);\n        let plan ="),
    ("ignore_original_claimed_row_membership", "original_row_covered",
     "        &&& claimed(row) && host::lawful", "        &&& host::lawful"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    strict = ["--no-cheating", "--compile"]
    for source in (APP, PACKET, INDEXED):
        receipt = source.with_name("evidence.json")
        parent = json.loads(receipt.read_bytes())
        if (parent["toolchain"] != identity or parent["exports_sha256"] != exports
                or parent["strict_flags"] != strict):
            raise ValueError(f"wrong strict verifier or exports for {source.parent.name}")
        for name, digest in parent["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", SOURCE, ARM, RANK, REJECT):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    with lib.open("a") as stream:
        for source in (APP, PACKET, INDEXED, SOURCE):
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            stream.write(f"pub mod {source.stem};\n")
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-20000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*partial, "--verify-function", method, lib],
                       work, lib.with_name(SOURCE.name), name, method, old, new)
                for name, method, old, new in CONTROLS]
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-indexed-terminal-coverage-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
