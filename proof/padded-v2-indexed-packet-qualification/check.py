"""Verify indexed optional-ticket cuts on the original weighted packet arms."""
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
ALL_APP = PROOF / "padded-v2-all-policy-optional-application/check.py"
PACKET = PROOF / "padded-v2-all-policy-packet-coverage"
SELECTED = PROOF / "padded-v2-policy-selected-terminal-source/selected_source.rs"
ADMISSIBLE = PROOF / "padded-v2-indexed-terminal-coverage/indexed_terminal.rs"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CUTS = HERE / "indexed_cuts.rs"
JOIN = HERE / "indexed_covered_arm.rs"
CONTROLS = (
    ("use_the_unforced_outer_policy_to_lookup_the_fixed_cut", "host_stop_cut",
     "        let source = indexed::selected(stop,end);",
     "        let source = indexed::selected(p,end);"),
    ("treat_an_observable_terminal_receipt_as_silent", "fresh_silent_cut",
     "    requires game.test == p.test, receipt.disclosure is Silent, depth > 0,",
     "    requires game.test == p.test, receipt.disclosure is Observable, depth > 0,"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    strict = ["--no-cheating", "--compile"]
    receipts = [PACKET / "evidence.json", SELECTED.with_name("evidence.json")]
    indexed_receipt = ADMISSIBLE.with_name("evidence.json")
    if indexed_receipt.is_file() or not focus:
        receipts.append(indexed_receipt)
    for receipt in receipts:
        parent = json.loads(receipt.read_bytes())
        if (parent["toolchain"] != identity or parent["exports_sha256"] != exports
                or parent["strict_flags"] != strict):
            raise ValueError(f"wrong strict verifier or exports for {receipt.parent.name}")
        for name, digest in parent["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    pending = (ADMISSIBLE,) if indexed_receipt not in receipts else ()
    for source in (HERE / "check.py", CUTS, JOIN, *pending):
        pins[str(source.relative_to(ROOT))] = sha(source)
    authenticate()
    parent = runpy.run_path(str(ALL_APP))
    modules = (*(parent[name] for name in ("APP", "MIX", "OPT", "PAIR", "ACTIONS", "UNIFORM")),
               parent["SELECTED"] / "soundness.rs", parent["ALL_POLICY"] / "all_policy.rs",
               parent["SOURCE"], *(PACKET / name for name in ("packet_coverage.rs", "policy_cuts.rs", "covered_arm.rs")),
               SELECTED, ADMISSIBLE, CUTS, JOIN)
    with lib.open("a") as stream:
        for source in modules:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            stream.write(f"pub mod {source.stem};\n")
    if focus:
        results = []
        for source in (CUTS, JOIN):
            code, output = verifier.run([*flags, "--verify-only-module", source.stem, lib], work)
            if code:
                raise ValueError(output[-20000:])
            results.append(output.strip())
        authenticate()
        return "\n".join(results)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*flags, "--verify-only-module", CUTS.stem, "--verify-function", method, lib],
                       work, lib.with_name(CUTS.name), name, method, old, new)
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-indexed-packet-qualification-") as temp:
        result = check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
