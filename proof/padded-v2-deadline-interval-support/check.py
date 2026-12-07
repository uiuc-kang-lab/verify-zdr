"""Replay integer interval support for concrete original optional-ticket deadlines."""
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
ACTIONS = PROOF / "padded-v2-optional-action-minimum"
HOST = PROOF / "padded-common-host-envelope/envelope.rs"
PAIR = PROOF / "padded-v2-optional-pair-credit/pair_credit.rs"
SILENT = PROOF / "padded-v2-silent-stop-law/silent_stop.rs"
AGREEMENT = PROOF / "padded-reply-bracket-agreement/agreement.rs"
BRACKET = PROOF / "padded-v2-source-bracket-credit"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "interval.rs"
CONTROLS = (
    ("lose_the_right_side_of_a_deadline_partition", "partition_covers",
     "covers(bands.skip(1), band.upper, end)", "true"),
    ("ignore_an_internal_earliest_return_boundary", "permitted_in_band",
     "&&& !inside(band, window.earliest)", "&&& true"),
    ("grant_credit_when_no_deadline_band_matches", "lookup_falls_back_to_zero",
     "if bands.len() == 0 || found.is_none() {\n        0", "if bands.len() == 0 || found.is_none() {\n        1"),
)


def excerpt(path, start, end):
    source = path.read_text()
    first = source.index(start)
    return source[first:source.index(end, first + len(start))]


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("deadline_interval_support", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    modules = [PROOF / "response-token-budget" / (name + ".rs")
               for name in ("adaptive_law", "horizon", "tape_law", "ticket_pairing", "paired_law")]
    modules.extend((HOST, PAIR, ACTIONS / "action_minimum.rs", SOURCE))
    source_bracket = BRACKET / "source_bracket.rs"
    parts = (
        ("silent_stop", SILENT, "pub type Table<", "#[verifier::reject_recursive_types(S)]",
         "use crate::{adaptive_law as law, envelope as host};"),
        ("agreement", AGREEMENT, "pub struct Window", "// These four cases",
         "use crate::envelope as env;"),
        ("source_bracket", source_bracket, "pub open spec fn definite", "pub type Reply<",
         "use crate::{agreement, envelope as host};"),
    )
    needed = {str(path.relative_to(ROOT)) for path in (*modules[:-1], *(row[1] for row in parts))}
    pins = {}
    for parent in (ACTIONS, BRACKET):
        receipt = parent / "evidence.json"
        parent_result = json.loads(receipt.read_bytes())
        if parent_result["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {parent.name}")
        for name, digest in parent_result["inputs_sha256"].items():
            if name in needed and pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting original source pin: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    if not needed.issubset(pins):
        raise ValueError(f"missing source pins: {sorted(needed - pins.keys())}")
    for path in (HERE / "check.py", SOURCE, RANK, REJECT):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed original input: {name}")

    authenticate()
    for path in modules:
        shutil.copyfile(path, work / path.name)
    for name, path, start, end, imports in parts:
        (work / (name + ".rs")).write_text(
            imports + "\nuse vstd::prelude::*;\nverus! {\n" + excerpt(path, start, end) + "}\n")
    lib = work / "lib.rs"
    names = [path.stem for path in modules] + [name for name, _, _, _, _ in parts]
    lib.write_text("".join(f"pub mod {name};\n" for name in names))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(driver, [*partial, "--verify-function", target, lib],
               work, lib.with_name(SOURCE.name), name, target, before, after)
        for name, target, before, after in CONTROLS
    ]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict, "article_threads": 1,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-deadline-interval-support-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
