"""Strictly replay the audited action minimum against the original host policy."""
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
HOST = PROOF / "padded-common-host-envelope"
PAIR = PROOF / "padded-v2-optional-pair-credit"
SILENT = PROOF / "padded-v2-silent-stop-law"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "action_minimum.rs"
CONTROLS = (
    ("take_credit_for_an_omitted_allowed_action", "selected_survival",
     "AuthorityScope::AllActions => covers(entries, allowed, host::host_view(h)),",
     "AuthorityScope::AllActions => true,"),
    ("substitute_an_independently_selected_action", "selected_survival",
     "&&& picked == host::host_action(policy, tape, h)", "&&& true"),
    ("credit_a_scope_without_authority", "uncovered_scope_has_zero_reserve",
     "None => 0,\n        }\n    }\n}", "None => 1,\n        }\n    }\n}"),
    ("carry_a_child_at_the_prior_history", "selected_survival",
     "h.push(c.row), width, (depth - 1) as nat)", "h, width, (depth - 1) as nat)"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("optional_action_minimum", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    sha = rank["sha"]
    modules = [PROOF / "response-token-budget" / (stem + ".rs")
               for stem in ("adaptive_law", "horizon", "paired_law", "tape_law", "ticket_pairing")]
    modules += [HOST / "envelope.rs", PAIR / "pair_credit.rs"]
    original_world = SILENT / "silent_stop.rs"
    reviewed_sources = {str(path.relative_to(ROOT)) for path in (*modules, original_world)}
    pins = {}
    for directory in (HOST, PAIR, SILENT):
        receipt = directory / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != toolkit:
            raise ValueError(f"wrong qualified toolchain for {directory.name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        for name, digest in data["inputs_sha256"].items():
            if name in reviewed_sources and pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input: {name}")
    if not reviewed_sources.issubset(pins):
        raise ValueError("missing original staged source pin")
    for path in (RANK, REJECT, SOURCE, HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    staged_world = work / "silent_stop.rs"
    original = original_world.read_text()
    start = "pub type Table<"
    end = "#[verifier::reject_recursive_types(S)]"
    if original.count(start) != 1 or original.count(end) != 1:
        raise ValueError("changed anchors for the original optional world")
    staged_world.write_text(
        "use crate::{adaptive_law as law, envelope as host};\nuse vstd::prelude::*;\nverus! {\n"
        + original[original.index(start):original.index(end)] + "}\n"
    )
    lib = work / "lib.rs"
    with lib.open("w") as root:
        for path in (*modules, SOURCE):
            shutil.copyfile(path, work / path.name)
            root.write(f"pub mod {path.stem};\n")
        root.write("pub mod silent_stop;\n")
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*args, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output)
        validate()
        return output.strip()
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*args, *mode, lib], work)
    rejected = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        rejected(driver, [*partial, "--verify-function", target, lib], work, work / SOURCE.name,
                 name, target, old, new)
        for name, target, old, new in CONTROLS
    ]
    validate()
    return {"verified": count, "rejected": controls, "strict_flags": mode, "article_threads": 1,
            "toolchain": toolkit, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="optional-action-minimum-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
