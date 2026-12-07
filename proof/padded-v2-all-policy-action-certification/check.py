"""Replay the policy-independent optional-action certificate and release root handoff."""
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
HOST = PROOF / "padded-common-host-envelope/envelope.rs"
PAIR = PROOF / "padded-v2-optional-pair-credit/pair_credit.rs"
ACTIONS = PROOF / "padded-v2-optional-action-minimum"
SILENT = PROOF / "padded-v2-silent-stop-law/silent_stop.rs"
ARM = PROOF / "padded-v2-optional-ticket-arm/optional_arm.rs"
RATE = PROOF / "padded-packet-roster-bridge/packet_rate.rs"
RELEASE = PROOF / "padded-v2-selected-release-soundness"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "all_policy.rs"
CONTROLS = (
    ("allow_a_selected_only_scope_into_the_universal_graph", "for_policy",
     "&&& scope is AllActions\n    &&& known.is_some()", "&&& known.is_some()"),
    ("accept_an_incomplete_legal_action_set", "for_policy",
     "&&& complete_entries(entries, known.unwrap())", "&&& true"),
    ("substitute_a_non_authoritative_legal_registry", "for_policy",
     "&&& registry_matches(view, allowed, known.unwrap())", "&&& true"),
    ("claim_packet_coverage_from_exterior_authority_alone", "original_release_qualification",
     "original_roots(a, rows, map, allowed, registry, source),\n"
     "        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && (source.packet_covered)(rows[i].0)\n"
     "            ==> legal(rows[i].0),",
     "original_roots(a, rows, map, allowed, registry, source),"),
)


def excerpt(path, start, end):
    source = path.read_text()
    first = source.index(start)
    last = source.index(end, first + len(start))
    return source[first:last]


def stage(work, pins):
    modules = [PROOF / "response-token-budget" / (name + ".rs")
               for name in ("adaptive_law", "horizon", "tape_law", "ticket_pairing", "paired_law")]
    modules.extend((HOST, PAIR, ACTIONS / "action_minimum.rs", SOURCE))
    for path in (*modules, SILENT, ARM, RELEASE / "soundness.rs", RATE):
        if str(path.relative_to(ROOT)) not in pins:
            raise ValueError(f"staged source lacks a proof pin: {path}")
    for path in modules:
        shutil.copyfile(path, work / path.name)

    world = excerpt(SILENT, "pub type Table<", "#[verifier::reject_recursive_types(S)]")
    arm = excerpt(ARM, "#[verifier::reject_recursive_types(L)]", "pub type Guides")
    roots = excerpt(RELEASE / "soundness.rs", "#[verifier::reject_recursive_types(X)]",
                    "pub open spec fn uncovered_weight")
    mapping = excerpt(RATE, "pub type MapStart<", "pub open spec fn setup<")
    parts = {
        "silent_stop": ("use crate::{adaptive_law as law, envelope as host};", world),
        "optional_arm": ("use crate::{adaptive_law as law, envelope as host, silent_stop as silent};", arm),
        "soundness": ("use crate::{action_minimum as actions, envelope as host, optional_arm as arm};\n"
                      "use crate::raw_application::packet_rate as rate;\n"
                      "use confined_boundary::finite_oracle as f;", roots),
        "packet_rate": ("", mapping),
    }
    for name, (imports, text) in parts.items():
        (work / f"{name}.rs").write_text(imports + "\nuse vstd::prelude::*;\nverus! {\n" + text + "}\n")
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {path.stem};\n" for path in modules)
                   + "pub mod silent_stop;\npub mod optional_arm;\npub mod soundness;\npub mod packet_rate;\n"
                   + "pub mod raw_application { pub use crate::packet_rate; }\n")
    return lib


def check(work, boundary, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("optional_all_policy", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    action_receipt = ACTIONS / "evidence.json"
    release_receipt = RELEASE / "evidence.json"
    original = json.loads(action_receipt.read_bytes())
    release = json.loads(release_receipt.read_bytes())
    if original["toolchain"] != identity or release["toolchain"] != identity:
        raise ValueError("the optional action and release proofs need their qualified toolchain")
    pins = dict(original["inputs_sha256"])
    for path in (RELEASE / "soundness.rs", ARM, RATE):
        name = str(path.relative_to(ROOT))
        pins[name] = release["inputs_sha256"][name]
    for path in (action_receipt, release_receipt, HERE / "check.py", SOURCE):
        pins[str(path.relative_to(ROOT))] = sha(path)

    exports = {name: release["exports_sha256"][name] for name in
               ("confined_boundary.vir", "libconfined_boundary.rlib")}

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in exports.items():
            if sha(boundary / name) != digest:
                raise ValueError(f"changed qualified boundary export: {name}")

    authenticate()
    lib = stage(work, pins)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent", "-L", f"dependency={boundary}",
             "--extern", f"confined_boundary={boundary / 'libconfined_boundary.rlib'}",
             "--import", f"confined_boundary={boundary / 'confined_boundary.vir'}"]
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(driver, [*partial, "--verify-function", target, lib], work, lib.with_name(SOURCE.name),
               label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    count = driver.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified": count, "rejected": rejected, "article_threads": 1,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-all-policy-action-certification-") as directory:
        result = check(Path(directory), options.boundary.resolve(), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
