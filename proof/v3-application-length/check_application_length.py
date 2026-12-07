"""Verify the V3 comparison application against the registered continuity graph."""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "response-token-budget"))
import check_retained as parent

APP = "committed_application"
CONTROLS = (
    ("accept_another_attempt", "Sessions::matches_address",
     "&& w.order.ep.attempt==a.attempt", ""),
    ("disclose_only_the_body", "Sessions::prepare_v3",
     "record_bytes:count}", "record_bytes:count-10}"),
    ("spend_an_unissued_length", "Sessions::submit_v3",
     "if !w.v3_issued {return None;}", ""),
    ("seal_an_extra_byte", "Sessions::submit_v3",
     "let body=(n.record_bytes-10) as u32;", "let body=(n.record_bytes-9) as u32;"),
)


def stage(graph, work):
    prior = parent.registered.authenticate(parent.HERE / "continuity-evidence.json", parent.TRANSPORT_RECORD)
    api = parent.receiver
    _, _, lower = api.authenticated_inputs()
    exports = graph / "applications/exports"
    if api.stopped.previous.manifest(exports, lower["dependency_closure"]) != prior["application_exports_sha256"]:
        raise ValueError("different continuity compiler exports")
    source = graph / "applications/private/v2" / APP
    if api.handoff.identity.prior.source_tree(source) != prior["application_trees_sha256"][APP]:
        raise ValueError("different registered comparison source")
    shutil.copytree(source, work, dirs_exist_ok=True)
    root = work / (APP + ".rs")
    steps = work / "application_steps.rs.in"
    root.write_text(parent.continuity.replace_once(root.read_text(), "prepared:Option<Produced<H>>,",
        "v3_issued:bool,prepared:Option<Produced<H>>,") + """
verus! {
impl<H:Checkpoint> Work<H> {
    pub closed spec fn v3_issued(&self)->bool {self.v3_issued}
}
}
pub mod application_length;
""")
    steps.write_text(parent.continuity.replace_once(steps.read_text(), "Work{prepared:None,",
                                                    "Work{v3_issued:false,prepared:None,"))
    shutil.copyfile(HERE / "application_length.rs", work / "application_length.rs")
    verus = api.handoff.route.qualified_tools(lower)
    flags = api.flags_for(verus, exports, APP, lower["dependency_closure"][APP], work)
    return prior, root, flags


def export_hashes(directory):
    return {n: parent.registered.sha(directory / n) for n in [APP + ".vir", "lib" + APP + ".rlib"]}


def check(graph, work, export=None):
    prior, root, flags = stage(graph, work)
    verifier = parent.receiver.game.issued.base
    bodies = verifier.strict([*flags, "--no-cheating", "--compile", "--export", work / (APP + ".vir"), root], work)
    path = work / "application_length.rs"
    original = path.read_text()
    for name, method, old, new in CONTROLS:
        try:
            path.write_text(parent.continuity.replace_once(original, old, new))
            status, log = verifier.checked([*flags, "--verify-only-module", "application_length",
                                            "--verify-function", method, root], work)
        finally:
            path.write_text(original)
        if (status != 1 or str(path) + ":" not in log or
                not re.search(r"verification results:: \d+ verified, 1 errors?\b", log)
                or not re.search(r"error: (assertion failed|postcondition not satisfied)", log)
                or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
            raise ValueError(name + "\n" + log)
    if export is not None:
        export.mkdir(parents=True, exist_ok=True)
        for filename in [APP + ".vir", "lib" + APP + ".rlib"]:
            shutil.copyfile(work / filename, export / filename)
    return {"compiler_exports_sha256": export_hashes(work), "continuity_sha256": parent.TRANSPORT_RECORD, "parent_application_sha256": prior["application_trees_sha256"][APP],
            "source_sha256": {p.name: parent.registered.sha(p) for p in [HERE / "application_length.rs", Path(__file__)]},
            "verified_bodies": bodies, "rejected_changes": [c[0] for c in CONTROLS]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("continuity_graph", type=Path)
    parser.add_argument("--exports", type=Path, help="retain qualified Rust and Verus exports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(args.continuity_graph.resolve(), Path(directory), args.exports), indent=2, sort_keys=True))
