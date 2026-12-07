"""Expose the selected provider's proof view and preserve the first grant's exact log offset."""
import argparse
import json
from pathlib import Path

import grant_ready as grant

HERE = Path(__file__).resolve().parent
RECEIPT = "05ba18545e52b4c0e485fe5bcd63c8f6e1c0e81cab9d9384fb9c452aa8ea2ed9"
parent = grant.parent
replace = grant.continuity.replace_once


def strengthen(nodes):
    replies = nodes["issued_outputs"][0]
    line = "pub closed spec fn raw(&self)->Seq<(Event,Option<Reply>)> {self.game.sent()}"
    replies.write_text(replace(replies.read_text(), line, """pub closed spec fn provider(&self)->G {self.game}
    pub open spec fn raw(&self)->Seq<(Event,Option<Reply>)> {self.provider().sent()}"""))
    owned = nodes[parent.handoff.OWNED][0]
    for file in ("application_steps.rs.in", "application_input_steps.rs.in"):
        step = owned.with_name(file)
        marker = "w.grant()==Some(final(self).log()) && !w.attempted_response()"
        step.write_text(replace(step.read_text(), marker,
                                marker + " && final(self).log().len()==old(self).log().len()+1"))


def prepare(work, cache):
    sha = grant.registered.sha
    record = HERE / "grant-ready-evidence.json"
    if sha(record) != RECEIPT:
        raise ValueError("different first-grant receipt")
    receipt = json.loads(record.read_bytes())
    if any(sha(HERE / name) != digest for name, digest in receipt["source_sha256"].items()):
        raise ValueError("different first-grant qualifiers")
    _, profile, lower = parent.authenticated_inputs()
    if any(receipt[k] != lower[k] for k in ("tools_sha256", "rustc_sha256", "issued_game_sha256")):
        raise ValueError("different grant qualification toolchain or issued game")
    receiver = grant.registered.authenticate(grant.registered.RECEIVER, grant.registered.RECEIVER_SHA)
    apps = work / "applications"
    nodes, counts, _ = grant.continuity.stage(apps, lower, receiver)
    grant.strengthen(nodes[parent.handoff.OWNED][0])
    trees = parent.handoff.identity.tree_manifest
    manifest = parent.stopped.previous.manifest
    supplied = cache / "applications/exports"
    if (trees(nodes, receipt["application_verified"]) != receipt["application_trees_sha256"]
            or manifest(supplied, nodes) != receipt["application_exports_sha256"]):
        raise ValueError("different first-grant source trees or compiler exports")
    pins = {f: sha(supplied / f) for n in nodes for f in (n + ".vir", "lib" + n + ".rlib")}
    strengthen(nodes)
    rebuild = []
    for n, (_, deps) in nodes.items():
        if n in ("issued_outputs", parent.handoff.OWNED) or any(d in rebuild for d in deps):
            rebuild.append(n)
    sources = trees(nodes, rebuild)
    verus = parent.handoff.route.qualified_tools(lower)
    parent.handoff.identity.verify(apps, nodes, counts, rebuild, verus, supplied, pins)
    exports = apps / "exports"
    name = parent.stopped.previous.NAME
    imports = parent.stopped.previous.application_imports(lower["dependency_closure"])
    if imports != profile["imported_crates"]:
        raise ValueError("different journal imports")
    bodies, digest = parent.compile_calibration(work / "journals", verus, exports, imports, profile)
    if (bodies != receipt["response_calibration_verified"] or digest != receipt["response_round_source_sha256"]
            or sources != trees(nodes, rebuild)):
        raise ValueError("different journal or changed application proof input")
    return {"grant_evidence_sha256": RECEIPT, "application_verified": {n: counts[n] for n in rebuild},
            "application_trees_sha256": sources, "application_exports_sha256": manifest(exports, nodes),
            "journal_exports_sha256": manifest(work / "journals", (name,)), "response_calibration_verified": bodies,
            "response_round_source_sha256": digest, "tools_sha256": lower["tools_sha256"],
            "rustc_sha256": lower["rustc_sha256"], "issued_game_sha256": lower["issued_game_sha256"],
            "source_sha256": {Path(__file__).name: sha(Path(__file__))}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grant-work", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    args.work.mkdir()
    print(json.dumps(prepare(args.work.resolve(), args.grant_work.resolve()), sort_keys=True, indent=2))
