"""Verify that the seat receiving its first authenticated grant has not attempted a response."""
import argparse
import json
from pathlib import Path
import re
import tempfile

import continuity

HERE = Path(__file__).resolve().parent
RECEIPT_SHA = "98434475b55d22082b003e186205132e23296fd9222808c6728d64e1a0301409"
parent = continuity.parent
registered = continuity.registered


def strengthen(root):
    def edit(path, before, after):
        path.write_text(continuity.replace_once(path.read_text(), before, after))

    anchor = "        &&& (self.response().is_some() ==> self.attempted_response())"
    edit(root, anchor, anchor + "\n        &&& (self.attempted_response() ==> self.grant().is_some())")
    clause = "w.grant()==Some(final(self).log()) && w.order().ep().context=="
    for name in ("application_steps.rs.in", "application_input_steps.rs.in"):
        edit(root.with_name(name), clause, "w.grant()==Some(final(self).log()) && !w.attempted_response() && w.order().ep().context==")


def reject_consumed(work, nodes, verus):
    name = parent.handoff.OWNED
    root, deps = nodes[name]
    step = root.with_name("application_steps.rs.in")
    original = step.read_text()
    changed = continuity.replace_once(original, "w.grant=Some(Ghost(log));", "w.answered=true;\n        w.grant=Some(Ghost(log));")
    flags = parent.flags_for(verus, work / "exports", name, deps, work)
    try:
        step.write_text(changed)
        status, report = parent.game.issued.base.checked(
            [*flags, "--verify-root", "--verify-function", "Sessions::server_receive", root], work)
    finally:
        step.write_text(original)
    if (status != 1 or "error: postcondition not satisfied" not in report
            or str(step) + ":" not in report or not re.search(r"verification results:: \d+ verified, 1 errors? ", report)
            or re.search(r"resource limit|timed out|internal error|error\[E", report, re.I)):
        raise ValueError("unexpected consumed-first-grant control\n" + report[-3500:])


def qualify(work, cache=None):
    work.mkdir(exist_ok=True)
    if any(work.iterdir()):
        raise ValueError("use an empty grant readiness work directory")
    receipt = registered.authenticate(HERE / "continuity-evidence.json", RECEIPT_SHA)
    if cache is None:
        cache = work / "continuity"
        cache.mkdir()
        rebuilt = continuity.check(cache, None)
        if rebuilt != receipt:
            raise ValueError("cold continuity graph differs from its receipt")
    _, profile, lower = parent.authenticated_inputs()
    receiver = registered.authenticate(registered.RECEIVER, registered.RECEIVER_SHA)
    verus = parent.handoff.route.qualified_tools(lower)
    apps = work / "applications"
    nodes, counts, prior = continuity.stage(apps, lower, receiver)
    trees = parent.handoff.identity.tree_manifest
    manifest = parent.stopped.previous.manifest
    supplied = cache.resolve(strict=True) / "applications/exports"
    if (trees(nodes, prior) != receipt["application_trees_sha256"]
            or manifest(supplied, nodes) != receipt["application_exports_sha256"]
            or receipt["issued_game_sha256"] != lower["issued_game_sha256"]
            or any(receipt[k] != lower[k] for k in ("rustc_sha256", "tools_sha256"))
            or parent.handoff.source_hashes((Path(continuity.__file__),)) != receipt["source_sha256"]):
        raise ValueError("different continuity source, exports or toolchain")
    pins = {file: registered.sha(supplied / file) for n in nodes for file in (n + ".vir", "lib" + n + ".rlib")}
    source = Path(__file__).resolve()
    self_hash = registered.sha(source)
    owned = parent.handoff.OWNED
    strengthen(nodes[owned][0])
    rebuild = []
    for name, (_, deps) in nodes.items():
        if name == owned or any(d in rebuild for d in deps):
            rebuild.append(name)
    changed = trees(nodes, rebuild)
    parent.handoff.identity.verify(apps, nodes, counts, rebuild, verus, supplied, pins)
    exports = apps / "exports"
    imports = parent.stopped.previous.application_imports(lower["dependency_closure"])
    if imports != profile["imported_crates"]:
        raise ValueError("different journal imports")
    count, digest = parent.compile_calibration(work / "journals", verus, exports, imports, profile)
    if count != receipt["response_calibration_verified"] or digest != receipt["response_round_source_sha256"]:
        raise ValueError("different response journal")
    reject_consumed(apps, nodes, verus)
    if trees(nodes, rebuild) != changed or self_hash != registered.sha(source) or manifest(supplied, nodes) != receipt["application_exports_sha256"]:
        raise ValueError("grant readiness verifier inputs changed")
    import grant_ready_driver
    driver = Path(grant_ready_driver.__file__).resolve()
    driver_hash = registered.sha(driver)
    fresh = grant_ready_driver.check(work / "driver", work)
    if registered.sha(driver) != driver_hash:
        raise ValueError("changed fresh driver qualification")
    return dict(fresh_driver=fresh, continuity_evidence_sha256=RECEIPT_SHA, application_trees_sha256=changed,
                application_verified={n: counts[n] for n in rebuild},
                application_exports_sha256=manifest(exports, nodes),
                journal_exports_sha256=manifest(work / "journals", (parent.stopped.previous.NAME,)),
                response_calibration_verified=count, response_round_source_sha256=digest,
                rustc_sha256=lower["rustc_sha256"], tools_sha256=lower["tools_sha256"],
                issued_game_sha256=lower["issued_game_sha256"], source_sha256={source.name: self_hash, driver.name: driver_hash},
                rejected_change="mark_first_grant_as_already_attempted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--continuity-work", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.work:
        result = qualify(args.work.resolve(), args.continuity_work)
    else:
        with tempfile.TemporaryDirectory() as temp:
            result = qualify(Path(temp), args.continuity_work)
    print(json.dumps(result, sort_keys=True, indent=2))
