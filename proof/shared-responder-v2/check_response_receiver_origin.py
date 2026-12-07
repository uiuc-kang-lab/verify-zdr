"""Check each returned private notification against the receiver registered before the response round."""
import argparse
import json
from pathlib import Path
import re
import tempfile

import check_stopped_response_game as previous
import stage_response_receiver_origin as receiver

stopped = previous.stopped
application = stopped.apps
handoff = application.handoff
game = previous.game
HERE = stopped.HERE
BASE = HERE / "stopped-response-game-evidence.json"
BASE_SHA = "f0574883e9abb57e934352e71bab7a21e52a5495099187c6eb3722bfe4846e04"
CONTROL = "credit_mismatching_private_registration"


def authenticated_inputs():
    base = handoff.route.receipt(BASE, BASE_SHA)
    profile = handoff.route.receipt(previous.COMPOSITION, previous.COMPOSITION_SHA)
    lower = handoff.route.receipt(stopped.APPLICATIONS, stopped.APPLICATIONS_SHA)
    for receipt in (base, profile, lower):
        for name, digest in receipt["source_sha256"].items():
            if application.sha(handoff.ROOT / name) != digest:
                raise ValueError("different private receiver proof input " + name)
    if (base["stopped_response_composition_sha256"] != previous.COMPOSITION_SHA
            or any(row["immediate_application_sha256"] != stopped.APPLICATIONS_SHA for row in (profile, base))
            or any(any(row[key] != lower[key] for row in (base, profile))
                   for key in ("issued_game_sha256", "rustc_sha256", "tools_sha256"))):
        raise ValueError("different source, compiler or issued game in the receiver proof parents")
    return base, profile, lower


def stage_lower(work, lower):
    work.mkdir()
    parent, nodes, counts, affected = application.stage(work)
    if parent["issued_game_sha256"] != lower["issued_game_sha256"]:
        raise ValueError("different application predecessor")
    if (counts != lower["verified"] or lower["qualified_affected"] != {n: counts[n] for n in affected}
            or lower["new_trees_sha256"] != handoff.identity.tree_manifest(nodes, affected)
            or lower["dependency_closure"] != handoff.route.previous.joint.inputs(nodes)
            or lower["handoff_sha256"] != stopped.previous.PARENT_SHA):
        raise ValueError("different immediate response application")
    for name in (handoff.OWNED, handoff.COMMITTED):
        receiver.application(nodes[name][0])
    return nodes, counts, affected


def compile_lower(work, nodes, counts, affected, verus, cache):
    pins = {}
    if cache is not None:
        cache = cache.resolve(strict=True)
        if stopped.previous.manifest(cache, nodes) != stopped.EXPORTS_SHA:
            raise ValueError("different baseline application compiler exports")
        for name in nodes:
            for filename in (name + ".vir", "lib" + name + ".rlib"):
                pins[filename] = application.sha(cache / filename)
    handoff.identity.verify(work, nodes, counts, affected, verus, cache, pins)


def flags_for(verus, exports, name, imports, out):
    flags = handoff.identity.tools.returned.parent.tools.verify_flags(verus, exports, name, imports)
    flags[flags.index("--num-threads") + 1] = "1"
    flags[flags.index("--out-dir") + 1] = out
    return flags


def compile_calibration(work, verus, exports, imports, profile):
    work.mkdir()
    article, _ = stopped.stage(work)
    source = article.with_name("response_deadline_record.rs")
    receiver.handoff(source)
    digest = application.sha(source)
    flags = flags_for(verus, exports, stopped.previous.NAME, imports, work)
    count = game.issued.base.strict(
        [*flags, "--no-cheating", "--compile", "--export", work / (stopped.previous.NAME + ".vir"), article], work)
    if count != profile["verified"] or application.sha(source) != digest:
        raise ValueError("different response round induction or source")
    return count, digest


def check_unrelated_receiver(work, entry, flags):
    source = entry.with_name(game.CONCRETE)
    original = source.read_text()
    clause = "(!b.delivered() || a.receiver().registration==b.receiver().registration)),"
    if original.count(clause) != 1:
        raise ValueError("different pre-call receiver theorem")
    try:
        source.write_text(original.replace(clause, "true),"))
        status, report = game.issued.base.checked(
            [*flags, "--verify-only-module", source.stem, "--verify-function", "enrolled_returns", entry], work)
    finally:
        source.write_text(original)
    if (status != 1 or "error: postcondition not satisfied" not in report or str(source) + ":" not in report
            or not re.search(r"verification results:: 0 verified, 1 errors? \(partial verification", report)
            or re.search(r"timed out|resource limit|internal error|error\[E", report, re.I)):
        raise ValueError("unexpected result when crediting an unrelated receiver\n" + report[-1800:])


def compile_game(work, verus, exports, imports, journals, base):
    work.mkdir()
    entry = game.stage(work, HERE)
    source = entry.with_name(game.CONCRETE)
    receiver.observer(source)
    digest = application.sha(source)
    flags = flags_for(verus, exports, game.NAME, imports, work)
    parent = stopped.previous.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{parent}={journals}/lib{parent}.rlib",
                  "--import", f"{parent}={journals}/{parent}.vir"])
    count = game.issued.base.strict([*flags, "--no-cheating", "--compile", entry], work)
    if count != base["issued_and_stopped_application_verified"] + 1:
        raise ValueError("different issued game receiver proof count")
    check_unrelated_receiver(work, entry, flags)
    if application.sha(source) != digest:
        raise ValueError("the concrete response observer changed during verification")
    return count, digest


def replay(work, cache):
    base, profile, lower = authenticated_inputs()
    verus = handoff.route.qualified_tools(lower)
    sources = (Path(__file__), Path(receiver.__file__))
    pins = handoff.source_hashes(sources)
    apps = work / "applications"
    nodes, counts, affected = stage_lower(apps, lower)
    trees = handoff.identity.tree_manifest(nodes, affected)
    compile_lower(apps, nodes, counts, affected, verus, cache)
    exports = apps / "exports"
    app_manifest = stopped.previous.manifest(exports, nodes)
    imports = stopped.previous.application_imports(lower["dependency_closure"])
    if imports != profile["imported_crates"]:
        raise ValueError("different response observer compiler imports")
    journals = work / "journals"
    cal_count, cal_source = compile_calibration(journals, verus, exports, imports, profile)
    cal_manifest = stopped.previous.manifest(journals, (stopped.previous.NAME,))
    issued_count, issued_source = compile_game(work / "issued", verus, exports, imports, journals, base)
    if (handoff.identity.tree_manifest(nodes, affected) != trees or handoff.source_hashes(sources) != pins
            or stopped.previous.manifest(exports, nodes) != app_manifest
            or stopped.previous.manifest(journals, (stopped.previous.NAME,)) != cal_manifest):
        raise ValueError("a receiver provenance input changed during verification")
    return evidence(lower, counts, affected, trees, cal_count, cal_source, issued_count, issued_source, pins)


def evidence(lower, counts, affected, trees, cal_count, cal_source, issued_count, issued_source, pins):
    return {"stopped_response_game_sha256": BASE_SHA,
            "immediate_application_sha256": stopped.APPLICATIONS_SHA,
            "issued_game_sha256": lower["issued_game_sha256"],
            "application_verified": {n: counts[n] for n in affected},
            "application_trees_sha256": trees, "response_calibration_verified": cal_count,
            "response_round_source_sha256": cal_source, "issued_game_verified": issued_count,
            "concrete_observer_source_sha256": issued_source, "rejected_changes": [CONTROL],
            "source_sha256": pins, "rustc_sha256": lower["rustc_sha256"], "tools_sha256": lower["tools_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="use authenticated baseline compiler exports for unchanged crates")
    parser.add_argument("--work", type=Path, help="retain the staged sources and compiler outputs in a new directory")
    args = parser.parse_args()
    if args.work is not None:
        args.work.mkdir()
        receipt = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            receipt = replay(Path(tmp), args.exports)
    print(json.dumps(receipt, indent=2, sort_keys=True))
