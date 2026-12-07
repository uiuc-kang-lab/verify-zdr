#!/usr/bin/env python3
"""Qualify delayed private-recipient admission on the shared application and responder graph."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import check_joint_private_retry as previous
import stage_late_private as late

HERE = Path(__file__).resolve().parent
joint = previous.parent
tools = joint.public.tools
PRIOR = previous.HERE / "joint-private-retry-evidence.json"
PIN = "0511a9191d3b57a70e42497f2e090f64b4f0607e0cd483dc1e4a3cadb136cbbc"
ORIGIN = HERE / "private_handshake_origin.rs"
ORIGIN_BODIES = 8
ORIGIN_CONTROL = (
    "substitute_the_first_flight_for_the_addressed_reply", ORIGIN.name, "private_handshake_origin", "socket_grant",
    "states[reply][at] is Second && emitted(states[reply][at],s.view().input)",
    "states[reply][at] is Second && emitted(states[reply][at],s.view().first@)",
)


def base_stage(work):
    archive = joint.public.model.parent.parent.parent.parent.cut.receipt(PRIOR, PIN)
    earlier, left, right, nodes = previous.stage(work)
    public_sources, private_sources = joint.sources(left, right, nodes)
    if (previous.expected(earlier) != archive["verified"] or joint.inputs(nodes) != archive["dependency_closure"]
            or public_sources != archive["verified_public_trees_sha256"] or private_sources != archive["verified_private_sources_sha256"]
            or archive["predecessor_sha256"] != previous.PIN):
        raise ValueError("different retry-capable application predecessor")
    return archive, left, right, nodes


def attach_old(nodes):
    # Prove the exported observation where the private Pair fields are visible.
    path = nodes["ideal_port_boundary"][0].with_name("source_transport_handoff.rs")
    anchor = "    pub closed spec fn session(&self)->crate::handshake::Session {self.client.session()}"
    lemma = """
    pub proof fn receiver_session(&self)
        ensures self.session()==self.client().session(),
    {}
"""
    path.write_text(joint.private.stage.once(path.read_text(), anchor, anchor + lemma))
    late.attach_legacy(nodes["application_scheduler"][0])


def stage(work):
    archive, left, right, nodes = base_stage(work)
    attach_old(nodes)
    app = nodes[joint.JOIN[0]][0]
    late.attach(app)
    declaration = "\npub mod private_handshake_origin;\n"
    if "pub mod private_handshake_origin;" in app.read_text():
        raise ValueError("the private handshake origin is already registered")
    app.write_text(app.read_text() + declaration)
    shutil.copyfile(ORIGIN, app.with_name(ORIGIN.name))
    return archive, left, right, nodes


def changed(nodes):
    affected = {"ideal_port_boundary", "application_scheduler", joint.JOIN[0]}
    for name, (_, dependencies) in nodes.items():
        if affected.intersection(dependencies):
            affected.add(name)
    if affected != {*EARLY, *joint.JOIN}:
        raise ValueError("different delayed-recipient dependency graph")
    return [name for name in nodes if name in affected]


def sources(nodes, left, right):
    public_layout = {n: (nodes[n][0], deps) for n, deps in left["dependency_closure"].items()}
    public_trees = joint.public.digests(nodes["client_stream"][0].parent, public_layout)
    if any(public_trees[n] != h for n, h in left["verified_trees_sha256"].items() if n != joint.JOIN[0]):
        raise ValueError("a public source outside the shared application changed")
    legacy = joint.private.snapshot({n: nodes[n] for n in joint.LEGACY})
    if any(legacy[n] != right["joined_source_sha256"][n] for n in joint.LEGACY if n not in ("ideal_port_boundary", "application_scheduler")):
        raise ValueError("a private source outside the legacy scheduler changed")
    return public_trees, legacy


APPLICATION_CACHE_PIN = "549a965ac4437620b5a931a38b0148131b7d42607eae053bdffc138d7f5822ca"


def reuse_completed_application(nodes, exports, supplied, expected):
    files = {}
    for name in joint.JOIN:
        for filename in (name + ".vir", "lib" + name + ".rlib"):
            dest = exports / filename
            shutil.copyfile(supplied / filename, dest)
            files[filename] = joint.sha(dest)
    record = {"application_tree_sha256": tools.sources.source_tree(nodes[joint.JOIN[0]][0].parent),
              "legacy_receipt_sha256": LEGACY_PIN, "exports_sha256": files,
              "verified": {name: expected[name] for name in joint.JOIN}}
    digest = hashlib.sha256(json.dumps(record, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    if digest != APPLICATION_CACHE_PIN:
        raise ValueError("different qualified application sources, exports or counts")


def cached(work, nodes, verus, public_exports, private_exports, expected, *, legacy_only=False,
           legacy_exports=None, boundary_exports=None, completed_exports=None):
    manifest = json.loads(joint.MANIFEST.read_bytes())
    if joint.sha(joint.MANIFEST) != joint.MANIFEST_PIN:
        raise ValueError("different predecessor binary manifest")
    affected = changed(nodes)
    files = {f for n in nodes if n not in joint.JOIN for f in (n + ".vir", "lib" + n + ".rlib")}
    if set(manifest) != files:
        raise ValueError("different predecessor binary set")
    exports = work / "exports"
    exports.mkdir()
    for name in nodes:
        if name in affected:
            continue
        folder = private_exports if name in joint.LEGACY else public_exports
        for file in (name + ".vir", "lib" + name + ".rlib"):
            target = exports / file
            shutil.copyfile(folder / file, target)
            if joint.sha(target) != manifest[file]:
                raise ValueError("different cached dependency " + file)
    if boundary_exports is not None:
        original = joint.private.snapshot({"ideal_port_boundary": nodes["ideal_port_boundary"]})["ideal_port_boundary"]
        if hashlib.sha256(json.dumps(original, sort_keys=True, separators=(",", ":")).encode()).hexdigest() != BOUNDARY_SOURCES:
            raise ValueError("different revised ideal boundary source")
        for file, digest in BOUNDARY_EXPORTS.items():
            shutil.copyfile(boundary_exports / file, exports / file)
            if joint.sha(exports / file) != digest:
                raise ValueError("different revised ideal boundary export " + file)
        affected.remove("ideal_port_boundary")
    if legacy_exports is not None:
        attach_qualified_legacy(nodes, exports, legacy_exports)
        affected = [n for n in affected if n not in EARLY]
    if completed_exports is not None:
        reuse_completed_application(nodes, exports, completed_exports, expected)
        affected = [n for n in affected if n not in joint.JOIN]
    for name in affected:
        if legacy_only and name not in EARLY:
            continue
        root, deps = nodes[name]
        flags = tools.returned.parent.tools.verify_flags(verus, exports, name, deps)
        count = tools.base.strict([*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), root], work)
        if count != expected[name]:
            raise ValueError("different proof count for " + name)


BOUNDARY_EXPORTS = {
    "ideal_port_boundary.vir": "e011bc90d279b9e8b5ce7af93479172d1533c8bd3fdde2d3370745ccf5d1a8a0",
    "libideal_port_boundary.rlib": "78a9f761c731dcab52b0131c8398c84a3bc96dc49d25873949a8a1eabf07426b",
 }
BOUNDARY_SOURCES = "5dd8644f517fb01c896431c7c2b5d465c75c86f3fbb2a2c728e513b07c7797b8"

EARLY = ("ideal_port_boundary", "application_scheduler", "joint_port_delivery")
LEGACY_RECEIPT = HERE / "late-private-legacy-evidence.json"
LEGACY_PIN = "50b683f400443bbd3db15d703256a1fc5db704d18ccd0bf15154b23843d12586"


def qualified_tools(archive):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if joint.sha(rustc) != archive["rustc_sha256"] or any(joint.sha(verus.parent / name) != h for name, h in archive["tools_sha256"].items()):
        raise ValueError("different pinned proof tools")
    return verus


def legacy_counts(archive):
    return {name: archive["verified"][name] + int(name == "ideal_port_boundary") for name in EARLY}


def early_record(work, nodes, archive):
    binaries = {f: joint.sha(work / "exports" / f) for n in EARLY for f in (n + ".vir", "lib" + n + ".rlib")}
    return {"predecessor_sha256": PIN, "verified": legacy_counts(archive),
            "approved_import_manifest_sha256": joint.MANIFEST_PIN,
            "source_sha256": joint.private.snapshot({n: nodes[n] for n in EARLY}), "exports_sha256": binaries,
            "tools_sha256": archive["tools_sha256"], "rustc_sha256": archive["rustc_sha256"]}


def prepare_legacy(work, public_exports, private_exports, boundary_exports=None):
    archive, _, _, nodes = base_stage(work)
    attach_old(nodes)
    cached(work, nodes, qualified_tools(archive), public_exports, private_exports, legacy_counts(archive), legacy_only=True, boundary_exports=boundary_exports)
    return early_record(work, nodes, archive)


def attach_qualified_legacy(nodes, exports, supplied):
    if joint.sha(LEGACY_RECEIPT) != LEGACY_PIN:
        raise ValueError("different delayed-recipient legacy qualification")
    proof = json.loads(LEGACY_RECEIPT.read_bytes())
    prior = json.loads(PRIOR.read_bytes())
    if (proof["predecessor_sha256"] != PIN or proof["approved_import_manifest_sha256"] != joint.MANIFEST_PIN
            or proof["verified"] != legacy_counts(prior)
            or proof["tools_sha256"] != prior["tools_sha256"] or proof["rustc_sha256"] != prior["rustc_sha256"]
            or proof["source_sha256"] != joint.private.snapshot({n: nodes[n] for n in EARLY})
            or set(proof["exports_sha256"]) != {f for n in EARLY for f in (n + ".vir", "lib" + n + ".rlib")}):
        raise ValueError("different legacy successor input set")
    for filename, digest in proof["exports_sha256"].items():
        dest = exports / filename
        shutil.copyfile(supplied / filename, dest)
        if joint.sha(dest) != digest:
            raise ValueError("unqualified revised legacy export " + filename)


def controls(work, nodes, verus):
    root, dependencies = nodes[joint.JOIN[0]]
    flags = tools.returned.parent.tools.verify_flags(verus, work / "exports", joint.JOIN[0], dependencies)
    rejected = []
    for label, filename, module, method, before, after in (*late.CONTROLS, ORIGIN_CONTROL):
        if label in rejected:
            raise ValueError("repeated recipient control " + label)
        case = work / label
        shutil.copytree(root.parent, case)
        source = case / filename
        source.write_text(joint.private.stage.once(source.read_text(), before, after))
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        code, log = tools.base.checked([*flags, *scope, "--verify-function", method, case / root.name], case)
        (case / "control.log").write_text(log)
        reason = r"assertion failed|(?:pre|post)condition not satisfied"
        if label in ("use_the_v2_socket_as_legacy_attempt", "use_a_different_private_request_id"):
            reason += "|constructed value may fail to meet its declared type invariant"
        if label == "submit_other_bytes_on_the_old_grant":
            reason += "|value may fail to meet its declared type invariant after assignment"
        diagnostic = r"^error: (" + reason + r")\n\s*--> [^\n]*" + re.escape(filename) + ":"
        summary = r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$"
        if (code != 1 or not re.search(diagnostic, log, re.M) or not re.search(summary, log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|internal error|panicked|error\[E", log, re.I)):
            raise ValueError("different recipient control rejection " + label + "\n" + log)
        rejected.append(label)
    return sorted(rejected)


def replay(work, public_exports, private_exports, legacy_exports=None, completed_exports=None):
    archive, left, right, nodes = stage(work)
    verus = qualified_tools(archive)
    counts = dict(archive["verified"])
    counts.update(legacy_counts(archive))
    counts[joint.JOIN[0]] += late.ADDED_BODIES + ORIGIN_BODIES
    original = sources(nodes, left, right)
    with ThreadPoolExecutor(max_workers=2) as pool:
        compiler = pool.submit(joint.ordinary, work, nodes, archive["ordinary_cargo_check_registry"])
        if public_exports is None:
            tools.returned.verify(work, nodes, verus, counts)
        else:
            cached(work, nodes, verus, public_exports, private_exports, counts, legacy_exports=legacy_exports, completed_exports=completed_exports)
        rejected = controls(work, nodes, verus)
        packages = compiler.result()
    if original != sources(nodes, left, right):
        raise ValueError("the checked source changed while verifying")
    public_trees, legacy = original
    result = {
        "predecessor_sha256": PIN, "verified": counts, "reverified": {n: counts[n] for n in changed(nodes)},
        "dependency_closure": joint.inputs(nodes), "verified_public_trees_sha256": public_trees,
        "verified_private_sources_sha256": legacy, "ordinary_cargo_check_registry": packages,
        "ordinary_cargo_target": joint.JOIN[1], "rejected_changes": rejected,
        "source_sha256": dict(archive["source_sha256"]),
        **{k: archive[k] for k in ("issued_game_sha256", "issued_terms_article_sha256", "public_checkpoint_sha256",
                                    "rustc_sha256", "tools_sha256")},
    }
    for f in (Path(__file__), PRIOR, LEGACY_RECEIPT, ORIGIN, *late.INPUTS):
        result["source_sha256"]["proof/shared-responder-v2/" + f.name] = joint.sha(f)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="retain a fresh qualification directory")
    parser.add_argument("--public-exports", type=Path)
    parser.add_argument("--private-exports", type=Path)
    parser.add_argument("--prepare-legacy", action="store_true", help="qualify just the revised old connect path")
    parser.add_argument("--legacy-exports", type=Path, help="use the exact six certified revised legacy exports")
    parser.add_argument("--boundary-exports", type=Path, help="reuse the exact checked boundary when preparing legacy exports")
    parser.add_argument("--completed-exports", type=Path, help="reuse only the exact previously qualified final application and proof libraries")
    args = parser.parse_args()
    if args.completed_exports and (args.prepare_legacy or not args.legacy_exports):
        parser.error("completed application reuse requires the qualified legacy exports")
    if args.boundary_exports and not args.prepare_legacy:
        parser.error("boundary-only reuse requires --prepare-legacy")
    if bool(args.public_exports) != bool(args.private_exports):
        parser.error("supply both export directories to authenticate cached libraries")
    if (args.prepare_legacy or args.legacy_exports) and not (args.public_exports and args.private_exports):
        parser.error("the partial legacy build requires both predecessor export directories")
    if args.prepare_legacy and (not args.work or args.legacy_exports):
        parser.error("preparing a fresh legacy build requires --work and no legacy export reuse")
    run = prepare_legacy if args.prepare_legacy else replay
    paths = [args.public_exports, args.private_exports, args.boundary_exports] if args.prepare_legacy else [args.public_exports, args.private_exports, args.legacy_exports, args.completed_exports]
    if args.work:
        args.work.mkdir()
        result = run(args.work.resolve(), *paths)
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), *paths)
    print(json.dumps(result, sort_keys=True, indent=2))
