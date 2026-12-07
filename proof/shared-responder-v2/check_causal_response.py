"""Check the public response-size decision at the addressed packet-game submission."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import check_tcp_receipt_projection as previous
import stage_causal_sizing as sizing
import stage_public_request_sizing as public

HERE = Path(__file__).resolve().parent
PRIOR = Path(previous.__file__).resolve().with_name("tcp-receipt-projection-evidence.json")
PRIOR_SHA = "8b5df5a1c3157c6b7402aa2d0a68f6b514eb4e50e63dbc82e02fcea9b09d6104"
COMPARATIVE = previous.SOURCE / "proof/shared-responder-v2/deferred-application-evidence.json"
COMPARATIVE_SHA = "bfc9826b7b8745b2833996bf3de2b5e285acded0ae5cf9ebb662f1f93d52b7f8"
OWNED = "owned_application"
COMMITTED = "committed_application"
BOUND = HERE / "response_submission_bound.rs"
BOUND_BODIES = 7
identity = previous.previous.identity
route = previous.previous.route


def stage(work):
    parent = route.receipt(PRIOR, PRIOR_SHA)
    ancestor, nodes, counts, changed, pins, inputs = previous.stage(work)
    if (parent["predecessor_sha256"] != previous.PRIOR_SHA or parent["verified"] != counts
            or parent["native_elf_cut_sha256"] != previous.NATIVE_SHA
            or parent["issued_game_sha256"] != ancestor["issued_game_sha256"]
            or parent["qualified_affected"] != {n: counts[n] for n in changed}
            or parent["new_trees_sha256"] != identity.tree_manifest(nodes, changed)
            or parent["source_sha256"] != previous.source_hashes(inputs)
            or parent["dependency_closure"] != route.previous.joint.inputs(nodes)):
        raise ValueError("different TCP application graph")
    archived = route.receipt(COMPARATIVE, COMPARATIVE_SHA)
    root = work / "private/v2" / COMMITTED / (COMMITTED + ".rs")
    if COMMITTED in nodes or route.source_tree(root.parent) != archived["verified_trees_sha256"][COMMITTED]:
        raise ValueError("different committed source before adding the response decision")
    nodes[COMMITTED] = (root, (*nodes[OWNED][1], OWNED))
    counts[COMMITTED] = archived["verified"][COMMITTED]
    before = identity.tree_manifest(nodes, nodes)
    sizing.attach(nodes[OWNED][0])
    sizing.attach(root, committed=True)
    public.attach(nodes[OWNED][0])
    public.attach(root, committed=True)
    for name in (OWNED, COMMITTED):
        counts[name] += sizing.DELTAS[name] + public.DELTAS[name]
    if root.with_name(BOUND.name).exists():
        raise ValueError("response submission bound already installed")
    shutil.copyfile(BOUND, root.with_name(BOUND.name))
    with root.open("a") as out:
        out.write("\n#[cfg(verus_keep_ghost)] pub mod response_submission_bound;\n")
    counts[COMMITTED] += BOUND_BODIES
    # The two source trees and every transitive dependent must be rebuilt even
    # when a referring crate's own source files were untouched.
    dirty = {name for name, digest in identity.tree_manifest(nodes, nodes).items() if before[name] != digest}
    rebuilt = []
    for name, (_, deps) in nodes.items():
        if name in dirty or any(n in rebuilt for n in deps):
            rebuilt.append(name)
    if not {OWNED, COMMITTED, previous.TOP} <= set(rebuilt):
        raise ValueError("incomplete response sizing verification closure")
    files = [Path(__file__), PRIOR, COMPARATIVE, BOUND, *sizing.INPUTS, *public.INPUTS]
    return parent, nodes, counts, rebuilt, pins, files


def ordinary(work, nodes, packages):
    packages = route.cargo(work, nodes, packages)
    result = subprocess.run(["cargo", "check", "--quiet", "--locked", "--offline", "--release",
                             "--message-format=json", "-p", COMMITTED], cwd=work / "cargo", text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    artifacts = [Path(event["target"]["src_path"]).resolve() for event in map(json.loads, result.stdout.splitlines())
                 if event.get("reason") == "compiler-artifact" and event["target"]["name"] == COMMITTED]
    if artifacts != [nodes[COMMITTED][0].resolve()]:
        raise ValueError("ordinary Rust checked a different committed application")
    return packages


def replay(work, exports):
    parent, nodes, counts, rebuilt, pins, files = stage(work)
    trees = identity.tree_manifest(nodes, rebuilt)
    inputs = previous.source_hashes(files)
    with ThreadPoolExecutor(max_workers=2) as pool:
        cargo = pool.submit(ordinary, work, nodes, parent["ordinary_cargo_check_registry"])
        identity.verify(work, nodes, counts, rebuilt, route.qualified_tools(parent), exports, pins)
        registry = cargo.result()
    verus = route.qualified_tools(parent)
    def flags_for(name):
        return identity.tools.returned.parent.tools.verify_flags(verus, work / "exports", name, nodes[name][1])
    controls = sizing.verify_controls(work, nodes, flags_for)
    if identity.tree_manifest(nodes, rebuilt) != trees or previous.source_hashes(files) != inputs:
        raise ValueError("a response-sizing source changed during qualification")
    return {"predecessor_sha256": PRIOR_SHA, "committed_source_receipt_sha256": COMPARATIVE_SHA,
            "verified": counts, "qualified_affected": {n: counts[n] for n in rebuilt}, "new_trees_sha256": trees,
            "source_sha256": inputs, "dependency_closure": route.previous.joint.inputs(nodes),
            "ordinary_cargo_targets": [previous.TOP, COMMITTED], "ordinary_cargo_check_registry": registry,
            "rejected_changes": controls,
            **{k: parent[k] for k in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="reuse authenticated unchanged compiler imports")
    parser.add_argument("--work", type=Path, help="create and retain the staged sources and exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.exports)
    print(json.dumps(result, sort_keys=True, indent=2))
