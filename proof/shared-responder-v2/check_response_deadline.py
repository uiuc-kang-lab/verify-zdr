"""Check the initial response writer and its authentic submission on each application arm."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

import check_handoff_calibration as calibration
import stage_initial_response_writer as writer

handoff = calibration.handoff
HERE = Path(__file__).resolve().parent
sha = calibration.sha


def stage(work):
    parent = handoff.route.receipt(calibration.PARENT, calibration.PARENT_SHA)
    prior, nodes, counts, rebuilt, _, files = handoff.stage(work)
    if (parent["predecessor_sha256"] != handoff.PIN or parent["verified"] != counts
            or parent["source_sha256"] != handoff.source_hashes(files)
            or parent["new_trees_sha256"] != handoff.identity.tree_manifest(nodes, rebuilt)
            or parent["dependency_closure"] != handoff.route.previous.joint.inputs(nodes)
            or parent["issued_game_sha256"] != prior["issued_game_sha256"]):
        raise ValueError("different source graph for the prepared response handoff")
    roots = (handoff.OWNED, handoff.COMMITTED)
    for name in roots:
        writer.attach(nodes[name][0])
    affected = []
    for name, (_, deps) in nodes.items():
        if name in roots or any(dep in affected for dep in deps):
            affected.append(name)
    return parent, nodes, counts, affected


def replay(work, cache):
    parent, nodes, counts, affected = stage(work)
    verus = handoff.route.qualified_tools(parent)
    pins = {}
    if cache:
        cache = cache.resolve(strict=True)
        if calibration.manifest(cache, nodes) != calibration.EXPORTS_SHA:
            raise ValueError("different prepared response compiler imports")
        for name in nodes:
            for filename in (name + ".vir", "lib" + name + ".rlib"):
                pins[filename] = sha(cache / filename)
    trees = handoff.identity.tree_manifest(nodes, affected)
    with ThreadPoolExecutor(max_workers=2) as pool:
        native = pool.submit(handoff.prior.ordinary, work, nodes, parent["ordinary_cargo_check_registry"])
        handoff.identity.verify(work, nodes, counts, affected, verus, cache, pins)
        packages = native.result()
    if handoff.identity.tree_manifest(nodes, affected) != trees:
        raise ValueError("application source changed during the initial writer proof")
    return {"handoff_sha256": calibration.PARENT_SHA, "qualified_affected": {n: counts[n] for n in affected},
            "new_trees_sha256": trees, "verified": counts, "ordinary_cargo_check_registry": packages,
            "source_sha256": handoff.source_hashes((Path(__file__), Path(writer.__file__))),
            **{k: parent[k] for k in ("dependency_closure", "ordinary_cargo_targets", "issued_game_sha256",
                                        "public_checkpoint_sha256", "rustc_sha256", "tools_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="use authenticated imports for unchanged application dependencies")
    parser.add_argument("--work", type=Path, help="new directory in which to retain compiler outputs")
    args = parser.parse_args()
    if args.work is not None:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as path:
            result = replay(Path(path), args.exports)
    print(json.dumps(result, sort_keys=True, indent=2))
