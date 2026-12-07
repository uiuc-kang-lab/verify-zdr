#!/usr/bin/env python3
"""Rebuild both independent receipt dispatchers and their returned observer trace."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

import check_registered_receipt_history as prior
import stage_online_receipt_driver as driver
import stage_original_recipient as original
import stage_returned_arms as returned
import stage_unilateral_v2 as v2

HERE = Path(__file__).resolve().parent
PRIOR = Path(prior.__file__).resolve().with_name("registered-receipt-history-evidence.json")
PIN = "62ec3038ff6d55476109a01fcd512e0fa80739c40f5b26aed1b9be4cf683146a"
TOP = prior.TOP
COLLECT = HERE / "independent_returned_rows.rs"
POLICY = HERE / "online_receipt_policy.rs.in"


def baseline(work):
    receipt = prior.route.receipt(PRIOR, PIN)
    parent, nodes, counts, changed, pins, files = prior.stage(work)
    trees = prior.identity.tree_manifest(nodes, changed)
    if (receipt["predecessor_sha256"] != prior.PIN or receipt["receipt_cell_inventory_sha256"] != prior.INVENTORY_PIN
            or receipt["issued_game_sha256"] != parent["issued_game_sha256"]
            or receipt["verified"] != counts or receipt["source_sha256"] != prior.source_hashes(files)
            or receipt["new_trees_sha256"] != trees or receipt["qualified_affected"] != {n: counts[n] for n in changed}
            or receipt["dependency_closure"] != prior.route.previous.joint.inputs(nodes)):
        raise ValueError("different registered receipt history proof")
    pins.update(prior.prepared_pins(nodes, counts, changed, trees))
    return receipt, nodes, pins


def stage(work):
    parent, nodes, pins = baseline(work)
    before = prior.identity.tree_manifest(nodes, nodes)
    counts = dict(parent["verified"])
    returned.attach(nodes)
    v2.mixed(nodes["mixed_receipt"][0])
    root = nodes[TOP][0]
    original.attach(root)
    v2.route(root)
    shutil.copyfile(COLLECT, root.with_name(COLLECT.name))
    with root.open("a") as output:
        output.write("\npub mod independent_returned_rows;\n")
        output.write("\n" + POLICY.read_text() + "\n")
    driver.route(root)
    for name, n in returned.DELTAS.items():
        counts[name] += n
    counts[TOP] += original.BODIES + v2.BODIES + COLLECT_BODIES + POLICY_BODIES + driver.BODIES
    changed = set()
    for name, (src, deps) in nodes.items():
        if prior.route.source_tree(src.parent) != before[name] or changed.intersection(deps):
            changed.add(name)
    if changed != {"independent_private", "mixed_receipt", TOP}:
        raise ValueError("unexpected independent receipt dependency closure " + str(changed))
    files = [Path(__file__), PRIOR, *(returned.HERE / p for p in returned.INPUTS), *(original.HERE / p for p in original.INPUTS),
             *v2.INPUTS, *driver.INPUTS, COLLECT, POLICY]
    return parent, nodes, counts, [n for n in nodes if n in changed], pins, files


COLLECT_BODIES = 2
POLICY_BODIES = 6


def replay(work, imports):
    parent, nodes, counts, changed, pins, files = stage(work)
    verus = prior.route.qualified_tools(parent)
    trees = prior.identity.tree_manifest(nodes, changed)
    sources = prior.source_hashes(files)
    with ThreadPoolExecutor(max_workers=2) as jobs:
        cargo = jobs.submit(prior.route.cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        prior.identity.verify(work, nodes, counts, changed, verus, imports, pins)
        packages = cargo.result()
    if (prior.identity.tree_manifest(nodes, changed) != trees or prior.source_hashes(files) != sources):
        raise ValueError("independent receipt inputs changed during qualification")
    return {"predecessor_sha256": PIN, "verified": counts, "qualified_affected": {name: counts[name] for name in changed},
            "new_trees_sha256": trees, "dependency_closure": prior.route.previous.joint.inputs(nodes),
            "source_sha256": sources, "ordinary_cargo_target": TOP, "ordinary_cargo_check_registry": packages,
            **{k:parent[k] for k in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="authenticate unchanged imports from registered receipt history")
    parser.add_argument("--work", type=Path, help="new directory to retain sources and compiler exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as scratch:
            result = replay(Path(scratch), args.exports)
    print(json.dumps(result, indent=2, sort_keys=True))
