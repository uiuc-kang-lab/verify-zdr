#!/usr/bin/env python3
"""Verify a signal-aware public scheduling policy on both independently returned receipt drivers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

import check_independent_receipt as previous
import stage_receipt_policy as policy

HERE = Path(__file__).resolve().parent
PRIOR = Path(previous.__file__).resolve().with_name("independent-receipt-evidence.json")
PIN = "35e9129604d4c4ad2a964a5d52313af592015afa6579c845de0f43c21ace2028"
top = previous.TOP
route = previous.prior.route
identity = previous.prior.identity
MODULES = ("receipt_policy", "generic_receipt_driver", "general_receipt_observer", "receipt_schedule_bound")
ADDED = 12 + 3 + 13 + 5
# The independent recipient changed in the pinned predecessor. The other
# unchanged imports are already authenticated by its staged dependency closure.
CHECKED_IMPORTS = {
    "independent_private.vir": "2777b39cdf8c0edcc25f165bff53e380cd0f5daf8ca3ee1db1d2d6a582aa863d",
    "libindependent_private.rlib": "c61c5a87b100cb6a5cc3495c3dd1925f9021cb46f6bc797d8045550d72fdf4da",
}


def stage(work):
    parent = route.receipt(PRIOR, PIN)
    ancestor, nodes, counts, changed, pins, files = previous.stage(work)
    if (parent["predecessor_sha256"] != previous.PIN or parent["issued_game_sha256"] != ancestor["issued_game_sha256"]
            or parent["verified"] != counts or parent["source_sha256"] != previous.prior.source_hashes(files)
            or parent["new_trees_sha256"] != identity.tree_manifest(nodes, changed)
            or parent["qualified_affected"] != {name: counts[name] for name in changed}
            or parent["dependency_closure"] != route.previous.joint.inputs(nodes)
            or parent["ordinary_cargo_target"] != top):
        raise ValueError("different independently scheduled receipt drivers")
    prior_tree = route.source_tree(nodes[top][0].parent)
    if prior_tree != parent["new_trees_sha256"][top]:
        raise ValueError("different receipt route before adding policy")
    pins.update(CHECKED_IMPORTS)
    root = nodes[top][0]
    policy.mixed(nodes["mixed_receipt"][0])
    files = [Path(__file__), PRIOR, Path(policy.__file__)]
    for name in MODULES:
        source = HERE / (name + ".rs")
        dest = root.with_name(source.name)
        if dest.exists() or f"pub mod {name};" in root.read_text():
            raise ValueError("receipt policy module already present: " + name)
        shutil.copyfile(source, dest)
        with root.open("a") as stream:
            stream.write("\npub mod " + name + ";\n")
        files.append(source)
    counts[top] += ADDED
    return parent, nodes, counts, ["mixed_receipt",top], pins, files


def replay(work, imports):
    parent, nodes, counts, changed, pins, files = stage(work)
    trees = identity.tree_manifest(nodes, changed)
    sources = previous.prior.source_hashes(files)
    with ThreadPoolExecutor(max_workers=2) as jobs:
        cargo = jobs.submit(route.cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        identity.verify(work, nodes, counts, changed, route.qualified_tools(parent), imports, pins)
        packages = cargo.result()
    if identity.tree_manifest(nodes, changed) != trees or previous.prior.source_hashes(files) != sources:
        raise ValueError("general receipt proof inputs changed while verifying")
    return {"predecessor_sha256": PIN, "verified": counts, "qualified_affected": {name:counts[name] for name in changed},
            "new_trees_sha256": trees, "dependency_closure": route.previous.joint.inputs(nodes),
            "source_sha256": sources, "ordinary_cargo_target": top, "ordinary_cargo_check_registry": packages,
            **{k:parent[k] for k in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="authenticate and reuse unchanged imports of the independent driver proof")
    parser.add_argument("--work", type=Path, help="new directory to retain compiler inputs and exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        record = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as directory:
            record = replay(Path(directory), args.exports)
    print(json.dumps(record, sort_keys=True, indent=2))
