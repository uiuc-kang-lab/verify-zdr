#!/usr/bin/env python3
"""Verify the active V2 order and the original registration used at the receipt comparison."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

import check_authenticated_receipt_route as prior
import stage_active_order as order
import stage_registered_receipt_origin as origin

TOP = prior.CRATE
HERE = Path(__file__).resolve().parent
BASE = Path(prior.__file__).resolve().with_name("authenticated-receipt-route-evidence.json")
PIN = "2e9d0ee065d741659e7df76dbe9124f386a21846a7eeab5417dbe8860d3a777e"
JOIN = HERE / "joined_receipt_identity.rs.in"
PARENTS = HERE / "receipt-identity-parent-exports.json"
PARENT_PIN = "d3cfbb359d09dcd4b422c76ee117587f3518fca78bd4e98cad560272e098bb33"
JOINED_BODIES = 2
tools = prior.previous.tools


def baseline(work):
    record = prior.receipt(BASE, PIN)
    grand, nodes, changed = prior.stage(work)
    counts = dict(grand["verified"])
    for name, delta in prior.route.DELTAS.items():
        counts[name] = counts.get(name, 0) + delta
    trees = {n: prior.source_tree(nodes[n][0].parent) for n in changed}
    if (record["predecessor_sha256"] != prior.PIN or record["verified"] != counts
            or record["qualified_affected"] != {n: counts[n] for n in changed}
            or record["dependency_closure"] != prior.previous.joint.inputs(nodes)
            or record["new_trees_sha256"] != trees):
        raise ValueError("different qualified authenticated receipt graph")
    pins = prior.compiled_input_pins(grand)
    pins.update(prior.prepared_pins(nodes, counts, changed))
    return record, nodes, pins


def stage(work, phase):
    parent, nodes, pins = baseline(work)
    original = {n: prior.source_tree(src.parent) for n, (src, _) in nodes.items()}
    files = [Path(__file__), BASE, Path(order.__file__), order.HERE / "active_order_handshake.rs.in"]
    deltas = {"owned_application": 1}
    order.application(nodes["owned_application"][0])
    files.extend(origin.HERE / path for path in origin.INPUTS)
    origin.legacy(nodes["application_scheduler"][0].parent)
    origin.mixed(nodes["mixed_receipt"][0].parent)
    deltas.update({n: d for n, d in origin.DELTAS.items() if n != TOP})
    if phase == "complete":
        root = nodes[TOP][0]
        origin.route(root.parent)
        with root.open("a") as out:
            out.write("\n" + JOIN.read_text() + "\n")
        files.extend((JOIN, PARENTS))
        deltas[TOP] = origin.DELTAS[TOP] + JOINED_BODIES
    else:
        del nodes[TOP]
    counts = {n: parent["verified"][n] + deltas.get(n, 0) for n in nodes}
    # The legacy packet and joint-delivery roots can share a source directory.
    # Authenticate every changed directory and recheck every crate importing one.
    changed = set()
    for name, (src, deps) in nodes.items():
        if prior.source_tree(src.parent) != original[name] or changed.intersection(deps):
            changed.add(name)
    if set(deltas) - changed:
        raise ValueError("a declared identity refinement is missing from the staged graph")
    if TOP in nodes and TOP not in changed:
        raise ValueError("the route did not consume the changed application")
    return parent, nodes, counts, [n for n in nodes if n in changed], pins, files


def tree_manifest(nodes, names):
    return {name: prior.source_tree(nodes[name][0].parent) for name in names}


def qualified_pins(nodes, counts, changed):
    if prior.sha(PARENTS) != PARENT_PIN:
        raise ValueError("different receipt-identity parent manifest")
    manifest = json.loads(PARENTS.read_bytes())
    if manifest["predecessor_sha256"] != PIN or set(manifest["parents"]) != set(changed) - {TOP}:
        raise ValueError("different receipt-identity parent closure")
    pins = {}
    for name, row in manifest["parents"].items():
        src, deps = nodes[name]
        if (row["verified"] != counts[name] or row["dependencies"] != list(deps)
                or row["source_tree_sha256"] != prior.source_tree(src.parent)
                or set(row["exports_sha256"]) != {name + ".vir", "lib" + name + ".rlib"}):
            raise ValueError("different receipt-identity parent " + name)
        pins.update(row["exports_sha256"])
    return pins


def verify(work, nodes, counts, rebuild, verus, supplied, pins):
    if supplied is None:
        tools.returned.verify(work, nodes, verus, counts)
        return
    ex = work / "exports"
    ex.mkdir()
    used = {}
    for name, (src, deps) in nodes.items():
        if name in rebuild:
            flags = tools.returned.parent.tools.verify_flags(verus, ex, name, deps)
            n = tools.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), src], work)
            if n != counts[name]:
                raise ValueError(f"{name} verified {n}, expected {counts[name]}")
            print(f"{name} verified {n}", file=sys.stderr, flush=True)
        else:
            for filename in (name + ".vir", "lib" + name + ".rlib"):
                target = ex / filename
                try:
                    os.link((supplied / filename).resolve(strict=True), target)
                except OSError:
                    shutil.copyfile(supplied / filename, target)
                if prior.sha(target) != pins[filename]:
                    raise ValueError("different qualified compiler import " + filename)
                used[filename] = pins[filename]
    if any(prior.sha(ex / f) != digest for f, digest in used.items()):
        raise ValueError("compiler inputs changed during verification")


def replay(work, phase, supplied, prepared=False):
    parent, nodes, counts, changed, pins, files = stage(work, phase)
    verus = prior.qualified_tools(parent)
    trees = tree_manifest(nodes, changed)
    # A parent manifest authenticates only the staged parents and their exports.
    # The final receipt separately pins every portable input, including the child.
    if phase == "parents":
        files = []
    sources = {prior.input_key(f): prior.sha(f) for f in files}
    if prepared:
        pins.update(qualified_pins(nodes, counts, changed))
    with ThreadPoolExecutor(max_workers=2) as jobs:
        cargo = None if phase == "parents" else jobs.submit(prior.cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        verify(work, nodes, counts, [TOP] if prepared else changed, verus, supplied, pins)
        packages = cargo.result() if cargo else None
    if tree_manifest(nodes, changed) != trees or any(prior.sha(f) != sources[prior.input_key(f)] for f in files):
        raise ValueError("a receipt identity proof input changed during qualification")
    if phase == "parents":
        rows = {}
        for name in changed:
            rows[name] = {"verified": counts[name], "dependencies": list(nodes[name][1]), "source_tree_sha256": trees[name],
                          "exports_sha256": {f: prior.sha(work / "exports" / f) for f in (name + ".vir", "lib" + name + ".rlib")}}
        return {"predecessor_sha256": PIN, "parents": rows}
    return {"predecessor_sha256": PIN, "phase": phase, "verified": counts,
            "qualified_affected": {n: counts[n] for n in changed}, "new_trees_sha256": trees,
            "dependency_closure": prior.previous.joint.inputs(nodes), "source_sha256": sources,
            "ordinary_cargo_target": TOP, "ordinary_cargo_check_registry": packages,
            **{key: parent[key] for key in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--phase", choices=("parents", "complete"), default="complete")
    cache = cli.add_mutually_exclusive_group()
    cache.add_argument("--exports", type=Path, help="authenticated imports from the preceding receipt route")
    cache.add_argument("--qualified-parents", type=Path, help="verified parents containing both identity refinements")
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if args.qualified_parents and args.phase != "complete":
        cli.error("--qualified-parents applies only to the complete comparison")
    params = args.phase, args.qualified_parents or args.exports, bool(args.qualified_parents)
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), *params)
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), *params)
    print(json.dumps(result, sort_keys=True, indent=2))
