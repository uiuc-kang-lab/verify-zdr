#!/usr/bin/env python3
"""Qualify the addressed receive-cell histories at the registered receipt."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

import check_registered_receipt_law as previous
import stage_original_budget as budget

HERE = Path(__file__).resolve().parent
PRIOR = Path(previous.__file__).resolve().with_name("registered-receipt-law-evidence.json")
PIN = "0fd8a44164bfb6d99d7b449e6cb1129df091328540ae0784ae4421ca147e6a74"
TOP = previous.TOP
identity = previous.previous
route = identity.prior
BUDGET = route.previous.joint.ROOT / "proof/noise-packets/application_call_budget.rs"
BUDGET_PIN = "93482726addc64d3b468f9497ed05ba1f5a4957c3ca1383485c3f9dcb1f91b78"
FOLD = HERE / "receipt_cell_fold.rs.in"
PARENTS = HERE / "receipt-history-parent-exports.json"
PARENT_PIN = "b49665fd7b69626e8969a9ca80212b9d159b1e248f8c5cfe948f1dd5aa1d730b"
INVENTORY_PIN = "f19f55ffa92b5bbcea0aba556f876be03ef065cd46d7df43f6d01828b362f925"
FOLD_BODIES = 7
JOINED_BODIES = 2


def baseline(work):
    record = route.receipt(PRIOR, PIN)
    parent, nodes, counts, changed, pins, files = previous.stage(work)
    trees = identity.tree_manifest(nodes, changed)
    if (record["predecessor_sha256"] != previous.PIN or record["receipt_game_term_sha256"] != previous.GAME_PIN
            or record["issued_game_sha256"] != parent["issued_game_sha256"]
            or record["verified"] != counts or record["source_sha256"] != previous.source_hashes(files)
            or record["new_trees_sha256"] != trees or record["qualified_affected"] != {n: counts[n] for n in changed}
            or record["dependency_closure"] != route.previous.joint.inputs(nodes)):
        raise ValueError("different registered receipt law proof")
    pins.update(previous.prepared_pins(nodes, counts, changed, trees))
    return record, nodes, pins


def stage(work, phase="complete"):
    parent, nodes, pins = baseline(work)
    if route.sha(BUDGET) != BUDGET_PIN:
        raise ValueError("different original application call budget")
    before = identity.tree_manifest(nodes, nodes)
    counts = dict(parent["verified"])
    budget.legacy(nodes["application_scheduler"][0], BUDGET)
    counts["application_scheduler"] += budget.DELTAS["application_scheduler"]
    files = [Path(__file__), PRIOR, BUDGET, *(budget.HERE / path for path in budget.INPUTS)]
    if phase == "complete":
        root = nodes[TOP][0]
        budget.route(root)
        import check_receipt_cell_inventory as inventory
        import stage_scheduled_receipt as joined

        inventory_receipt = Path(inventory.__file__).resolve().with_name("receipt-cell-inventory.json")
        if route.sha(inventory_receipt) != INVENTORY_PIN:
            raise ValueError("different issued counter-table inventory")
        rule = inventory.verify_evidence()
        if (rule["schema"] != "issued-receive-counter-inventory-v1"
                or rule["issued_game_sha256"] != parent["issued_game_sha256"]):
            raise ValueError("counter inventory does not belong to the qualified issued game")
        with root.open("a") as out:
            out.write("\n" + FOLD.read_text() + "\n")
        joined.route(root)
        files.extend((FOLD, Path(inventory.__file__), inventory_receipt, Path(joined.__file__), Path(joined.__file__).with_name("scheduled_game_receipt.rs.in"), PARENTS))
        counts[TOP] += budget.DELTAS[TOP] + FOLD_BODIES + JOINED_BODIES
    elif phase == "parents":
        del nodes[TOP]
        del counts[TOP]
    else:
        raise ValueError("unknown receipt history phase " + phase)
    affected = set()
    for name, (src, deps) in nodes.items():
        if route.source_tree(src.parent) != before[name] or affected.intersection(deps):
            affected.add(name)
    if "application_scheduler" not in affected or (phase == "complete" and TOP not in affected):
        raise ValueError("missing staged receipt history source")
    return parent, nodes, counts, [n for n in nodes if n in affected], pins, files


def prepared_pins(nodes, counts, changed, trees):
    if route.sha(PARENTS) != PARENT_PIN:
        raise ValueError("different receipt-history parent manifest")
    manifest = json.loads(PARENTS.read_bytes())
    if manifest["predecessor_sha256"] != PIN or set(manifest["parents"]) != set(changed) - {TOP}:
        raise ValueError("different receipt-history parent closure")
    pins = {}
    for name, row in manifest["parents"].items():
        if (row["verified"] != counts[name] or row["dependencies"] != list(nodes[name][1])
                or row["source_tree_sha256"] != trees[name]
                or set(row["exports_sha256"]) != {name + ".vir", "lib" + name + ".rlib"}):
            raise ValueError("different receipt-history parent " + name)
        pins.update(row["exports_sha256"])
    return pins


source_hashes = previous.source_hashes


def replay(work, phase, supplied, prepared=False):
    parent, nodes, counts, changed, pins, files = stage(work, phase)
    verus = route.qualified_tools(parent)
    trees = identity.tree_manifest(nodes, changed)
    if phase == "parents":
        files = []
    sources = source_hashes(files)
    if prepared:
        pins.update(prepared_pins(nodes, counts, changed, trees))
    with ThreadPoolExecutor(max_workers=2) as pool:
        cargo = None if phase == "parents" else pool.submit(route.cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        identity.verify(work, nodes, counts, [TOP] if prepared else changed, verus, supplied, pins)
        packages = cargo.result() if cargo else None
    if identity.tree_manifest(nodes, changed) != trees or source_hashes(files) != sources:
        raise ValueError("a receipt-history proof input changed during qualification")
    if phase == "parents":
        return {"predecessor_sha256": PIN, "parents": previous.parent_rows(work, nodes, counts, changed, trees)}
    return {"predecessor_sha256": PIN, "receipt_cell_inventory_sha256": INVENTORY_PIN, "verified": counts, "qualified_affected": {n: counts[n] for n in changed},
            "new_trees_sha256": trees, "dependency_closure": route.previous.joint.inputs(nodes),
            "source_sha256": sources, "ordinary_cargo_target": TOP, "ordinary_cargo_check_registry": packages,
            **{key: parent[key] for key in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--phase", choices=("parents", "complete"), default="complete")
    cache = cli.add_mutually_exclusive_group()
    cache.add_argument("--exports", type=Path, help="qualified unchanged imports of the registered receipt law")
    cache.add_argument("--qualified-parents", type=Path, help="qualified receipt-history parents")
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if args.qualified_parents and args.phase != "complete":
        cli.error("--qualified-parents applies only to the complete route")
    params = args.phase, args.qualified_parents or args.exports, bool(args.qualified_parents)
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), *params)
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), *params)
    print(json.dumps(result, indent=2, sort_keys=True))
