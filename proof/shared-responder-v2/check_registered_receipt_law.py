#!/usr/bin/env python3
"""Qualify the issued-game and source receipt laws for the registered client."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

import check_registered_receipt_identity as previous

HERE = Path(__file__).resolve().parent
PRIOR = Path(previous.__file__).resolve().with_name("registered-receipt-identity-evidence.json")
PIN = "8bfefaa08b46a9043d3e88982c17e6de2585e7884ea043490c1af9e91c70582a"
TOP = previous.TOP
JOIN = HERE / "registered_game_receipt.rs.in"
HISTORY = HERE / "receipt_game_history.rs.in"
JOINED_BODIES = 5
GAME_PIN = "08da9a3a47c0bad0a272751479c0a23f220dabd7c1c8b44e0ed6a18cc13e5950"


def baseline(work):
    record = previous.prior.receipt(PRIOR, PIN)
    earlier, nodes, counts, changed, pins, files = previous.stage(work, "complete")
    source = {previous.prior.input_key(path): previous.prior.sha(path) for path in files}
    if (record["predecessor_sha256"] != previous.PIN or record["phase"] != "complete"
            or record["verified"] != counts or record["source_sha256"] != source
            or record["qualified_affected"] != {name: counts[name] for name in changed}
            or record["new_trees_sha256"] != previous.tree_manifest(nodes, changed)
            or record["dependency_closure"] != previous.prior.previous.joint.inputs(nodes)):
        raise ValueError("different registered receipt identity proof")
    pins.update(previous.qualified_pins(nodes, counts, changed))
    return record, nodes, pins


PARENTS = HERE / "receipt-law-parent-exports.json"
PARENT_PIN = "1e5d03f909eee90ac0a248da941fc7478b22f427f0f4d4c77887fce4b79fae1a"


def source_hashes(files):
    return {previous.prior.input_key(path): previous.prior.sha(path) for path in files}


def stage(work, phase="complete"):
    import stage_provider_receipt as provider

    parent, nodes, pins = baseline(work)
    before = previous.tree_manifest(nodes, nodes)
    counts = dict(parent["verified"])
    for name in ("application_scheduler", "mixed_receipt"):
        counts[name] += provider.DELTAS[name]
    files = [Path(__file__), PRIOR, *(provider.HERE / path for path in provider.INPUTS)]
    provider.legacy(nodes["application_scheduler"][0])
    provider.mixed(nodes["mixed_receipt"][0])
    if phase == "complete":
        import stage_receipt_game_term as game

        game_receipt = game.HERE / "receipt-game-term-evidence.json"
        if (previous.prior.sha(game_receipt) != GAME_PIN
                or json.loads(game_receipt.read_bytes())["issued_game_sha256"] != parent["issued_game_sha256"]):
            raise ValueError("receipt term does not belong to the qualified issued game")
        root = nodes[TOP][0]
        game.attach(root)
        provider.route(root)
        with root.open("a") as out:
            out.write("\n" + JOIN.read_text() + "\n" + HISTORY.read_text() + "\n")
        files.extend(game.HERE / path for path in game.INPUTS)
        files.extend((JOIN, HISTORY, PARENTS))
        counts[TOP] += game.BODIES + provider.DELTAS[TOP] + JOINED_BODIES
    elif phase == "parents":
        del counts[TOP]
        del nodes[TOP]
    else:
        raise ValueError("unknown stage " + phase)
    affected = set()
    for name, (src, deps) in nodes.items():
        if previous.prior.source_tree(src.parent) != before[name] or affected.intersection(deps):
            affected.add(name)
    if "application_scheduler" not in affected or (phase == "complete" and TOP not in affected):
        raise ValueError("the changed source modules are missing")
    return parent, nodes, counts, [n for n in nodes if n in affected], pins, files


def parent_rows(work, nodes, counts, changed, trees):
    rows = {}
    for name in changed:
        rows[name] = {"verified": counts[name], "dependencies": list(nodes[name][1]), "source_tree_sha256": trees[name],
                      "exports_sha256": {f: previous.prior.sha(work / "exports" / f) for f in (name + ".vir", "lib" + name + ".rlib")}}
    return rows


def prepared_pins(nodes, counts, changed, trees):
    if previous.prior.sha(PARENTS) != PARENT_PIN:
        raise ValueError("different receipt-law parent manifest")
    manifest = json.loads(PARENTS.read_bytes())
    if manifest["predecessor_sha256"] != PIN or set(manifest["parents"]) != set(changed) - {TOP}:
        raise ValueError("different receipt-law parent closure")
    pins = {}
    for name, row in manifest["parents"].items():
        if (row["verified"] != counts[name] or row["dependencies"] != list(nodes[name][1])
                or row["source_tree_sha256"] != trees[name]
                or set(row["exports_sha256"]) != {name + ".vir", "lib" + name + ".rlib"}):
            raise ValueError("different receipt-law parent " + name)
        pins.update(row["exports_sha256"])
    return pins


def replay(work, phase, supplied, prepared=False):
    parent, nodes, counts, changed, pins, files = stage(work, phase)
    verus = previous.prior.qualified_tools(parent)
    trees = previous.tree_manifest(nodes, changed)
    if phase == "parents":
        files = []
    sources = source_hashes(files)
    if prepared:
        pins.update(prepared_pins(nodes, counts, changed, trees))
    with ThreadPoolExecutor(max_workers=2) as pool:
        cargo = None if phase == "parents" else pool.submit(previous.prior.cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        previous.verify(work, nodes, counts, [TOP] if prepared else changed, verus, supplied, pins)
        packages = cargo.result() if cargo else None
    if previous.tree_manifest(nodes, changed) != trees or source_hashes(files) != sources:
        raise ValueError("a receipt-law verification input changed during qualification")
    if phase == "parents":
        return {"predecessor_sha256": PIN, "parents": parent_rows(work, nodes, counts, changed, trees)}
    return {"predecessor_sha256": PIN, "receipt_game_term_sha256": GAME_PIN, "verified": counts, "qualified_affected": {n: counts[n] for n in changed},
            "new_trees_sha256": trees, "dependency_closure": previous.prior.previous.joint.inputs(nodes),
            "source_sha256": sources, "ordinary_cargo_target": TOP, "ordinary_cargo_check_registry": packages,
            **{key: parent[key] for key in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--phase", choices=("parents", "complete"), default="complete")
    cache = cli.add_mutually_exclusive_group()
    cache.add_argument("--exports", type=Path, help="authenticated unchanged imports of the registered receipt identity proof")
    cache.add_argument("--qualified-parents", type=Path, help="authenticated output of the receipt-law parents")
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
