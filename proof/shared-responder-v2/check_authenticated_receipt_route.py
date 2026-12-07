#!/usr/bin/env python3
"""Qualify the authenticated public stream association at the mixed receipt dispatcher."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_issued_external import receipt
from check_late_private_recipient import qualified_tools
import check_independent_private_trial as independent
import check_mixed_receipt as previous
import stage_authenticated_receipt_route as route

CRATE = "authenticated_receipt_route"
PRIOR = previous.HERE / "mixed-receipt-evidence.json"
PIN = "ccfe4ff58d1ee83e86fd4009a0ed24a6f180ec037d8a626d98a69f9bbe4df4bb"
# The mixed-receipt checker already authenticates all imports of this final crate.
MIXED_EXPORTS = {
    "mixed_receipt.vir": "47f48926fe1149405bde969e2aa9dae7da1f8d7dc92ff8e9d9906ab7525b7a09",
    "libmixed_receipt.rlib": "4a438994f02b4912d09902a3ff104fd73c621868b3c5bbd7401d4891a41b4cfa",
}
PARENTS = Path(__file__).resolve().with_name("receipt-route-parent-exports.json")
PARENT_PIN = "c694c57d2f28a010032b4a7c41754c4064f74e1cca457588782e8b514729b395"
sha = previous.joint.sha
source_tree = previous.tools.sources.source_tree


def qualified_parents(work):
    record = receipt(PRIOR, PIN)
    earlier, nodes = previous.stage(work)
    expected = {**earlier["verified"], previous.CRATE: previous.NEW_BODIES}
    expected["application_scheduler"] += 5
    expected["owned_application"] += 2
    expected["independent_private"] += 1
    changed = previous.affected(nodes)
    trees = {n: source_tree(nodes[n][0].parent) for n in changed}
    if (record["predecessor_sha256"] != previous.PIN or expected != record["verified"]
            or record["dependency_closure"] != previous.joint.inputs(nodes)
            or record["qualified_affected"] != {n: expected[n] for n in changed}
            or record["new_trees_sha256"] != trees):
        raise ValueError("different qualified mixed receipt graph")
    return record, nodes


def stage(work, lower_only=False):
    record, nodes = qualified_parents(work)
    original = {name: source_tree(root.parent) for name, (root, _) in nodes.items()}
    if lower_only:
        for name in route.LOWER:
            route.attach_lower(name, nodes[name][0])
    else:
        route.attach(work, nodes)
    if set(nodes) != set(original) | (set() if lower_only else {CRATE}):
        raise ValueError("unexpected staged route crates")
    changed = {name for name in original if source_tree(nodes[name][0].parent) != original[name]}
    # Some legacy crates share a source directory. Rebuild every crate whose
    # authenticated directory changed, even when its own root was untouched.
    if set(route.LOWER) - changed or set(route.DELTAS) - (changed | {CRATE}):
        raise ValueError("missing declared route additions " + repr(changed))
    deps = previous.joint.inputs(nodes)
    if any(prior_deps != deps[name] for name, prior_deps in record["dependency_closure"].items()):
        raise ValueError("an existing crate changed its dependency list")
    if not lower_only:
        changed.add(CRATE)
    seen = set()
    for name, imports in deps.items():
        if set(imports) - seen:
            raise ValueError("dependency order is invalid at " + name)
        if changed.intersection(imports):
            changed.add(name)
        seen.add(name)
    return record, nodes, [name for name in nodes if name in changed]


def compiled_input_pins(parent):
    legacy = independent.MANIFEST
    if (sha(legacy) != independent.MANIFEST_PIN
            or sha(previous.PARENTS) != previous.PARENT_PIN):
        raise ValueError("different qualified compiler input manifests")
    pins = json.loads(legacy.read_bytes())
    manifest = json.loads(previous.PARENTS.read_bytes())
    if manifest["predecessor_sha256"] != previous.PIN or set(manifest["parents"]) != set(parent["qualified_affected"]) - {previous.CRATE}:
        raise ValueError("different mixed receipt parent export set")
    for name, row in manifest["parents"].items():
        if (row["source_tree_sha256"] != parent["new_trees_sha256"][name]
                or row["verified"] != parent["verified"][name]
                or row["dependencies"] != parent["dependency_closure"][name]
                or set(row["exports_sha256"]) != {name + ".vir", "lib" + name + ".rlib"}):
            raise ValueError("different prior compiled crate " + name)
        pins.update(row["exports_sha256"])
    pins.update(MIXED_EXPORTS)
    if set(pins) != {f for n in parent["verified"] for f in (n + ".vir", "lib" + n + ".rlib")}:
        raise ValueError("prior export manifest does not cover the complete graph")
    return pins


def prepared_pins(nodes, counts, changed):
    if sha(PARENTS) != PARENT_PIN:
        raise ValueError("different qualified receipt-route parent manifest")
    manifest = json.loads(PARENTS.read_bytes())
    if manifest["predecessor_sha256"] != PIN or set(manifest["parents"]) != set(changed) - {CRATE}:
        raise ValueError("different prepared receipt-route closure")
    pins = {}
    for name, row in manifest["parents"].items():
        root, deps = nodes[name]
        files = {name + ".vir", "lib" + name + ".rlib"}
        if (row["verified"] != counts[name] or row["dependencies"] != list(deps)
                or row["source_tree_sha256"] != source_tree(root.parent)
                or set(row["exports_sha256"]) != files):
            raise ValueError("route parent differs from its qualified source " + name)
        pins.update(row["exports_sha256"])
    return pins


def verify(work, nodes, expected, changed, verus, supplied, parent, reuse_parents=False):
    if supplied is None:
        previous.tools.returned.verify(work, nodes, verus, expected)
        return
    pins = compiled_input_pins(parent)
    if reuse_parents:
        pins.update(prepared_pins(nodes, expected, changed))
        changed = [CRATE]
    exports = work / "exports"
    exports.mkdir()
    reused = {}
    for name, (src, deps) in nodes.items():
        if name in changed:
            flags = previous.tools.returned.parent.tools.verify_flags(verus, exports, name, deps)
            actual = previous.tools.base.strict([*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), src], work)
            if expected[name] != actual:
                raise ValueError(f"{name} verified {actual}, expected {expected[name]}")
            print(f"{name} verified {actual}", file=sys.stderr, flush=True)
        else:
            for f in (name + ".vir", "lib" + name + ".rlib"):
                source, target = supplied / f, exports / f
                try:
                    os.link(source.resolve(strict=True), target)
                except OSError:
                    shutil.copyfile(source, target)
                if sha(target) != pins[f]:
                    raise ValueError("different prior compiled dependency " + f)
                reused[f] = pins[f]
    if any(sha(exports / name) != digest for name, digest in reused.items()):
        raise ValueError("an imported artifact changed during verification")


def prepare_parents(work, supplied):
    parent, nodes, changed = stage(work, lower_only=True)
    counts = {n: v + route.DELTAS.get(n, 0) for n, v in parent["verified"].items()}
    verify(work, nodes, counts, changed, qualified_tools(parent), supplied, parent)
    rows = {}
    for name in changed:
        root, deps = nodes[name]
        rows[name] = {"verified": counts[name], "dependencies": list(deps),
                      "source_tree_sha256": source_tree(root.parent),
                      "exports_sha256": {f: sha(work / "exports" / f)
                                         for f in (name + ".vir", "lib" + name + ".rlib")}}
    return {"predecessor_sha256": PIN, "parents": rows}


def cargo(work, nodes, registry):
    packages = previous.cargo(work, nodes, registry)
    args = ["cargo", "check", "--quiet", "--offline", "--locked", "--release", "--message-format=json", "-p", CRATE]
    proc = subprocess.run(args, cwd=work / "cargo", text=True, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    roots = []
    for line in proc.stdout.splitlines():
        event = json.loads(line)
        if event.get("reason") == "compiler-artifact" and event["target"]["name"] == CRATE and "lib" in event["target"]["kind"]:
            roots.append(Path(event["target"]["src_path"]).resolve())
    if roots != [nodes[CRATE][0].resolve()]:
        raise ValueError("Cargo did not compile the staged authenticated receipt route")
    return packages


def input_key(path):
    try:
        relative = path.resolve().relative_to(previous.joint.ROOT.resolve())
    except ValueError:
        relative = None
    if relative is not None and relative.parts[0] != "target":
        return str(relative)
    return "proof/shared-responder-v2/" + path.name


def replay(work, supplied, reuse_parents=False):
    parent, nodes, changed = stage(work)
    verus = qualified_tools(parent)
    counts = dict(parent["verified"])
    for name, delta in route.DELTAS.items():
        counts[name] = counts.get(name, 0) + delta
    if counts.keys() != nodes.keys():
        raise ValueError("incomplete route verification counts")
    trees = {name: source_tree(nodes[name][0].parent) for name in changed}
    files = (Path(__file__), PRIOR, PARENTS, *route.INPUTS)
    sources = {input_key(path): sha(path) for path in files}
    with ThreadPoolExecutor(max_workers=2) as jobs:
        ordinary = jobs.submit(cargo, work, nodes, parent["ordinary_cargo_check_registry"])
        verify(work, nodes, counts, changed, verus, supplied, parent, reuse_parents)
        packages = ordinary.result()
    if any(sha(path) != sources[input_key(path)] for path in files):
        raise ValueError("route staging inputs changed during qualification")
    if trees != {name: source_tree(nodes[name][0].parent) for name in changed}:
        raise ValueError("staged routes changed during qualification")
    return {"predecessor_sha256": PIN, "verified": counts,
            "qualified_affected": {n: counts[n] for n in changed}, "new_trees_sha256": trees,
            "dependency_closure": previous.joint.inputs(nodes),
            "ordinary_cargo_target": CRATE, "ordinary_cargo_check_registry": packages, "source_sha256": sources,
            **{key: parent[key] for key in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    sources = cli.add_mutually_exclusive_group()
    sources.add_argument("--exports", type=Path, help="reuse byte-identical unaffected exports of the mixed receipt graph")
    sources.add_argument("--qualified-parents", type=Path, help="reuse the qualified changed parents and recheck the route crate")
    cli.add_argument("--prepare-parents", action="store_true", help="verify the modified parents and emit their source and export manifest")
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if args.qualified_parents and args.prepare_parents:
        cli.error("--prepare-parents cannot consume prepared receipt-route parents")
    check = prepare_parents if args.prepare_parents else replay
    inputs = (args.exports,) if args.prepare_parents else (args.qualified_parents or args.exports, bool(args.qualified_parents))
    if args.work:
        args.work.mkdir()
        result = check(args.work.resolve(), *inputs)
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = check(Path(directory), *inputs)
    print(json.dumps(result, indent=2, sort_keys=True))
