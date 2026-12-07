#!/usr/bin/env python3
"""Verify the two addressed receipt writers and their independently scheduled private returns."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_prompt_read_cuts as previous
import stage_mixed_observer as observer
import stage_mixed_receipt as writers
import stage_receipt_origin as origin

HERE = Path(__file__).resolve().parent
BASE = previous.HERE / "prompt-read-cuts-evidence.json"
PIN = "2347ab8e102ea3ce3bb676b25355c741723eba036f1609450012f990deec752e"
CRATE = "mixed_receipt"
NEW_BODIES = 14
ORIGIN = HERE / "receipt_origin.rs"
joint = previous.previous.joint
tools = previous.previous.tools
PARENTS = HERE / "mixed-receipt-parent-exports.json"
PARENT_PIN = "626369c8c990745ad1c6e12933e7596615d879caf084cae1213b512a3c55de9d"
INPUTS = (Path(__file__), PARENTS, *writers.INPUTS, *observer.INPUTS, Path(origin.__file__), ORIGIN)

def stage(work):
    record = joint.public.model.parent.parent.parent.parent.cut.receipt(BASE, PIN)
    prior, nodes = previous.stage(work)
    counts = dict(prior["verified"])
    counts[previous.CLI] += 7
    if (record["predecessor_sha256"] != previous.PIN or record["verified"] != counts
            or record["dependency_closure"] != joint.inputs(nodes)
            or record["new_trees_sha256"] != previous.source_trees(nodes)):
        raise ValueError("different prompt read checkpoint")
    for name, digest in record["source_sha256"].items():
        if joint.sha(previous.ROOT / name) != digest:
            raise ValueError("different predecessor input " + name)
    writers.legacy(nodes["application_scheduler"][0])
    origin.legacy(nodes["application_scheduler"][0])
    writers.application(nodes["owned_application"][0])
    observer.activate_status(nodes)
    root = work / CRATE / "mixed_receipt.rs"
    root.parent.mkdir()
    shutil.copyfile(writers.FILES[-1], root)
    observer.attach(root)
    shutil.copyfile(ORIGIN, root.with_name(ORIGIN.name))
    root.write_text(root.read_text()+"\npub mod receipt_origin;\n")
    nodes[CRATE] = (root, (*nodes["independent_private"][1], "independent_private"))
    return record, nodes

def affected(nodes):
    changed = {"application_scheduler", "owned_application", "independent_private", CRATE}
    for name, (_, dependencies) in nodes.items():
        if changed.intersection(dependencies):
            changed.add(name)
    return [name for name in nodes if name in changed]

def compile_graph(work, nodes, expected, verus, supplied, reuse_parents):
    if not supplied:
        return tools.returned.verify(work, nodes, verus, expected)
    ex = work / "exports"
    ex.mkdir()
    changed = affected(nodes)
    catalog = previous.previous.MANIFEST
    if joint.sha(catalog) != previous.previous.MANIFEST_PIN:
        raise ValueError("different qualified dependency manifest")
    pins = json.loads(catalog.read_bytes())
    if reuse_parents:
        if joint.sha(PARENTS) != PARENT_PIN:
            raise ValueError("different receipt writer parent manifest")
        parent_record = json.loads(PARENTS.read_bytes())
        rows = parent_record["parents"]
        if parent_record["predecessor_sha256"] != PIN or set(rows) != set(changed) - {CRATE}:
            raise ValueError("different receipt writer parent graph")
        for name, parent in rows.items():
            src, dependencies = nodes[name]
            filenames = {name + ".vir", "lib" + name + ".rlib"}
            if (parent["verified"] != expected[name] or parent["dependencies"] != list(dependencies)
                    or parent["source_tree_sha256"] != tools.sources.source_tree(src.parent)
                    or set(parent["exports_sha256"]) != filenames):
                raise ValueError("different checked parent for " + name)
            pins.update(parent["exports_sha256"])
        changed = [CRATE]
    used = {}
    for name in nodes:
        if name in changed:
            continue
        for f in (name + ".vir", "lib" + name + ".rlib"):
            try:
                os.link((supplied / f).resolve(strict=True), ex / f)
            except OSError:
                shutil.copyfile(supplied / f, ex / f)
            if joint.sha(ex / f) != pins[f]:
                raise ValueError("unqualified dependency " + f)
            used[f] = pins[f]
    for name in changed:
        root, deps = nodes[name]
        flags = tools.returned.parent.tools.verify_flags(verus, ex, name, deps)
        count = tools.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
        if count != expected[name]:
            raise ValueError(f"{name} reported {count} instead of {expected[name]}")
    if any(joint.sha(ex / f) != code for f, code in used.items()):
        raise ValueError("a reused input changed")

def cargo(work, nodes, packages):
    selected = previous.ordinary(work, nodes, packages)
    invocation = ["cargo", "check", "--quiet", "--offline", "--locked", "--release", "--message-format=json", "-p", CRATE]
    proc = subprocess.run(invocation, cwd=work / "cargo", text=True, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    paths = [
        Path(msg["target"]["src_path"]).resolve()
        for row in proc.stdout.splitlines() if (msg := json.loads(row)).get("reason") == "compiler-artifact"
        and msg["target"]["name"] == CRATE and "lib" in msg["target"]["kind"]
    ]
    if paths != [nodes[CRATE][0].resolve()]:
        raise ValueError("the ordinary build did not check the staged mixed receipt")
    return selected

CASES = (
    ("expose_the_private_registrar_slot", "mixed_receipt.rs", None, "original", "io.write(public_address,offered)", "io.write(wire,offered)"),
    ("clear_the_publicly_written_original_receipt", "mixed_receipt.rs", None, "original", "address:public_address,offered,raw,bytes}", "address:public_address,offered,raw,bytes:Vec::new()}"),
    ("retry_a_terminal_v2_write_error", "mixed_receipt.rs", None, "v2", "RawWrite::Error(_)=>{app.returned(socket,Output::Receipt,false);Vec::new()}",
     "RawWrite::Error(_)=>Vec::new()"),
    ("accept_the_failed_v2_flush", "mixed_receipt.rs", None, "v2", "app.returned(socket,Output::Receipt,raw.is_ok());", "app.returned(socket,Output::Receipt,true);"),
)

def controls(work, nodes, verus, cases):
    root, deps = nodes[CRATE]
    flags = tools.returned.parent.tools.verify_flags(verus, work / "exports", CRATE, deps)
    rejected = []
    for label, filename, module, method, before, after in cases:
        where = work / label
        shutil.copytree(root.parent, where)
        target = where / filename
        target.write_text(writers.once(target.read_text(), before, after))
        module_flag = ["--verify-only-module", module] if module else ["--verify-root"]
        code, log = tools.base.checked([*flags, *module_flag, "--verify-function", method, where / root.name], where)
        (where / "verus.log").write_text(log)
        diag = r"^error: (?:assertion failed|(?:pre|post)condition not satisfied)\n\s*--> [^\n]*" + re.escape(filename) + r":\d+:\d+"
        if (code != 1 or not re.search(diag, log, re.M)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|panicked|internal error|error\[E", log, re.I)):
            raise ValueError("different source rejection " + label + "\n" + log)
        rejected.append(label)
    return sorted(rejected)

def replay(work, supplied, reuse_parents):
    record, nodes = stage(work)
    verus = previous.previous.previous.qualified_tools(record)
    previous_counts = record["verified"]
    expected = {**previous_counts, CRATE: NEW_BODIES}
    expected["application_scheduler"] += 5
    expected["owned_application"] += 2
    expected["independent_private"] += 1
    names = affected(nodes)
    trees = {name: tools.sources.source_tree(nodes[name][0].parent) for name in names}
    with ThreadPoolExecutor(max_workers=2) as jobs:
        ordinary = jobs.submit(cargo, work, nodes, record["ordinary_cargo_check_registry"])
        compile_graph(work, nodes, expected, verus, supplied, reuse_parents)
        rejected = controls(work, nodes, verus, (*CASES, *observer.CASES, *origin.CASES))
        packages = ordinary.result()
    if trees != {name: tools.sources.source_tree(nodes[name][0].parent) for name in names}:
        raise ValueError("changed mixed receipt source while checking")
    return {
        "predecessor_sha256": PIN, "verified": expected, "qualified_affected": {n: expected[n] for n in names},
        "new_trees_sha256": trees, "dependency_closure": joint.inputs(nodes), "rejected_changes": rejected,
        "ordinary_cargo_target": CRATE, "ordinary_cargo_check_registry": packages,
        "source_sha256": {"proof/shared-responder-v2/" + p.name: joint.sha(p) for p in (*INPUTS, BASE)},
        **{k: record[k] for k in ("tools_sha256","rustc_sha256","public_checkpoint_sha256","issued_game_sha256")},
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--exports", type=Path, help="authenticated unchanged dependency exports from the prerequisite graph")
    sources.add_argument("--qualified-parents", type=Path, help="verified receipt-writer parents; recheck only their mixed public/private child")
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.work is None:
        with tempfile.TemporaryDirectory() as folder:
            receipt = replay(Path(folder), args.qualified_parents or args.exports, bool(args.qualified_parents))
    else:
        args.work.mkdir()
        receipt = replay(args.work.resolve(), args.qualified_parents or args.exports, bool(args.qualified_parents))
    print(json.dumps(receipt, sort_keys=True, indent=2))
