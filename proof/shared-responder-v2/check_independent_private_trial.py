#!/usr/bin/env python3
"""Check actual CLI prompt calls and independently scheduled original/private application returns."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path

import check_late_private_recipient as previous
import stage_independent_private as independent

HERE = Path(__file__).resolve().parent
joint = previous.joint
tools = previous.tools
BASE = previous.HERE / "late-private-recipient-evidence.json"
BASE_PIN = "6d7f717f77021c530a2eed1a29214c15d886d43ed238bc0d53fd3d7cad844ef5"
MANIFEST = HERE / "late-private-qualified-exports.json"
MANIFEST_PIN = "e63240ddb102946d355c67e4dc06a92b20932344076d5e704de9d5a404e36ee5"
CLI = HERE / "cli_input.rs"
CALLER = HERE / "cli_private_trial.rs"
CLI_DEPS = ("confined_boundary", "confined_inference", "owned_application")
NEW = ("cli_input", independent.CRATE)


def stage(work):
    record = joint.public.model.parent.parent.parent.parent.cut.receipt(BASE, BASE_PIN)
    retry, left, right, nodes = previous.stage(work)
    expected = dict(retry["verified"])
    expected.update(previous.legacy_counts(retry))
    expected["owned_application"] += previous.late.ADDED_BODIES + previous.ORIGIN_BODIES
    pub, old = previous.sources(nodes, left, right)
    if (record["verified"] != expected or record["dependency_closure"] != joint.inputs(nodes)
            or record["verified_public_trees_sha256"] != pub or record["verified_private_sources_sha256"] != old
            or record["predecessor_sha256"] != previous.PIN):
        raise ValueError("different qualification for the delayed private recipient")
    folder = work / NEW[0]
    folder.mkdir()
    cli = folder / CLI.name
    shutil.copyfile(CLI, cli)
    nodes[NEW[0]] = (cli, CLI_DEPS)
    independent.attach(work, nodes)
    root, deps = nodes[independent.CRATE]
    if "pub mod cli_private_trial;" in root.read_text():
        raise ValueError("duplicated concrete CLI caller")
    root.write_text(root.read_text() + "\npub mod cli_private_trial;\n")
    shutil.copyfile(CALLER, root.with_name(CALLER.name))
    nodes[independent.CRATE] = (root, (*deps, NEW[0]))
    return record, nodes


def compile_cached(work, nodes, counts, verus, given):
    manifest = json.loads(MANIFEST.read_bytes())
    required = {f for n in nodes if n not in NEW for f in (n + ".vir", "lib" + n + ".rlib")}
    if joint.sha(MANIFEST) != MANIFEST_PIN or set(manifest) != required:
        raise ValueError("different prior binary manifest")
    exports = work / "exports"
    exports.mkdir()
    for filename, digest in manifest.items():
        out = exports / filename
        shutil.copyfile(given / filename, out)
        if joint.sha(out) != digest:
            raise ValueError("different previous qualification for " + filename)
    for name in NEW:
        root, deps = nodes[name]
        flags = tools.returned.parent.tools.verify_flags(verus, exports, name, deps)
        actual = tools.base.strict([*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), root], work)
        if actual != counts[name]:
            raise ValueError("different proof count for " + name)


def controls(work, nodes, verus):
    cases = (
        *independent.CONTROLS,
        ("poll_original_cli_on_a_wire_only_turn", CALLER.name, "cli_private_trial", "poll_inputs",
         "let old_return=if poll_old", "let old_return=if poll_wire"),
        ("poll_the_cli_on_a_different_socket", CALLER.name, "cli_private_trial", "poll_inputs",
         "late::prompt(application,socket,wire_input)", "late::prompt(application,socket^1,wire_input)"),
    )
    rejected = []
    root, deps = nodes[independent.CRATE]
    flags = tools.returned.parent.tools.verify_flags(verus, work / "exports", independent.CRATE, deps)
    for name, filename, module, method, before, after in cases:
        if name in rejected:
            raise ValueError("duplicate control " + name)
        directory = work / name
        shutil.copytree(root.parent, directory)
        src = directory / filename
        src.write_text(joint.private.stage.once(src.read_text(), before, after))
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        code, log = tools.base.checked([*flags, *scope, "--verify-function", method, directory / root.name], directory)
        (directory / "verus.log").write_text(log)
        reason = "assertion failed|(?:pre|post)condition not satisfied|constructed value may fail to meet its declared type invariant|value may fail to meet its declared type invariant after assignment"
        if (code != 1 or not re.search(r"^error: (" + reason + r")\n\s*--> [^\n]*" + re.escape(filename) + ":", log, re.M)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|panicked|internal error|error\[E", log, re.I)):
            raise ValueError("different source rejection " + name + "\n" + log)
        rejected.append(name)
    return sorted(rejected)


def ordinary(work, nodes, packages):
    used = joint.ordinary(work, nodes, packages)
    cargo = work / "cargo"
    # The production crate gates prompt and stdout on its dependency-free client-io feature.
    if tomllib.loads((joint.ROOT / "tee/boundary/Cargo.toml").read_text())["features"]["client-io"] != []:
        raise ValueError("different client-io feature definition")
    boundary = cargo / "confined_boundary/Cargo.toml"
    boundary.write_text(boundary.read_text() + '\n[features]\nclient-io=[]\n')
    manifest = cargo / "cli_input/Cargo.toml"
    dep = 'confined_boundary={path="../confined_boundary"}'
    manifest.write_text(joint.private.stage.once(manifest.read_text(), dep, 'confined_boundary={path="../confined_boundary",features=["client-io"]}'))
    process = subprocess.run(["cargo", "check", "--quiet", "--offline", "--locked", "--release", "-p", independent.CRATE],
                             cwd=cargo, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if process.returncode:
        raise ValueError(process.stdout)
    return used


def replay(work, supplied):
    record, nodes = stage(work)
    verus = previous.qualified_tools(record)
    counts = {**record["verified"], NEW[0]: 6, independent.CRATE: independent.BODIES + 1}
    original = {n: tools.sources.source_tree(nodes[n][0].parent) for n in NEW}
    with ThreadPoolExecutor(max_workers=2) as jobs:
        cargo = jobs.submit(ordinary, work, nodes, record["ordinary_cargo_check_registry"])
        if supplied is None:
            tools.returned.verify(work, nodes, verus, counts)
        else:
            compile_cached(work, nodes, counts, verus, supplied)
        rejected = controls(work, nodes, verus)
        packages = cargo.result()
    if original != {n: tools.sources.source_tree(nodes[n][0].parent) for n in NEW}:
        raise ValueError("the new source changed while verifying")
    files = (Path(__file__), BASE, MANIFEST, CLI, CALLER, *independent.INPUTS)
    return {
        "predecessor_sha256": BASE_PIN, "verified": counts, "new_proofs": {n: counts[n] for n in NEW},
        "new_trees_sha256": original, "dependency_closure": joint.inputs(nodes), "rejected_changes": rejected,
        "ordinary_cargo_target": independent.CRATE, "ordinary_cargo_check_registry": packages,
        "source_sha256": {**{"proof/shared-responder-v2/" + f.name: joint.sha(f) for f in files},
                            "tee/boundary/Cargo.toml": joint.sha(joint.ROOT / "tee/boundary/Cargo.toml")},
        **{k: record[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "issued_game_sha256")},
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--exports", type=Path, help="exact binary exports from the delayed-recipient qualification")
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if args.work:
        args.work.mkdir()
        out = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as temp:
            out = replay(Path(temp), args.exports)
    print(json.dumps(out, indent=2, sort_keys=True))
