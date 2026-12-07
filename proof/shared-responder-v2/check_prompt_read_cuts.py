#!/usr/bin/env python3
"""Qualify the read-by-read trace of both registered client input recipients."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import check_independent_private_trial as previous
import stage_prompt_read_cuts as refinement

HERE = Path(__file__).resolve().parent
ROOT = previous.joint.ROOT
PRIOR = previous.HERE / "independent-private-trial-evidence.json"
PIN = "24f6d22eaa429d805af1fc34f3d409b3fd6e32068975b7c9b39a8b2d21116370"
PROMPT = ROOT / "tee/boundary/src/prompt.rs"
TEMPLATE = HERE / "prompt_read_cuts.rs.in"
ARTICLE = "prompt_read_cuts.rs"
CLI, APPLICATION = previous.NEW

CASES = (
    ("report_full_buffer_after_consuming_bytes", CLI, ARTICLE, "prompt_read_cuts", "read_to_limit",
     "offered:(dst.len()-used) as nat", "offered:dst.len() as nat"),
    ("overwrite_an_earlier_returned_read", CLI, ARTICLE, "prompt_read_cuts", "read_to_limit",
     "*trace=Ghost(earlier.push(row))", "*trace=Ghost(seq![row])"),
    ("return_eof_on_an_interrupted_read", CLI, ARTICLE, "prompt_read_cuts", "read_to_limit",
     "ReadStep::Interrupted => {},", "ReadStep::Interrupted => {return Ok(Some(used));},"),
    ("erase_the_returned_input_error", CLI, ARTICLE, "prompt_read_cuts", "read_to_limit",
     "ReadStep::Error(e)=>Return::Error(e)", "ReadStep::Error(_)=>Return::Interrupt"),
    ("read_again_into_the_previous_prefix", CLI, ARTICLE, "prompt_read_cuts", "read_to_limit",
     "source.read(&mut dst[used..])", "source.read(dst)"),
    ("lose_the_trace_attached_to_a_reader_event", CLI, "cli_input.rs", None, "Reader::read",
     "traces:Ghost(traces.push(trace@))", "traces:Ghost(traces.push(Seq::empty()))"),
    ("use_an_unreturned_wire_input_event", APPLICATION, "cli_private_trial.rs", "cli_private_trial", "poll_inputs",
     "wire_input.trace_for(wire_input.events().len() as int-1)", "wire_input.trace_for(wire_input.events().len() as int)"),
)


def source_trees(nodes):
    return {name: previous.tools.sources.source_tree(nodes[name][0].parent) for name in previous.NEW}


def stage(work):
    record = previous.joint.public.model.parent.parent.parent.parent.cut.receipt(PRIOR, PIN)
    earlier, nodes = previous.stage(work)
    expected = {**earlier["verified"], CLI: 6, APPLICATION: previous.independent.BODIES + 1}
    predecessor_inputs = (Path(previous.__file__), previous.BASE, previous.MANIFEST, previous.CLI,
                          previous.CALLER, *previous.independent.INPUTS)
    hashes = {"proof/shared-responder-v2/" + path.name: previous.joint.sha(path) for path in predecessor_inputs}
    hashes["tee/boundary/Cargo.toml"] = previous.joint.sha(ROOT / "tee/boundary/Cargo.toml")
    if (record["verified"] != expected or record["new_proofs"] != {name: expected[name] for name in previous.NEW}
            or record["dependency_closure"] != previous.joint.inputs(nodes) or record["new_trees_sha256"] != source_trees(nodes)
            or record["predecessor_sha256"] != previous.BASE_PIN or record["source_sha256"] != hashes):
        raise ValueError("different independent private comparison")
    cli = nodes[CLI][0]
    caller = nodes[APPLICATION][0].with_name(previous.CALLER.name)
    cut = cli.with_name(ARTICLE)
    if cut.exists():
        raise ValueError("prompt read trace already staged")
    new_cli, new_cut, new_caller = refinement.integrate(cli.read_text(), PROMPT.read_text(), TEMPLATE.read_text(), caller.read_text())
    cli.write_text(new_cli)
    cut.write_text(new_cut)
    caller.write_text(new_caller)
    return record, nodes


def cached(work, nodes, counts, verus, supplied):
    # The immutable exports belong to the shared lower graph. Only the two downstream crates are rebuilt.
    manifest = json.loads(previous.MANIFEST.read_bytes())
    names = {file for name in nodes if name not in previous.NEW for file in (name + ".vir", "lib" + name + ".rlib")}
    if previous.joint.sha(previous.MANIFEST) != previous.MANIFEST_PIN or set(manifest) != names:
        raise ValueError("different qualified lower export manifest")
    exports = work / "exports"
    exports.mkdir()
    for name, digest in manifest.items():
        source = supplied / name
        if previous.joint.sha(source) != digest:
            raise ValueError("different lower proof export " + name)
        (exports / name).symlink_to(source.resolve())
    for name in previous.NEW:
        root, deps = nodes[name]
        flags = previous.tools.returned.parent.tools.verify_flags(verus, exports, name, deps)
        actual = previous.tools.base.strict([*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), root], work)
        if actual != counts[name]:
            raise ValueError("different proof count for " + name)
    return manifest


def reject(work, nodes, verus):
    reasons = ("assertion failed|(?:pre|post)condition not satisfied|constructed value may fail to meet its declared type invariant"
               "|value may fail to meet its declared type invariant after assignment|invariant not satisfied at end of loop body")
    outcomes = {}
    for label, crate, filename, module, method, old, new in CASES:
        if label in outcomes:
            raise ValueError("duplicate change " + label)
        root, deps = nodes[crate]
        path = work / label
        shutil.copytree(root.parent, path)
        source = path / filename
        source.write_text(previous.joint.private.stage.once(source.read_text(), old, new))
        flags = previous.tools.returned.parent.tools.verify_flags(verus, work / "exports", crate, deps)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        code, log = previous.tools.base.checked([*flags, *scope, "--verify-function", method, path / root.name], path)
        (path / "verus.log").write_text(log)
        diagnostic = re.search(r"^error: (" + reasons + r")\n\s*--> [^\n]*" + re.escape(filename) + r":\d+:\d+", log, re.M)
        # The selected loop has a separate function-entry proof in addition to its loop body.
        verified = 1 if method == "read_to_limit" else 0
        summary = rf"^verification results:: {verified} verified, 1 errors? \(partial verification with `--verify-\*`\)$"
        if (code != 1 or not diagnostic or not re.search(summary, log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|panicked|internal error|error\[E", log, re.I)):
            raise ValueError("different rejection for " + label + "\n" + log)
        outcomes[label] = {"verified": verified, "errors": 1, "diagnostic": diagnostic[1]}
    return outcomes


def ordinary(work, nodes, registry):
    packages = previous.ordinary(work, nodes, registry)
    cargo = work / "cargo"
    command = ["cargo", "check", "--release", "--offline", "--locked", "--message-format=json", "--quiet"]
    for name in previous.NEW:
        command.extend(("-p", name))
    result = subprocess.run(command, cwd=cargo, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise ValueError("ordinary staged library build failed\n" + result.stdout + result.stderr)
    actual = {}
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message.get("reason") != "compiler-artifact":
            continue
        target = message["target"]
        name = target["name"]
        if name in previous.NEW and "lib" in target["kind"]:
            if name in actual:
                raise ValueError("duplicate Cargo library artifact for " + name)
            actual[name] = Path(target["src_path"]).resolve()
    if actual != {name: nodes[name][0].resolve() for name in previous.NEW}:
        raise ValueError("Cargo did not check both staged libraries: " + str(actual))
    return packages


def checked_proofs(work, nodes, counts, verus, supplied):
    manifest = None
    if supplied is None:
        previous.tools.returned.verify(work, nodes, verus, counts)
    else:
        manifest = cached(work, nodes, counts, verus, supplied)
    return reject(work, nodes, verus), manifest


def replay(work, supplied=None):
    record, nodes = stage(work)
    verus = previous.previous.qualified_tools(record)
    counts = dict(record["verified"])
    counts[CLI] += 7
    original = source_trees(nodes)
    with ThreadPoolExecutor(max_workers=2) as jobs:
        rust = jobs.submit(ordinary, work, nodes, record["ordinary_cargo_check_registry"])
        proof = jobs.submit(checked_proofs, work, nodes, counts, verus, supplied)
        failures = [error for task in (rust, proof) if (error := task.exception()) is not None]
        if failures:
            raise ExceptionGroup("prompt read qualification failed", failures)
        packages = rust.result()
        rejected, manifest = proof.result()
    if source_trees(nodes) != original or (manifest is not None and any(
            previous.joint.sha(work / "exports" / name) != digest for name, digest in manifest.items())):
        raise ValueError("a verified source or imported proof changed during the replay")
    inputs = (PRIOR, Path(__file__), Path(refinement.__file__), TEMPLATE)
    hashes = {"proof/shared-responder-v2/" + file.name: previous.joint.sha(file) for file in inputs}
    hashes[str(PROMPT.relative_to(ROOT))] = previous.joint.sha(PROMPT)
    return {"predecessor_sha256": PIN, "verified": counts, "rechecked": {n: counts[n] for n in previous.NEW},
            "dependency_closure": previous.joint.inputs(nodes), "new_trees_sha256": original, "rejected_changes": rejected,
            "ordinary_cargo_targets": list(previous.NEW), "ordinary_cargo_check_registry": packages, "source_sha256": hashes,
            **{key: record[key] for key in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="qualified lower exports from the delayed-recipient graph")
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports.resolve() if args.exports else None)
    else:
        with tempfile.TemporaryDirectory() as folder:
            result = replay(Path(folder), args.exports.resolve() if args.exports else None)
    print(json.dumps(result, sort_keys=True, indent=2))
