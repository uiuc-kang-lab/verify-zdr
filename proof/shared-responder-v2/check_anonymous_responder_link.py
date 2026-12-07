#!/usr/bin/env python3
"""Replay the selected responder and its addressed physical return through both record services."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

import check_anonymous_application as parent
import stage_anonymous_responder_link as link

HERE = Path(__file__).resolve().parent
PREDECESSOR = HERE / "anonymous-application-evidence.json"
PIN = "49ced2ebc91732218423386c62ef2e40299ab1e782d51e45dc76bcf0d0a0d256"
previous = parent.previous
ORIGIN = parent.parent.origin.CRATE


def stage(work, *, native=False):
    if previous.base.sha(PREDECESSOR) != PIN:
        raise ValueError("different anonymous application receipt")
    record = json.loads(PREDECESSOR.read_text())
    for relative, digest in record["source_sha256"].items():
        if previous.base.sha(previous.joined.ROOT / relative) != digest:
            raise ValueError("different recorded input " + relative)
    prior, entries = parent.stage(work)
    closure = parent.closure(entries)
    if (
        parent.source_hashes(work, entries) != record["verified_trees_sha256"]
        or parent.expected(prior, entries) != record["verified"]
        or {n: list(ds) for n, (_, ds) in closure.items()} != record["dependency_closure"]
        or previous.sources.source_tree(entries[ORIGIN][0].parent) != prior["verified_trees_sha256"][ORIGIN]
        or prior["verified"][ORIGIN] != 15
    ):
        raise ValueError("different authenticated anonymous application or responder closure")
    link.attach(work, entries)
    if native:
        parent.parent.parent.parent.attach_native(entries)
    names = (*closure, ORIGIN, link.CRATE)
    return record, {n: entries[n] for n in names}


def digests(work, entries):
    trees = parent.source_hashes(work, entries)
    for name in (ORIGIN, link.CRATE):
        trees[name] = previous.sources.source_tree(entries[name][0].parent)
    return trees


def controls(work, entries, verus):
    root, deps = entries[link.CRATE]
    actual = root.read_text()
    flags = previous.returned.parent.tools.verify_flags(verus, work / "exports", link.CRATE, deps)
    labels = []
    semantic = r"^error: (?:assertion failed|(?:pre|post)condition not satisfied)\n\s*--> [^\n]*anonymous_responder_link\.rs:"
    result = r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$"
    for label, crate, name, module, method, old, new in link.CONTROLS:
        if crate != link.CRATE or name != root.name or module is not None or actual.count(old) != 1 or label in labels:
            raise ValueError("ambiguous bridge control " + label)
        directory = work / label
        directory.mkdir()
        source = directory / root.name
        source.write_text(actual.replace(old, new))
        code, log = previous.base.checked([*flags, "--verify-root", "--verify-function", method, source], directory)
        if (
            not code or not re.search(semantic, log, re.M) or not re.search(result, log, re.M)
            or re.search(r"timed? ?out|rlimit|resource limit|internal error|panicked|error\[E", log, re.I)
        ):
            raise ValueError("different semantic rejection for " + label + "\n" + log)
        labels.append(label)
    return sorted(labels)


def ordinary(work, rustc, verus):
    # Rebuild the erased libraries against ordinary vstd. Verifier exports
    # contain additional ghost trait metadata and cannot substitute here.
    from check_run_custody import FEATURES, libraries

    source = work / "ordinary-source"
    source.mkdir()
    _, entries = stage(source, native=True)
    out = work / "plain-rust"
    out.mkdir()
    names = []
    for name, (root, deps) in entries.items():
        if name == "tokenizer_std_specs":
            continue
        deps = [dep for dep in deps if dep != "tokenizer_std_specs"]
        flags = [
            rustc, "--edition=2021", "--crate-type=rlib", "--crate-name", name, "-Awarnings",
            "-L", f"dependency={out}", "-L", f"dependency={verus.parent}",
            "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", out,
            *(FEATURES if name == "confined_inference" else []), *libraries(out, deps), root,
        ]
        subprocess.run(flags, cwd=work, check=True)
        if not (out / ("lib" + name + ".rlib")).is_file():
            raise ValueError("missing ordinary Rust output " + name)
        names.append(name)
    return names


def expected(record):
    return {**record["verified"], ORIGIN: 15, link.CRATE: 5}


def finish(work, record, entries, counts, verus, rustc):
    if expected(record) != counts:
        raise ValueError("different qualified source counts " + repr(counts))
    trees = digests(work, entries)
    # The controls each use an isolated article, and ordinary Rust gets a fresh source tree.
    with ThreadPoolExecutor(max_workers=2) as checks:
        rust = checks.submit(ordinary, work, rustc, verus)
        rejected = controls(work, entries, verus)
        compiled = rust.result()
    if trees != digests(work, entries):
        raise ValueError("the joined source tree changed while verifying")
    files = (Path(__file__), PREDECESSOR, *link.INPUTS)
    inherited = ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "issued_game_sha256", "native_trees_sha256")
    return {
        "predecessor_sha256": PIN, "verified": counts, "verified_trees_sha256": trees,
        "rejected_changes": rejected, "ordinary_rust_compiled": compiled,
        "dependency_closure": {name: list(deps) for name, (_, deps) in entries.items()},
        "source_sha256": {"proof/shared-responder-v2/" + f.name: previous.base.sha(f) for f in files},
        **{key: record[key] for key in inherited},
    }


def replay(work, weights):
    record, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, record)
    counts = previous.returned.verify(work, entries, verus, expected(record))
    return finish(work, record, entries, counts, verus, rustc)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--weights", type=Path, required=True)
    cli.add_argument("--work", type=Path, help="retain the strict exports and ordinary libraries")
    args = cli.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, sort_keys=True, indent=2))
