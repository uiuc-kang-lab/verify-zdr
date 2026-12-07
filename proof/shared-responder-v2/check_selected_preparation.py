#!/usr/bin/env python3
"""Replay the admission bound for a full selected-model preparation on the joined anonymous route."""
import argparse
import json
import re
import shutil
import sys
import tempfile
from pathlib import Path

import check_anonymous_responder_link as joined
import selected_preparation_vectors as vectors
import stage_selected_admission as admission

HERE = Path(__file__).resolve().parent
PRIOR = joined.HERE / "anonymous-responder-link-evidence.json"
PIN = "1aaa346405e0dda80dc810f999cd7519dbe7b27421b795f42e0247297bd695a0"
model = joined.parent
tools = model.previous

TERMS_DIR = joined.HERE / "issued_terms"
TERMS_RECEIPT = TERMS_DIR / "evidence.json"
TERMS_PIN = "f30266f587dc4a0df6a190bb774c738c6c69c3d27b7bb6c0cd06276326c4dfc2"
sys.path.insert(0, str(TERMS_DIR))
import stage_issued_terms as terms


def attach_terms(work, entries, record):
    if tools.base.sha(TERMS_RECEIPT) != TERMS_PIN:
        raise ValueError("different original responder term receipt")
    archived = json.loads(TERMS_RECEIPT.read_bytes())
    if (Path(terms.__file__).resolve() != TERMS_DIR / "stage_issued_terms.py"
            or terms.checks.HERE != TERMS_DIR or terms.reify.HERE != TERMS_DIR
            or archived["game_sha256"] != record["issued_game_sha256"]
            or archived["receipts_sha256"][PRIOR.name] != PIN
            or archived["verification"] != {"verified": 5, "errors": 0}
            or archived["tools_sha256"] != record["tools_sha256"]
            or archived["rustc_sha256"] != record["rustc_sha256"]):
        raise ValueError("different original term predecessor, verifier or game")
    if any(tools.base.sha(TERMS_DIR / name) != expected for name, expected in archived["qualifier_sha256"].items()):
        raise ValueError("changed original term lowering or proof")
    if any(tools.base.sha(joined.HERE / name) != expected for name, expected in archived["source_sha256"].items()):
        raise ValueError("changed authenticated responder input")
    terms.attach(work, entries, tools.joined.ROOT)
    path, _ = entries[terms.CRATE]
    if tools.base.sha(path) != archived["proof_sha256"]:
        raise ValueError("the reified original game generated a different proof article")


def digests(work, entries):
    trees = joined.digests(work, entries)
    trees[terms.CRATE] = tools.sources.source_tree(entries[terms.CRATE][0].parent)
    return trees


def stage(work):
    record = model.parent.parent.parent.parent.cut.receipt(PRIOR, PIN)
    prior, entries = joined.stage(work)
    if (joined.expected(prior) != record["verified"]
            or joined.digests(work, entries) != record["verified_trees_sha256"]
            or {n: list(ds) for n, (_, ds) in entries.items()} != record["dependency_closure"]):
        raise ValueError("different joined responder predecessor")
    admission.attach(entries)
    attach_terms(work, entries, record)
    return record, entries


def expected(record):
    counts = dict(record["verified"])
    for name in ("query_driver", "wire_origin", "run_custody", "owned_application"):
        counts[name] += 1
    counts[terms.CRATE] = 5
    return counts


def reject(work, entries, verus):
    rejected = []
    for name, crate, filename, module, method, old, new in admission.CONTROLS:
        root, deps = entries[crate]
        flags = tools.returned.parent.tools.verify_flags(verus, work / "exports", crate, deps)
        directory = work / name
        shutil.copytree(root.parent, directory)
        target = directory / filename
        initial = target.read_text()
        if initial.count(old) != 1 or name in rejected:
            raise ValueError("ambiguous control " + name)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        target.write_text(initial.replace(old, new))
        code, output = tools.base.checked([*flags, *scope, "--verify-function", method, directory / root.name], directory)
        if (code == 0 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
                or not re.search(r"--> [^\n]*" + re.escape(filename) + r":\d+:\d+", output)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", output, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|internal error|panicked|error\[E", output, re.I)):
            raise ValueError("unexpected control result " + name + "\n" + output)
        rejected.append(name)
    return sorted(rejected)


def native_stage(work):
    # Authenticate the joined source before adapting the original executable fixture.
    record = model.parent.parent.parent.parent.cut.receipt(PRIOR, PIN)
    _, entries = model.stage(work)
    joined.link.attach(work, entries)
    if joined.digests(work, entries) != record["verified_trees_sha256"]:
        raise ValueError("different native responder predecessor")
    admission.attach(entries)
    # The fixture calls owned_application::anonymous and has I's ordinary Cargo graph.
    # The standalone joined theorem is part of the strict graph.
    del entries[joined.link.CRATE]
    model.parent.parent.parent.attach_native(entries)
    return entries


def native_digests(work, entries):
    trees = model.source_hashes(work, entries)
    for name in entries.keys() - trees.keys():
        trees[name] = tools.sources.source_tree(entries[name][0].parent)
    return trees


def native(work, weights):
    entries = native_stage(work)
    exercised = native_digests(work, entries)
    _, packages = tools.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    registry = tools.sources.previous.epoch.registry
    locked = registry(cargo / "Cargo.lock")
    model.parent.parent.parent.parent.parent.callback.native_manifest(cargo)
    src = cargo / "vectors.rs"
    src.write_text(vectors.fixture(model.fixture()))
    command = tools.joined.issuer.command
    exe = cargo / "target/release/measured-handshake-vectors"
    build = ["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", exe.name]
    command(build, cargo)
    if registry(cargo / "Cargo.lock") != locked or len(locked) != packages:
        raise ValueError("different native registry package set")
    command([*build, "--locked"], cargo)
    lines = command([exe, weights], cargo).splitlines()
    old = model.parent.parent.parent.parent.cut.receipt(joined.PREDECESSOR, joined.PIN)
    if (packages != old["registry_packages"] or lines.count(vectors.EXPECTED) != 1
            or [line for line in lines if line != vectors.EXPECTED] != old["native_execution"]
            or exercised != native_digests(work, entries)):
        raise ValueError("different native model-preparation replay")
    return {"exercised_trees_sha256": exercised, "registry_packages": packages,
            "native_fixture_sha256": tools.base.sha(src), "native_execution": lines}


def evidence(record, entries, checks, rejected, trees, executed):
    files = (Path(__file__), PRIOR, *admission.INPUTS, *vectors.INPUTS)
    inputs = {"proof/shared-responder-v2/" + f.name: tools.base.sha(f) for f in files}
    archive = json.loads(TERMS_RECEIPT.read_bytes())
    for name, expected in archive["qualifier_sha256"].items():
        inputs["proof/shared-responder-v2/issued_terms/" + name] = expected
    inputs["proof/shared-responder-v2/issued_terms/evidence.json"] = TERMS_PIN
    return {
        "predecessor_sha256": PIN, "verified": checks, "verified_trees_sha256": trees,
        "rejected_changes": rejected, **executed,
        "dependency_closure": {name: list(ds) for name, (_, ds) in entries.items()},
        "source_sha256": inputs, "issued_terms_evidence_sha256": TERMS_PIN,
        "issued_terms_article_sha256": tools.base.sha(entries[terms.CRATE][0]),
        **{k: record[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "issued_game_sha256", "native_trees_sha256")},
    }


def replay(work, weights):
    record, entries = stage(work)
    verus, _ = tools.tools_and_checkpoint(work, weights, record)
    counts = tools.returned.verify(work, entries, verus, expected(record))
    trees = digests(work, entries)
    rejected = reject(work, entries, verus)
    if digests(work, entries) != trees:
        raise ValueError("a control changed the qualified source")
    runtime = work / "runtime"
    runtime.mkdir()
    return evidence(record, entries, counts, rejected, trees, native(runtime, weights))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, required=True)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), args.weights.resolve())
    print(json.dumps(result, sort_keys=True, indent=2))
