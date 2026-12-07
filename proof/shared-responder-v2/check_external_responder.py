#!/usr/bin/env python3
"""Replay the external responder comparison on the selected issued game and held service."""
import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
import tempfile

import check_separate_endpoints as parent
import stage_responder_origin as origin
import stage_opaque_challenger as challenger
import opaque_handoff_ownership as custody
import stage_opaque_service as service
import stage_opaque_vectors as vectors

HERE = Path(__file__).resolve().parent
PREDECESSOR = HERE / "separate-endpoints-evidence.json"
PIN = "ce8d32f50e8a71a1745f8c4627c5409797b8529789fca696e3615c4058ec7843"
CLOSURE = (*parent.CLOSURE, origin.CRATE)
previous = parent.previous


def stage(work):
    archive = parent.parent.parent.cut.receipt(PREDECESSOR, PIN)
    _, entries = parent.stage(work)
    if parent.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different separate endpoint predecessor")
    game, _ = challenger.pin()
    if game != archive["issued_game_sha256"]:
        raise ValueError("different issued responder game")
    origin.attach(work, entries)
    service.attach(entries)
    challenger.attach(entries)
    challenger.attach_service(entries)
    return archive, entries


def digests(entries):
    return {**parent.digests(entries),
            origin.CRATE: previous.sources.source_tree(entries[origin.CRATE][0].parent)}


def noise_module(work, root, rustc, verus):
    from check_retained_wire import command, expanded_body, normalized_body
    flags = [rustc, "--crate-name", "confined_boundary", "--crate-type", "lib", "--edition=2021",
             "-L", f"dependency={verus.parent}", "--extern", f"vstd={verus.parent}/libvstd.rlib", "-Zunpretty=expanded"]
    code = command([*flags, root], work, os.environ | {"RUSTC_BOOTSTRAP": "1"})
    ordinary = normalized_body(expanded_body(code, "pub mod noise_nk {"))
    return hashlib.sha256(ordinary.encode()).hexdigest()


def controls():
    return (*origin.CONTROLS, *challenger.CONTROLS, *challenger.PROGRAM_CONTROLS, *service.CONTROLS)


def reject(work, entries, verus):
    labels = []
    for label, crate, filename, module, method, old, new in controls():
        root, deps = entries[crate]
        source = root.with_name(filename)
        positive = source.read_text()
        if positive.count(old) != 1 or label in labels:
            raise ValueError("ambiguous change " + label)
        flags = previous.returned.parent.tools.verify_flags(verus, work / "exports", crate, deps)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        # Mutating a pure specification can invalidate a different proof method.
        # Select that method explicitly and require a semantic diagnostic in its source.
        source.write_text(positive.replace(old, new))
        try:
            code, log = previous.base.checked([*flags, *scope, "--verify-function", method, root], work)
        finally:
            source.write_text(positive)
        semantic = re.search(r"^error: (?:assertion failed|precondition not satisfied|postcondition not satisfied)", log, re.M)
        location = re.search(r"--> [^\n]*" + re.escape(filename) + r":\d+:\d+", log)
        count = re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
        if (not code or not semantic or not location or not count
                or re.search(r"timed? ?out|rlimit|resource limit|internal error|panicked|error\[E", log, re.I)):
            raise ValueError("expected semantic rejection for " + label + "\n" + log)
        labels.append(label)
        print("Rejected " + label, file=sys.stderr, flush=True)
    return sorted(labels)


def verify(work, entries, archive, verus, rustc):
    exports = work / "exports"
    exports.mkdir()
    counts = {}
    for name, (root, deps) in entries.items():
        if name in CLOSURE:
            flags = previous.returned.parent.tools.verify_flags(verus, exports, name, deps)
            counts[name] = previous.base.strict(
                [*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), root], work)
    return finish_verification(work, entries, archive, verus, rustc, counts)


def finish_verification(work, entries, archive, verus, rustc, counts):
    expected = dict(archive["verified"])
    expected["confined_boundary"] += 4
    expected["issued_outputs"] += 32
    expected[origin.CRATE] = 15
    if counts != expected or set(counts) != set(CLOSURE):
        raise ValueError("incomplete external responder proof closure")
    trees = digests(entries)
    rejected = reject(work, entries, verus)
    if digests(entries) != trees:
        raise ValueError("control altered the positive source graph")
    root = entries["confined_boundary"][0]
    bodies = previous.joined.issuer.erased_bodies(work, root, rustc, verus.parent)
    application = parent.application_primitives(work, root, rustc, verus)
    if bodies != archive["erased_production_bodies_sha256"] or application != archive["erased_application_primitives_sha256"]:
        raise ValueError("different executable service or application operation")
    with tempfile.TemporaryDirectory(dir=work) as directory:
        _, source = parent.stage(Path(directory))
        before = noise_module(work, source["confined_boundary"][0], rustc, verus)
    if noise_module(work, root, rustc, verus) != before:
        raise ValueError("responder proof changed the ordinary Noise module")
    return {"erased_noise_module_sha256": before, "verified": counts, "verified_trees_sha256": trees, "rejected_changes": rejected,
            "erased_production_bodies_sha256": bodies, "erased_application_primitives_sha256": application}


def native(work, entries, archive, weights):
    parent.parent.attach_native(entries)
    trees = digests(entries)
    _, packages = previous.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    registry = previous.sources.previous.epoch.registry
    lock = registry(cargo / "Cargo.lock")
    if len(lock) != packages or packages != archive["registry_packages"]:
        raise ValueError("different pinned dependency set")
    parent.parent.parent.parent.callback.native_manifest(cargo)
    source = cargo / "vectors.rs"
    source.write_text(vectors.fixture(parent.fixture()))
    executable = cargo / "target/release/measured-handshake-vectors"
    command = previous.joined.issuer.command
    build = ["cargo", "build", "--offline", "--release", "--target-dir", cargo / "target", "--bin", executable.name]
    command(build, cargo)
    if registry(cargo / "Cargo.lock") != lock:
        raise ValueError("external peer fixture changed the locked registry")
    command([*build, "--locked"], cargo)
    lines = command([executable, weights], cargo).strip().splitlines()
    if lines.count(vectors.EXPECTED) != 1 or [line for line in lines if line != vectors.EXPECTED] != archive["native_execution"]:
        raise ValueError("different native service and peer execution")
    if digests(entries) != trees:
        raise ValueError("the source changed during native replay")
    rustc = Path(command(["rustup", "which", "rustc"], cargo).strip())
    rejected = custody.ownership_controls(work, rustc, executable.parent)
    return {"rejected_native_changes": rejected, "native_execution": lines, "registry_packages": packages, "exercised_trees_sha256": trees,
            "native_fixture_sha256": previous.base.sha(source)}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    checked = verify(work, entries, archive, verus, rustc)
    run = native(work, entries, archive, weights)
    return evidence(archive, checked, run)


def evidence(archive, checked, run):
    files = {Path(__file__), Path(custody.__file__), PREDECESSOR, *origin.INPUTS, *challenger.INPUTS, *service.INPUTS, *vectors.INPUTS}
    return {**checked, **run, "source_sha256": {str(p.relative_to(previous.joined.ROOT)): previous.base.sha(p) for p in files},
            **{k: archive[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a fresh directory with the staged source and verifier exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
