#!/usr/bin/env python3
"""Check separate custody of the registered client and service through their application records."""
import argparse
import hashlib
import os
import json
from pathlib import Path
import tempfile

import check_deferred_application as parent
import stage_separate_client as client
import stage_separate_service as service
import stage_separate_round as server_return
import stage_separate_origin as joined
import stage_separate_vectors as vectors

HERE = Path(__file__).resolve().parent
PREDECESSOR = HERE / "deferred-application-evidence.json"
PIN = "bfc9826b7b8745b2833996bf3de2b5e285acded0ae5cf9ebb662f1f93d52b7f8"
CLOSURE = (*joined.DEPS, joined.CRATE)
previous = parent.previous


def extend(work, entries):
    client.attach(entries)
    service.attach(entries)
    server_return.attach(entries)
    joined.attach(work, entries)


def stage(work):
    archive = parent.parent.cut.receipt(PREDECESSOR, PIN)
    _, entries = parent.stage(work)
    if parent.checked.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different first-use predecessor")
    extend(work, entries)
    return archive, entries


def digests(entries):
    trees = parent.checked.digests(entries)
    trees[joined.CRATE] = previous.sources.source_tree(entries[joined.CRATE][0].parent)
    return trees


def expected(archive):
    changes = {"confined_boundary": 7, "issued_outputs": 1, joined.CRATE: 7}
    return {n: archive["verified"].get(n, 0) + changes.get(n, 0) for n in CLOSURE}


def fixture():
    return joined.fixture(vectors.fixture(parent.fixture()))


def native(work, entries, weights, archive):
    parent.attach_native(entries)
    exercised = digests(entries)
    _, packages = previous.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    registry = previous.sources.previous.epoch.registry
    lock = registry(cargo / "Cargo.lock")
    if len(lock) != packages or packages != archive["registry_packages"]:
        raise ValueError("unexpected dependency set for the separate endpoints")
    # The classification fixture also uses the already locked Dalek crate directly.
    parent.parent.parent.callback.native_manifest(cargo)
    src = fixture()
    (cargo / "vectors.rs").write_text(src)
    binary = cargo / "target/release/measured-handshake-vectors"
    command = previous.joined.issuer.command
    command(["cargo", "build", "--offline", "--release", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    if registry(cargo / "Cargo.lock") != lock:
        raise ValueError("native endpoint fixture changed the pinned registry packages")
    command(["cargo", "build", "--locked", "--offline", "--release", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = command([binary, weights], cargo).strip().splitlines()
    added = (vectors.EXPECTED, joined.EXPECTED)
    if (any(lines.count(line) != 1 for line in added) or [line for line in lines if line not in added] != archive["native_execution"]
            or digests(entries) != exercised):
        raise ValueError("different separate endpoint execution")
    return {"native_execution": lines, "registry_packages": packages, "exercised_trees_sha256": exercised,
            "native_fixture_sha256": previous.base.sha(cargo / "vectors.rs")}


def application_primitives(work, root, rustc, verus):
    from check_retained_wire import base, command, expanded_body, normalized_body
    args = [rustc, "--crate-name", "confined_boundary", "--crate-type", "lib", "--edition=2021",
            "-L", f"dependency={verus.parent}", "--extern", f"vstd={verus.parent}/libvstd.rlib", "-Zunpretty=expanded"]
    observed = []
    for path in (base.BOUNDARY / "lib.rs", root):
        code = command([*args, path], work, os.environ | {"RUSTC_BOOTSTRAP": "1"})
        scope = expanded_body(code, "pub mod composition {")
        hashes = {}
        for name in ("serve", "send_request", "receive_response"):
            body = normalized_body(expanded_body(scope, "pub fn " + name + "<"))
            hashes[name] = hashlib.sha256(body.encode()).hexdigest()
        observed.append(hashes)
    if observed[0] != observed[1]:
        raise ValueError("the staged ordinary application operation differs from production")
    return observed[0]


def verification(work, entries, archive, verus, rustc, counts):
    if counts != expected(archive):
        raise ValueError("different separate endpoint obligations " + repr(counts))
    verified = digests(entries)
    controls = (*client.CONTROLS, *service.CONTROLS, *joined.CONTROLS)
    rejected = parent.checked.verification_controls(work, entries, verus, controls)
    if digests(entries) != verified:
        raise ValueError("a control changed the verified endpoint graph")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different pinned service primitives")
    return {"verified": counts, "verified_trees_sha256": verified, "rejected_changes": rejected,
            "erased_production_bodies_sha256": bodies,
            "erased_application_primitives_sha256": application_primitives(work, entries["confined_boundary"][0], rustc, verus)}


def evidence(archive, checked, run):
    inputs = {Path(__file__), PREDECESSOR, *client.INPUTS, *service.INPUTS, *server_return.INPUTS, *joined.INPUTS, *vectors.INPUTS}
    return {**checked, **run, "source_sha256": {str(p.relative_to(previous.joined.ROOT)): previous.base.sha(p) for p in inputs},
            **{k: archive[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256", "issued_game_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    closure = {k: v for k, v in entries.items() if k in CLOSURE}
    counts = previous.returned.verify(work, closure, verus, expected(archive))
    checked = verification(work, entries, archive, verus, rustc, counts)
    return evidence(archive, checked, native(work, entries, weights, archive))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a fresh directory with the generated source")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
