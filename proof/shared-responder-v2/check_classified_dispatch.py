#!/usr/bin/env python3
"""Replay first-flight classification and the registered second-flight write in both V2 dispatchers."""
import argparse
import json
from pathlib import Path
import tempfile

import check_registered_dispatch as registered
import flush_return_ownership as ownership
import stage_classified_callback as callback
import stage_history as history
import stage_scoped_flush as flush

HERE = Path(__file__).resolve().parent
REGISTERED = HERE / "registered-dispatch-evidence.json"
MEMBERSHIP = HERE / "issued-membership-evidence.json"
DELTAS = {"confined_boundary": 2, "issued_outputs": 18, "run_custody": 1,
          **dict.fromkeys(registered.certified.APPS, 5)}
previous = registered.previous


def stage(work):
    pin = previous.returned.parent.stage.sockets.graph.reg.receipt
    archive = pin(REGISTERED, "edd701b1ed3eab3ce8bce42bd8183c3e5f5eab4a5e4571acde63c2226232c2c0")
    if previous.base.sha(MEMBERSHIP) != "dd2939711d395d9d10eb59d5a3f811cb4feb9c5f36f04ac55e31137dad1ebceb":
        raise ValueError("different issued-game membership evidence")
    membership = json.loads(MEMBERSHIP.read_bytes())
    if previous.base.sha(HERE / "check_issued_membership.py") != membership["checker_sha256"]:
        raise ValueError("different issued-game membership checker")
    _, entries = registered.stage(work)
    if registered.certified.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different registered-dispatch source")
    history.attach(entries["issued_outputs"][0])
    callback.attach(entries)
    flush.attach(entries)
    return archive, entries


def attach_native(entries):
    registered.attach_native(entries)
    callback.attach_native(entries)
    flush.attach_native(entries)


def fixture():
    return flush.fixture(callback.fixture(history.fixture(registered.fixture())))


def native(work, entries, weights, archive):
    _, packages = previous.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    registry = previous.sources.previous.epoch.registry
    inherited = registry(cargo / "Cargo.lock")
    if packages != archive["registry_packages"] or len(inherited) != packages:
        raise ValueError("different native fixture package set before classification")
    callback.native_manifest(cargo)
    (cargo / "vectors.rs").write_text(fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    command = previous.joined.issuer.command
    command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    if registry(cargo / "Cargo.lock") != inherited:
        raise ValueError("classifier changed locked registry packages")
    lines = command([binary, weights], cargo).strip().splitlines()
    added = (history.EXPECTED, callback.EXPECTED, flush.EXPECTED)
    if any(lines.count(line) != 1 for line in added) or [line for line in lines if line not in added] != archive["native_execution"]:
        raise ValueError("unexpected classified dispatcher execution " + repr(lines))
    return lines, packages


def finish(work, entries, weights, archive, verus, rustc, counts):
    expected = {name: count + DELTAS.get(name, 0) for name, count in archive["verified"].items()}
    if counts != expected:
        raise ValueError("different classified dispatcher proof counts " + repr(counts))
    verified = registered.certified.digests(entries)
    controls = (*history.CONTROLS, *callback.CONTROLS, *flush.CONTROLS)
    rejected = registered.certified.verification_controls(work, entries, verus, controls)
    if registered.certified.digests(entries) != verified:
        raise ValueError("classified dispatcher controls changed the verified source")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased production functions")
    attach_native(entries)
    exercised = registered.certified.digests(entries)
    lines, packages = native(work, entries, weights, archive)
    cargo = work / "cargo"
    refused = ownership.ownership_controls(work, entries, rustc)
    if (cargo / "vectors.rs").read_text() != fixture() or registered.certified.digests(entries) != exercised:
        raise ValueError("ownership probes changed the exercised dispatcher")
    inputs = {Path(__file__), Path(ownership.__file__), REGISTERED, MEMBERSHIP,
              *history.INPUTS, *callback.INPUTS, *flush.INPUTS}
    hashes = {str(path.relative_to(previous.joined.ROOT)): previous.base.sha(path) for path in inputs}
    return {"verified": counts, "verified_additions": DELTAS, "verified_trees_sha256": verified,
            "exercised_trees_sha256": exercised, "rejected_changes": rejected,
            "rejected_ownership": refused, "native_execution": lines, "registry_packages": packages,
            "native_fixture_sha256": previous.base.sha(cargo / "vectors.rs"),
            "erased_production_bodies_sha256": bodies, "source_sha256": hashes,
            **{key: archive[key] for key in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    expected = {name: count + DELTAS.get(name, 0) for name, count in archive["verified"].items()}
    counts = previous.returned.verify(work, entries, verus, expected)
    return finish(work, entries, weights, archive, verus, rustc, counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, required=True)
    parser.add_argument("--work", type=Path, help="retain a fresh directory with the staged proof, exports and native replay")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
