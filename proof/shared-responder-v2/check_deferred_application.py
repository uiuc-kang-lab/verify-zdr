#!/usr/bin/env python3
"""Replay the V2 first-use comparison and the delivery-gated registered application lane."""
import argparse
import json
from pathlib import Path
import tempfile

import check_peer_delivery as parent
import stage_adaptive_first_use as adaptive
import stage_deferred_delivery as delivery
import stage_deferred_observation as joint
import stage_deferred_vectors as enrolled
import stage_first_use_vectors as vectors
import stage_first_use_writer as writer

HERE = Path(__file__).resolve().parent
PREDECESSOR = HERE / "peer-delivery-evidence.json"
PIN = "b0332003f7fae16834a0c30329fac2d89e4be8c3506b7e22c934bd975753458a"
DELTAS = {"confined_boundary": 3, "issued_outputs": 15, **dict.fromkeys(writer.APPS, 9)}
previous = parent.previous
checked = parent.parent.registered.certified


def stage(work):
    archive = parent.cut.receipt(PREDECESSOR, PIN)
    _, entries = parent.stage(work)
    if checked.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different registered delivery predecessor")
    delivery.attach(entries)
    writer.attach(entries)
    adaptive.attach(entries)
    return archive, entries


def attach_native(entries):
    parent.attach_native(entries)
    vectors.attach_native(entries)
    adaptive.attach_native(entries)


def fixture():
    return enrolled.fixture(adaptive.fixture(vectors.fixture(parent.fixture())))


def native(work, entries, weights, archive):
    prior = json.loads(parent.PREDECESSOR.read_bytes())
    baseline, packages = parent.native(work, entries, weights, prior)
    cargo = work / "cargo"
    if (baseline != archive["native_execution"] or packages != archive["registry_packages"]
            or previous.base.sha(cargo / "vectors.rs") != archive["native_fixture_sha256"]):
        raise ValueError("different registered delivery fixture or native baseline")
    registry = previous.sources.previous.epoch.registry
    pinned = registry(cargo / "Cargo.lock")
    (cargo / "vectors.rs").write_text(fixture())
    command = previous.joined.issuer.command
    binary = cargo / "target/release/measured-handshake-vectors"
    command(["cargo", "build", "--locked", "--offline", "--release", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = command([binary, weights], cargo).strip().splitlines()
    added = (adaptive.EXPECTED, vectors.EXPECTED, enrolled.EXPECTED)
    if (registry(cargo / "Cargo.lock") != pinned or any(lines.count(line) != 1 for line in added)
            or [line for line in lines if line not in added] != baseline):
        raise ValueError("different first-use or enrolled exchange execution")
    return lines, packages


def verification(work, entries, archive, verus, rustc, counts):
    expected = {name: n + DELTAS.get(name, 0) for name, n in archive["verified"].items()}
    if counts != expected:
        raise ValueError("different verified first-use obligations " + repr(counts))
    verified = checked.digests(entries)
    methods, rejected_joint = joint.verify(work, work / "exports", verus)
    rejected = checked.verification_controls(work, entries, verus, (*delivery.CONTROLS, *writer.CONTROLS, *adaptive.CONTROLS))
    if checked.digests(entries) != verified:
        raise ValueError("a verification control changed staged sources")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased service functions")
    return {"verified": counts, "verified_additions": DELTAS, "verified_joint_methods": methods,
            "verified_trees_sha256": verified, "rejected_changes": rejected,
            "rejected_joint_changes": rejected_joint, "erased_production_bodies_sha256": bodies}


def exercise(work, entries, weights, archive):
    attach_native(entries)
    exercised = checked.digests(entries)
    lines, packages = native(work, entries, weights, archive)
    if checked.digests(entries) != exercised:
        raise ValueError("native compilation changed the exercised source")
    return {"exercised_trees_sha256": exercised, "native_execution": lines, "registry_packages": packages,
            "native_fixture_sha256": previous.base.sha(work / "cargo/vectors.rs")}


def evidence(archive, verified, native_run):
    inputs = {Path(__file__), PREDECESSOR, *delivery.INPUTS, *joint.INPUTS, *enrolled.INPUTS,
              *writer.INPUTS, *vectors.INPUTS, *adaptive.INPUTS}
    return {**verified, **native_run,
            "source_sha256": {str(p.relative_to(previous.joined.ROOT)): previous.base.sha(p) for p in inputs},
            **{k: archive[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256",
                                       "native_trees_sha256", "issued_game_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    expected = {name: n + DELTAS.get(name, 0) for name, n in archive["verified"].items()}
    counts = previous.returned.verify(work, entries, verus, expected)
    verified = verification(work, entries, archive, verus, rustc, counts)
    return evidence(archive, verified, exercise(work, entries, weights, archive))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a fresh directory containing the checked sources")
    options = parser.parse_args()
    if options.work:
        options.work.mkdir()
        result = replay(options.work.resolve(), options.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), options.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
