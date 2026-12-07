#!/usr/bin/env python3
"""Check the V2 registered writer, physical delivery cursor, peer finish and issued-game cut together."""
import argparse
import json
from pathlib import Path
import tempfile

import check_classified_dispatch as parent
import check_issued_delivery_cut as cut
import stage_peer_publication as publication
import stage_peer_vectors as vectors
import stage_registered_delivery_observation as observation
import stage_registered_peer_reader as reader

HERE = Path(__file__).resolve().parent
PREDECESSOR = HERE / "classified-dispatch-evidence.json"
previous = parent.previous
DELTAS = {"confined_boundary": 1, "issued_outputs": 14, **dict.fromkeys(publication.APPS, 6)}


def stage(work):
    archive = cut.receipt(PREDECESSOR, cut.PIN)
    _, entries = parent.stage(work)
    if parent.registered.certified.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different classified dispatcher")
    reader.attach(entries)
    publication.attach_transport(entries)
    publication.attach(entries)
    return archive, entries


def attach_native(entries):
    parent.attach_native(entries)
    publication.attach_native(entries)


def fixture():
    return vectors.fixture(parent.fixture())


def native(work, entries, weights, archive):
    # Run the sealed classified fixture on the extended graph before adding the peer's read schedule.
    predecessor = json.loads(parent.REGISTERED.read_bytes())
    lines, packages = parent.native(work, entries, weights, predecessor)
    cargo = work / "cargo"
    if (lines != archive["native_execution"] or packages != archive["registry_packages"]
            or previous.base.sha(cargo / "vectors.rs") != archive["native_fixture_sha256"]):
        raise ValueError("the classified native run changed")
    registry = previous.sources.previous.epoch.registry
    pinned = registry(cargo / "Cargo.lock")
    (cargo / "vectors.rs").write_text(fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    command = previous.joined.issuer.command
    command(["cargo", "build", "--locked", "--offline", "--release", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = command([binary, weights], cargo).strip().splitlines()
    if (registry(cargo / "Cargo.lock") != pinned or lines.count(vectors.EXPECTED) != 1
            or [line for line in lines if line != vectors.EXPECTED] != archive["native_execution"]):
        raise ValueError("unexpected peer replay or locked package set")
    return lines, packages


def finish(work, entries, weights, archive, verus, rustc, counts):
    expected = {name: n + DELTAS.get(name, 0) for name, n in archive["verified"].items()}
    if counts != expected:
        raise ValueError("different peer delivery verification counts " + repr(counts))
    verified = parent.registered.certified.digests(entries)
    exports = work / "exports"
    game = cut.game_digest()
    # Check the game statement again against this graph's issued port and actual receiver.
    joint, rejected_cut_changes = observation.verify(work, exports, verus)
    rejected = parent.registered.certified.verification_controls(work, entries, verus, (*reader.CONTROLS, *publication.CONTROLS))
    if parent.registered.certified.digests(entries) != verified:
        raise ValueError("a peer-delivery control changed the verified source")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased production functions")
    attach_native(entries)
    exercised = parent.registered.certified.digests(entries)
    lines, packages = native(work, entries, weights, archive)
    if parent.registered.certified.digests(entries) != exercised:
        raise ValueError("native compilation changed the exercised application sources")
    inputs = {Path(__file__), PREDECESSOR, Path(cut.__file__), cut.ARTICLE, *observation.INPUTS,
              *reader.INPUTS, *publication.INPUTS, *vectors.INPUTS}
    return {"verified": counts, "verified_additions": DELTAS, "verified_cut_and_peer_methods": joint,
            "issued_game_sha256": game, "verified_trees_sha256": verified, "exercised_trees_sha256": exercised,
            "rejected_changes": rejected, "rejected_cut_changes": rejected_cut_changes,
            "native_execution": lines, "registry_packages": packages,
            "native_fixture_sha256": previous.base.sha(work / "cargo/vectors.rs"),
            "erased_production_bodies_sha256": bodies,
            "source_sha256": {str(p.relative_to(previous.joined.ROOT)): previous.base.sha(p) for p in inputs},
            **{k: archive[k] for k in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    expected = {name: n + DELTAS.get(name, 0) for name, n in archive["verified"].items()}
    counts = previous.returned.verify(work, entries, verus, expected)
    return finish(work, entries, weights, archive, verus, rustc, counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a fresh work directory with the verified and exercised sources")
    options = parser.parse_args()
    if options.work:
        options.work.mkdir()
        result = replay(options.work.resolve(), options.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = replay(Path(directory), options.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
