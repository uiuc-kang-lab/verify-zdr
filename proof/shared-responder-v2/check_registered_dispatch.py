#!/usr/bin/env python3
"""Verify the actual registered callback replies, queued rows, client acceptance and scoped request."""
import argparse
import json
from pathlib import Path
import tempfile

import branded_ticket_ownership as ownership
import check_certified_application as certified
import stage_branded_tickets as tickets
import stage_issuer_replies as replies
import stage_live_rows as rows
import stage_registered_completion as completion

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "certified-application-evidence.json"
PREDECESSOR = "84d0532197c3510fc2c1ecf8d1ff3015382d9516b8927e52056752e6feaee31c"
previous = certified.previous
DELTAS = {"confined_boundary": 7, "issued_outputs": 6, "external_continuation": 1, **dict.fromkeys(certified.APPS, 12)}


def stage(work):
    archive = previous.returned.parent.stage.sockets.graph.reg.receipt(RECEIPT, PREDECESSOR)
    _, entries = certified.stage(work)
    if certified.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different certified application source")
    for addon in (tickets, rows, replies, completion):
        addon.attach(entries)
    return archive, entries


def attach_native(entries):
    certified.attach_native(entries)
    for addon in (tickets, rows, replies):
        addon.attach_native(entries)


def fixture():
    return rows.fixture(replies.fixture(tickets.fixture(certified.fixture())))


def finish(work, entries, weights, archive, verus, rustc, counts):
    verified = certified.digests(entries)
    rejected = certified.verification_controls(work, entries, verus, (
        *tickets.CONTROLS, *rows.CONTROLS, *replies.CONTROLS, *completion.CONTROLS))
    if certified.digests(entries) != verified:
        raise ValueError("a registered dispatcher control changed the verified source")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased production service")
    attach_native(entries)
    exercised = certified.digests(entries)
    lines, packages = certified.native(work, entries, weights, archive, fixture(), (tickets.EXPECTED, rows.EXPECTED, replies.EXPECTED))
    cargo = work / "cargo"
    borrowed = ownership.reject_mixed_loans(cargo, ["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target",
                                                    "--bin", "measured-handshake-vectors"])
    if (cargo / "vectors.rs").read_text() != fixture():
        raise ValueError("ticket ownership probe changed the selected native program")
    inputs = {Path(__file__), Path(ownership.__file__), RECEIPT, *tickets.INPUTS, *rows.INPUTS, *replies.INPUTS, *completion.INPUTS}
    hashes = {str(path.relative_to(previous.joined.ROOT)): previous.base.sha(path) for path in inputs}
    return {"verified": counts, "verified_additions": {n: v - archive["verified"][n] for n, v in counts.items() if v != archive["verified"][n]},
            "verified_trees_sha256": verified, "exercised_trees_sha256": exercised, "rejected_changes": rejected,
            "rejected_ownership": [borrowed], "native_execution": lines, "registry_packages": packages,
            "native_fixture_sha256": previous.base.sha(cargo / "vectors.rs"),
            "erased_production_bodies_sha256": bodies, "source_sha256": hashes,
            **{key: archive[key] for key in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    expected = dict(archive["verified"])
    for name, count in DELTAS.items():
        expected[name] += count
    counts = previous.returned.verify(work, entries, verus, expected)
    return finish(work, entries, weights, archive, verus, rustc, counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a fresh work directory including verifier exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as work:
            result = replay(Path(work), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
