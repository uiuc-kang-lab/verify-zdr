#!/usr/bin/env python3
"""Check the registered V2 issuer callback, initiator, request and receipt on one graph."""
import argparse
import json
from pathlib import Path
import tempfile

import certified_answer_ownership as ownership
import certified_answer_vectors as vectors
import check_socket_origin as previous
import stage_certified_answer as answer
import stage_external_client as client
import stage_live_mailbox as mailbox

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "socket-origin-evidence.json"
PREDECESSOR = "5d340e85cc98f88175b797dbb031b8005f3cc14b85e1f3db776da6d406b7eeaf"
APPS = previous.stage.APPS
DELTAS = {"confined_boundary": 12, "external_continuation": 10, "issued_outputs": 9, **dict.fromkeys(APPS, 5)}
AFFECTED = ("confined_boundary", "issued_outputs", "external_continuation", "run_custody", *APPS)


def stage(work):
    pin = previous.returned.parent.stage.sockets.graph.reg.receipt
    archive = pin(RECEIPT, PREDECESSOR)
    _, entries = previous.stage.attach(work)
    if previous.graph_digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("socket-origin predecessor source mismatch")
    client.attach(entries)
    answer.attach(entries)
    mailbox.attach(entries)
    return archive, entries


def digests(entries):
    return {crate: previous.sources.source_tree(entries[crate][0].parent) for crate in AFFECTED}


def verification_controls(work, entries, verus, controls):
    labels = []
    reject = previous.returned.parent.stage.sockets.graph.reg.enrolled.reject
    for label, crate, filename, module, method, old, new in controls:
        root, deps = entries[crate]
        flags = previous.returned.parent.tools.verify_flags(verus, work / "exports", crate, deps)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        reject(work, root.with_name(filename), {label: (old, new)}, [*flags, *scope, "--verify-function", method, root])
        labels.append(label)
    if len(set(labels)) != len(labels):
        raise ValueError("duplicate verification control")
    return sorted(labels)


def attach_native(entries):
    previous.stage.attach_native(entries)
    vectors.attach_native(entries)
    mailbox.attach_native(entries)


def fixture():
    return mailbox.fixture(vectors.fixture(client.fixture(previous.stage.fixture())))


def native(work, entries, weights, archive, source, added):
    _, packages = previous.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(source)
    binary = cargo / "target/release/measured-handshake-vectors"
    command = previous.joined.issuer.command
    command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = command([binary, weights], cargo).strip().splitlines()
    if (packages != archive["registry_packages"] or any(lines.count(line) != 1 for line in added)
            or [line for line in lines if line not in added] != archive["native_execution"]):
        raise ValueError("different registered application execution or dependencies " + repr(lines))
    return lines, packages


def finish(work, entries, weights, archive, verus, rustc, counts):
    verified = digests(entries)
    rejected = verification_controls(work, entries, verus, (*client.CONTROLS, *answer.CONTROLS, *mailbox.CONTROLS))
    rejected_ownership = ownership.ownership_controls(work, entries, rustc, verus.parent)
    if digests(entries) != verified:
        raise ValueError("a verification control changed the successful source")
    bodies = previous.joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased production service")
    attach_native(entries)
    exercised = digests(entries)
    lines, packages = native(work, entries, weights, archive, fixture(), (client.EXPECTED, vectors.EXPECTED, mailbox.EXPECTED))
    inputs = {Path(__file__), Path(ownership.__file__), RECEIPT, *answer.INPUTS, *client.INPUTS, *mailbox.INPUTS, *vectors.INPUTS}
    hashes = {str(path.relative_to(previous.joined.ROOT)): previous.base.sha(path) for path in inputs}
    return {"verified": counts, "verified_additions": {n: v - archive["verified"][n] for n, v in counts.items() if v != archive["verified"][n]},
            "verified_trees_sha256": verified, "exercised_trees_sha256": exercised,
            "rejected_changes": rejected, "rejected_ownership": rejected_ownership, "native_execution": lines,
            "registry_packages": packages, "erased_production_bodies_sha256": bodies,
            "source_sha256": hashes,
            **{key: archive[key] for key in ("rustc_sha256", "tools_sha256", "public_checkpoint_sha256", "native_trees_sha256")}}


def replay(work, weights):
    archive, entries = stage(work)
    verus, rustc = previous.tools_and_checkpoint(work, weights, archive)
    expected = dict(archive["verified"])
    for name, delta in DELTAS.items():
        expected[name] += delta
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
