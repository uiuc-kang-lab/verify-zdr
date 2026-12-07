#!/usr/bin/env python3
"""Replay the raw issuer admissions and guarded, certified V2 socket operations."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import stage_socket_origin as stage

returned = stage.returned
joined = returned.joined
base = returned.base
sources = returned.parent.sources


def graph_digests(entries):
    return {name: sources.source_tree(entries[name][0].parent) for name in stage.DELTAS}


def reject_changes(work, entries, verus):
    exports = work / "exports"
    reject = returned.parent.stage.sockets.graph.reg.enrolled.reject
    labels = []
    for label, crate, filename, module, method, original, replacement in stage.CONTROLS:
        root, deps = entries[crate]
        flags = returned.parent.tools.verify_flags(verus, exports, crate, deps)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        reject(work, root.with_name(filename), {label: (original, replacement)},
               [*flags, *scope, "--verify-function", method, root])
        labels.append(label)
    if len(set(labels)) != len(labels):
        raise ValueError("duplicate socket-origin control label")
    return sorted(labels)


def execute_native(work, entries, weights, predecessor):
    _, packages = sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(stage.fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    joined.issuer.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = joined.issuer.command([binary, weights], cargo).strip().splitlines()
    if packages != predecessor["registry_packages"] or lines != [stage.raw.EXPECTED, stage.certified.EXPECTED, *predecessor["native_execution"]]:
        raise ValueError("different socket-origin execution or native dependencies " + repr(lines))
    return lines, packages


def tools_and_checkpoint(work, weights, archive):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(joined.issuer.command(["rustup", "which", "rustc"], work).strip())
    if (base.sha(rustc) != archive["rustc_sha256"] or base.sha(weights) != archive["public_checkpoint_sha256"]
            or any(base.sha(verus.parent / n) != h for n, h in archive["tools_sha256"].items())
            or any(sources.source_tree(joined.ROOT / n) != h for n, h in archive["native_trees_sha256"].items())
            or any(base.sha(joined.ROOT / n) != h for n, h in archive["source_sha256"].items())):
        raise ValueError("different predecessor inputs, toolchain, native source or public checkpoint")
    return verus, rustc


def expected_counts(archive):
    expected = dict(archive["verified"])
    for name, delta in stage.DELTAS.items():
        expected[name] += delta
    return expected


def finish(work, entries, weights, archive, verus, rustc, counts):
    """Check the mutations and the native graph against the positive verifier exports."""
    if counts != expected_counts(archive):
        raise ValueError("different positive graph counts for the socket-origin stage")
    verified = graph_digests(entries)
    rejected = reject_changes(work, entries, verus)
    if graph_digests(entries) != verified:
        raise ValueError("a socket-origin control changed the positive source")
    bodies = joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    if bodies != archive["erased_production_bodies_sha256"]:
        raise ValueError("different erased production handshake or frame writer")
    stage.attach_native(entries)
    native_trees = graph_digests(entries)
    lines, packages = execute_native(work, entries, weights, archive)
    inputs = (Path(__file__), *stage.INPUTS)
    hashes = {str(p.relative_to(joined.ROOT)): base.sha(p) for p in inputs}
    if len(hashes) != len(inputs):
        raise ValueError("duplicate socket-origin source filename")
    return {"verified": counts, "verified_additions": dict(stage.DELTAS), "verified_trees_sha256": verified,
            "exercised_trees_sha256": native_trees, "rejected_changes": rejected, "native_execution": lines,
            "registry_packages": packages, "erased_production_bodies_sha256": bodies,
            "exercised_raw_admission": ["ContextCall::parts", "ResponderCall::parts"],
            "verified_typed_source_operations": ["ContextCall::issue", "ResponderCall::respond"],
            "source_sha256": hashes,
            **{k: archive[k] for k in ("public_checkpoint_sha256", "rustc_sha256", "tools_sha256", "native_trees_sha256")}}


def replay(work, weights):
    archive, entries = stage.attach(work)
    verus, rustc = tools_and_checkpoint(work, weights, archive)
    counts = returned.verify(work, entries, verus, expected_counts(archive))
    return finish(work, entries, weights, archive, verus, rustc, counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain a new work directory with the proof sources and exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
