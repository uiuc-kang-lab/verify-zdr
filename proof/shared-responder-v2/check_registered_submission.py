#!/usr/bin/env python3
"""Verify when an authenticated registered socket request can invoke its enrolled private handler."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import registered_submission_vectors as vectors
import stage_registered_submission as stage

sockets = stage.sockets
parent = sockets.parent
prior = sockets.prior
CONTROLS = (
    ("ignore_opened_record", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "packet_grant",
     " || !crate::policy::same_bytes(plain,&t.plain)", ""),
    ("consume_foreign_enrollment", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "packet_grant",
     " || !crate::policy::same_bytes(&f,first)", ""),
    ("submit_other_ciphertext", "external_continuation", None, None, "IssuedPeer::answer_ticket",
     "&p.material.first,&p.second,&p.wire,&p.plain", "&p.material.first,&p.second,&[],&p.plain"),
    ("drop_authorized_seal", "external_continuation", None, None, "IssuedPeer::answer_ticket",
     "let out=p.seal_grant(primitive,g);", "let out:Option<ExternalWriter>=None;"),
)


def reject(work, entries, verus):
    for label, name, file, module, method, old, new in CONTROLS:
        root, deps = entries[name]
        flags = parent.verify_flags(verus, work / "exports", name, deps)
        scope = ["--verify-only-module", module] if module else ["--verify-root"]
        sockets.graph.reg.enrolled.reject(
            work, root.with_name(file) if file else root, {label: (old, new)}, [*flags, *scope, "--verify-function", method, root],
        )


def native(work, entries, weights):
    _, packages = prior.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(vectors.fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    prior.sources.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = prior.sources.command([binary, weights], cargo).strip().splitlines()
    if lines != [vectors.EXPECTED, stage.paired.vectors.EXPECTED, sockets.vectors.EXPECTED, parent.vectors.EXPECTED,
                 prior.EXPECTED, prior.parent.EXPECTED, prior.sources.EXPECTED]:
        raise ValueError("different registered application execution " + repr(lines))
    return packages


def replay(work, weights):
    receipt, entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(prior.sources.command(["rustup", "which", "rustc"], work).strip())
    native_trees = {k: prior.sources.source_tree(prior.parent.ROOT / k) for k in receipt["native_trees_sha256"]}
    if (parent.base.sha(rustc) != receipt["rustc_sha256"] or parent.base.sha(weights) != receipt["public_checkpoint_sha256"]
            or any(parent.base.sha(verus.parent / k) != h for k, h in receipt["tools_sha256"].items())
            or native_trees != receipt["native_trees_sha256"]):
        raise ValueError("different selected tools, application source or public checkpoint")
    extra = ("approved_first", "client_stream_io", "client_stream", "owned_application", prior.stage.APP)
    counts = sockets.graph.verify(work, {k: v for k, v in entries.items() if k not in extra}, verus)
    ex = work / "exports"
    for name in extra:
        root, deps = entries[name]
        flags = parent.verify_flags(verus, ex, name, deps)
        counts[name] = parent.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
    expected = receipt["verified"].copy()
    expected["confined_boundary"] += 1
    expected["external_continuation"] += 3
    if counts != expected:
        raise ValueError("unexpected counts for the enrollment and registered continuation " + repr(counts))
    reject(work, entries, verus)
    staged = {n: prior.sources.source_tree(entries[n][0].parent) for n in ("confined_boundary", "external_continuation")}
    packages = native(work, entries, weights)
    files = [Path(__file__), Path(stage.__file__), stage.RECEIPT, stage.GRANT, stage.PACKET, stage.SUBMIT,
             Path(vectors.__file__), vectors.VECTORS, vectors.TICKET, sockets.graph.ENROLLED]
    return {"verified": counts, "staged_trees_sha256": staged, "native_execution": vectors.EXPECTED,
            "registry_packages": packages, "rejected_changes": sorted(r[0] for r in CONTROLS),
            "source_sha256": {str(p.relative_to(prior.parent.ROOT)): parent.base.sha(p) for p in files},
            **{k: receipt[k] for k in ("public_checkpoint_sha256", "tools_sha256", "rustc_sha256", "native_trees_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
