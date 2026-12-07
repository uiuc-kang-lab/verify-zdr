#!/usr/bin/env python3
"""Verify external second-flight custody in both V2 application socket dispatchers."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import external_socket_vectors as vectors
import stage_external_socket as stage

parent = stage.parent
graph = parent.graph
prior = parent.prior
HERE = parent.HERE
MODIFIED = ("issued_outputs", "run_custody", "approved_first", "owned_application", prior.stage.APP)
CONTROLS = (
    ("consume_before_flush", "owned_application", "external_flights.rs", "external_flights", "Flight::take",
     "if !matches!(self.phase,Phase::Flushed)", "if !matches!(self.phase,Phase::Flushed|Phase::Flush)"),
    ("accept_failed_flush", prior.stage.APP, "external_flights.rs", "external_flights", "Flight::returned",
     "if !ok {self.pending=None", "if !ok && !matches!(self.phase,Phase::Flush) {self.pending=None"),
    ("discard_external_writer", "owned_application", "application_steps.rs.in", None, "Sessions::peer",
     "self.external.attach(ctx,writer,Ghost(self.hub.clients().raw()));", "let _=writer;"),
    ("take_first_context", prior.stage.APP, "external_socket.rs.in", None, "Sessions::take_external",
     "let Some(i)=self.external.index(ctx)", "let Some(i)=self.external.index(0)"),
)


def reject(work, entries, verus):
    for label, name, file, module, method, original, changed in CONTROLS:
        root, deps = entries[name]
        flags = parent.verify_flags(verus, work / "exports", name, deps)
        select = ["--verify-only-module", module] if module else ["--verify-root"]
        graph.reg.enrolled.reject(work, root.with_name(file), {label: (original, changed)},
                                  [*flags, *select, "--verify-function", method, root])


def native(work, entries, weights):
    _, packages = prior.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(vectors.fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    prior.sources.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = prior.sources.command([binary, weights], cargo).strip().splitlines()
    if lines != [vectors.EXPECTED, parent.vectors.EXPECTED, prior.EXPECTED, prior.parent.EXPECTED, prior.sources.EXPECTED]:
        raise ValueError("different mixed application execution " + repr(lines))
    return packages


def replay(work, weights):
    receipt, entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(prior.sources.command(["rustup", "which", "rustc"], work).strip())
    trees = {k: prior.sources.source_tree(prior.parent.ROOT / k) for k in receipt["native_trees_sha256"]}
    if (parent.base.sha(weights) != receipt["public_checkpoint_sha256"] or parent.base.sha(rustc) != receipt["rustc_sha256"]
            or any(parent.base.sha(verus.parent / k) != h for k, h in receipt["tools_sha256"].items()) or trees != receipt["native_trees_sha256"]):
        raise ValueError("different selected tools, native source or checkpoint")
    extra = ("approved_first", "client_stream_io", "client_stream", "owned_application", prior.stage.APP)
    counts = graph.verify(work, {k: v for k, v in entries.items() if k not in extra}, verus)
    ex = work / "exports"
    for name in extra:
        root, deps = entries[name]
        flags = parent.verify_flags(verus, ex, name, deps)
        counts[name] = parent.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
    reject(work, entries, verus)
    staged = {k: prior.sources.source_tree(entries[k][0].parent) for k in MODIFIED}
    # The client stream is a single source file at the staging root, alongside verifier outputs.
    sources = {"client_stream": parent.base.sha(entries["client_stream"][0])}
    packages = native(work, entries, weights)
    files = [Path(__file__), Path(vectors.__file__), vectors.VECTOR, Path(stage.__file__), stage.RECEIPT,
             HERE / "external_socket.rs.in", HERE / "external_flights.rs", graph.VECTORS, graph.ENROLLED]
    return {"verified": counts, "staged_trees_sha256": staged, "staged_sources_sha256": sources, "registry_packages": packages,
            "native_execution": vectors.EXPECTED, "rejected_changes": sorted(row[0] for row in CONTROLS),
            "source_sha256": {str(p.relative_to(prior.parent.ROOT)): parent.base.sha(p) for p in files},
            **{k: receipt[k] for k in ("native_trees_sha256", "public_checkpoint_sha256", "rustc_sha256", "tools_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
