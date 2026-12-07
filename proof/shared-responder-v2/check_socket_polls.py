#!/usr/bin/env python3
"""Replay ordinary model cancellation observations in the two issued V2 dispatchers."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import stage_socket_polls as stage
import socket_poll_vectors as vectors

prior = stage.prior
base = prior.base
graph = prior.graph
HERE = prior.HERE
ARTICLE = HERE / "socket_poll_comparison.rs"
RECEIPT = HERE / "socket-prediction-evidence.json"

CONTROLS = (
    ("invert_observed_poll", "confined_inference", "generation_verified.rs", "generation_verified", "recorded_poll",
     "*calls=Ghost(calls@.push(b));", "*calls=Ghost(calls@.push(!b));"),
    ("attach_previous_invocation", prior.stage.APP, "owned_records.rs", "owned_records", "produce",
     "decisions:Ghost(handler.callback_decisions())", "decisions:Ghost(before.callback_decisions())"),
    ("lose_fixed_bit_observation", "owned_application", "owned_records.rs", "owned_records", "produce",
     "decisions:Ghost(handler.callback_decisions())", "decisions:Ghost(Seq::empty())"),
)


def verify_flags(verus, ex, name, deps):
    flags = [verus, "--rlimit", "60", "--num-threads", "3", "--triggers-mode", "silent", "--crate-type", "lib", "--crate-name", name,
             "-L", f"dependency={ex}", "--out-dir", ex, *graph.libraries(ex, deps, verify=True)]
    if name == "confined_inference":
        flags.extend(graph.FEATURES)
    return flags


def reject(work, entries, verus):
    ex = work / "exports"
    for label, name, file, module, method, original, replacement in CONTROLS:
        root, deps = entries[name]
        flags = verify_flags(verus, ex, name, deps)
        graph.reg.enrolled.reject(work, root.with_name(file), {label: (original, replacement)},
                                  [*flags, "--verify-only-module", module, "--verify-function", method, root])


def native(work, entries, weights):
    # Create the ordinary native Cargo packages and replay their approved origin fixture.
    _, packages = prior.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(vectors.fixture())
    target = cargo / "target"
    prior.sources.command(["cargo", "build", "--release", "--offline", "--target-dir", target, "--bin", "measured-handshake-vectors"], cargo)
    message = prior.sources.command([target / "release/measured-handshake-vectors", weights], cargo)
    if message.strip().splitlines() != [vectors.EXPECTED, prior.EXPECTED, prior.parent.EXPECTED, prior.sources.EXPECTED]:
        raise ValueError("different paired callback execution: " + message)
    return packages


def replay(work, weights):
    receipt = graph.reg.receipt(RECEIPT, "8896cbe447380774d591f2b3072a012afb3c6192b9ea01c012eb8666348b3bf4")
    _, entries = prior.stage.stage(work)
    root = entries[prior.stage.APP][0]
    if prior.sources.source_tree(root.parent) != receipt["committed_application_sha256"]:
        raise ValueError("different public strategy dispatcher")
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(prior.sources.command(["rustup", "which", "rustc"], work).strip())
    trees = {k: prior.sources.source_tree(prior.parent.ROOT / k) for k in receipt["native_trees_sha256"]}
    if (base.sha(weights) != receipt["public_checkpoint_sha256"] or base.sha(rustc) != receipt["rustc_sha256"]
            or any(base.sha(verus.parent / k) != h for k, h in receipt["tools_sha256"].items()) or trees != receipt["native_trees_sha256"]):
        raise ValueError("different tools, source or checkpoint")
    observed = work / "observed"
    observed.mkdir()
    stage.install(entries, observed, ARTICLE)
    extra = ("approved_first", "client_stream_io", "client_stream", "owned_application", prior.stage.APP)
    counts = graph.verify(work, {k: v for k, v in entries.items() if k not in extra}, verus)
    ex = work / "exports"
    for name in extra:
        root, deps = entries[name]
        flags = verify_flags(verus, ex, name, deps)
        counts[name] = base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
    reject(work, entries, verus)
    modified = ("confined_inference", "confined_boundary", "confined_producer", "owned_application", prior.stage.APP)
    staged = {name: prior.sources.source_tree(entries[name][0].parent) for name in modified}
    packages = native(work, entries, weights)
    files = (Path(__file__), Path(stage.__file__), Path(vectors.__file__), ARTICLE, RECEIPT, stage.POLL_RECEIPT, stage.enrolled.HERE / "enrolled_callback_evidence.json")
    return {"verified": counts, "staged_trees_sha256": staged, "registry_packages": packages,
            "native_execution": vectors.EXPECTED, "rejected_changes": sorted(row[0] for row in CONTROLS),
            "source_sha256": {str(p.relative_to(prior.parent.ROOT)): base.sha(p) for p in files},
            **{k: receipt[k] for k in ("native_trees_sha256", "public_checkpoint_sha256", "rustc_sha256", "tools_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
