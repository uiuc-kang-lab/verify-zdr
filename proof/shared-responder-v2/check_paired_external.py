#!/usr/bin/env python3
"""Compare observable writes and protected handoffs on two live V2 application dispatchers."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_external_socket as sockets
import paired_external_vectors as vectors

HERE = sockets.HERE
ARTICLE = HERE / "paired_external.rs"
RECEIPT = HERE / "external-socket-evidence.json"
CONTROLS = {
    "miss_first_difference": ("first_byte", "return Some(i);", "return None;"),
    "different_write_size": ("step", "right.second_bytes(ctx,n)", "right.second_bytes(ctx,0)"),
    "different_write_return": ("step", "right.second_return(ctx,ok)", "right.second_return(ctx,!ok)"),
    "different_handoff_context": ("handoff", "right.take_external(ctx,rc)", "right.take_external(0,rc)"),
}


def compare(work, source, deps, preceding, weights):
    parent = sockets.parent
    name = sockets.prior.stage.APP
    if sockets.prior.sources.source_tree(source.parent) != preceding["staged_trees_sha256"][name]:
        raise ValueError("different committed dispatcher before paired writes")
    shutil.copyfile(ARTICLE, source.with_name(ARTICLE.name))
    source.write_text(source.read_text() + "\npub mod paired_external;\n")
    ex = work / "exports"
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    flags = parent.verify_flags(verus, ex, name, deps)
    count = parent.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), source], work)
    if count != preceding["verified"][name] + 4:
        raise ValueError("unexpected verification count for the paired scheduler")
    article = source.with_name(ARTICLE.name)
    for label, (method, original, changed) in CONTROLS.items():
        sockets.graph.reg.enrolled.reject(
            work, article, {label: (original, changed)},
            [*flags, "--verify-only-module", "paired_external", "--verify-function", method, source],
        )
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(vectors.fixture())
    target = cargo / "target"
    command = sockets.prior.sources.command
    command(["cargo", "build", "--release", "--offline", "--target-dir", target, "--bin", "measured-handshake-vectors"], cargo)
    lines = command([target / "release/measured-handshake-vectors", weights], cargo).strip().splitlines()
    if lines != [vectors.EXPECTED, sockets.vectors.EXPECTED, parent.vectors.EXPECTED,
                 sockets.prior.EXPECTED, sockets.prior.parent.EXPECTED, sockets.prior.sources.EXPECTED]:
        raise ValueError("different paired external test " + repr(lines))
    files = [Path(__file__), ARTICLE, Path(vectors.__file__), vectors.VECTOR, RECEIPT]
    return {"verified": {**preceding["verified"], name: count}, "rejected_changes": sorted(CONTROLS),
            "committed_application_sha256": sockets.prior.sources.source_tree(source.parent),
            "native_execution": vectors.EXPECTED,
            "source_sha256": {str(p.relative_to(sockets.prior.parent.ROOT)): parent.base.sha(p) for p in files},
            **{k: preceding[k] for k in ("public_checkpoint_sha256", "tools_sha256", "rustc_sha256", "native_trees_sha256", "registry_packages")}}


def replay(work, weights):
    receipt = sockets.graph.reg.receipt(RECEIPT, "a34c10ac6306436048b8efc237f87a8e6d6e53183fac8cb3295279cd6bb0e16b")
    if sockets.replay(work, weights) != receipt:
        raise ValueError("different external socket verification or native execution")
    # Recover the path and ordered dependency list from a pristine staging.
    with tempfile.TemporaryDirectory() as tmp:
        origin = Path(tmp)
        _, entries = sockets.stage.stage(origin)
        pristine, deps = entries[sockets.prior.stage.APP]
        source = work / pristine.relative_to(origin)
    return compare(work, source, deps, receipt, weights)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
