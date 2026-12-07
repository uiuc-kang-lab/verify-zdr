#!/usr/bin/env python3
"""Verify the enrolled responder from its sole issuance through its two framed writes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile

import check_protected_enrollment as parent
from check_retained_wire import base, command, expanded_body, normalized_body
import single_issuer_vectors as vectors
import stage_single_issuer as stage


def erased_bodies(work, root, rustc, libraries):
    components = {
        "server": ("pub fn start<", "pub fn encode(", "pub fn finish("),
        "noise_nk": ("pub fn finish_responder<", "pub fn open_once(", "pub fn seal_once("),
        "effects": ("pub fn read_frame<", "pub fn write_frame<"),
    }
    args = [rustc, "--crate-name", "confined_boundary", "--crate-type", "lib", "--edition=2021",
            "-L", f"dependency={libraries}", "--extern", f"vstd={libraries}/libvstd.rlib", "-Zunpretty=expanded"]
    observed = []
    for lib in (base.BOUNDARY / "lib.rs", root):
        code = command([*args, lib], work, os.environ | {"RUSTC_BOOTSTRAP": "1"})
        digests = {}
        for name, anchors in components.items():
            module = expanded_body(code, "pub mod " + name + " {")
            for anchor in anchors:
                method = anchor.removeprefix("pub fn ")[:-1]
                body = normalized_body(expanded_body(module, anchor))
                digests[name + "::" + method] = hashlib.sha256(body.encode()).hexdigest()
        observed.append(digests)
    if observed[0] != observed[1]:
        raise ValueError("the staged issuer changes an executable service body")
    # Examine the ordinary Rust control flow after ghost erasure. The verifier
    # authenticates the evidence value; these call sites check issuer use.
    calls = {
        ("effects", "issue_offer"): ("server : : start (",),
        ("server", "start"): ("primitives . generate (", "primitives . build_responder (", "primitives . evidence ("),
        ("effects", "finish_offer"): ("offer . started . finish (",),
    }
    for (name, method), sites in calls.items():
        module = expanded_body(code, "pub mod " + name + " {")
        body = normalized_body(expanded_body(module, "pub fn " + method + "<"))
        if (any(body.count(site) != 1 for site in sites) or any(word in body.split() for word in ("loop", "while", "for"))
                or method + " (" in body.replace("server : : start (", "").replace(". finish (", "")):
            raise ValueError("different issuer control flow in " + method)
    return observed[0]


def replay(work):
    prior, entries = stage.stage(work)
    root, deps = entries["confined_boundary"]
    if deps:
        raise ValueError("unexpected boundary dependencies " + repr(deps))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup", "which", "rustc"], work).strip())
    if (base.sha(rustc) != prior["rustc_sha256"]
            or any(base.sha(verus.parent / name) != h for name, h in prior["tools_sha256"].items())
            or any(parent.sources.source_tree(parent.ROOT / name) != h for name, h in prior["native_trees_sha256"].items())):
        raise ValueError("different selected toolchain or native source")
    tree = parent.sources.source_tree(root.parent)
    exports = work / "exports"
    exports.mkdir()
    flags = parent.tools.verify_flags(verus, exports, "confined_boundary", deps)
    count = base.strict([*flags, "--no-cheating", "--compile", root], work)
    if count <= prior["verified"]["confined_boundary"]:
        raise ValueError("missing single-issuer proof functions")
    hashes = erased_bodies(work, root, rustc, verus.parent)
    rejected = []
    for label, file, module, method, old, new in stage.CONTROLS:
        parent.stage.sockets.graph.reg.enrolled.reject(work, root.with_name(file), {label: (old, new)},
            [*flags, "--verify-only-module", module, "--verify-function", method, root])
        rejected.append(label)
    if parent.sources.source_tree(root.parent) != tree:
        raise ValueError("mutations changed the positive source")
    native = work / "native"
    native.mkdir()
    execution, packages = vectors.native(native, root)
    inputs = {Path(__file__), Path(stage.__file__), Path(vectors.__file__), *stage.INPUTS, *vectors.INPUTS}
    return {"verified_confined_boundary": count, "staged_boundary_sha256": tree,
            "erased_production_bodies_sha256": hashes, "rejected_changes": sorted(rejected),
            "native_execution": execution, "registry_packages": packages,
            "source_sha256": {str(p.relative_to(parent.ROOT)): base.sha(p) for p in inputs},
            **{k: prior[k] for k in ("rustc_sha256", "tools_sha256", "native_trees_sha256")}}


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)), indent=2, sort_keys=True))
