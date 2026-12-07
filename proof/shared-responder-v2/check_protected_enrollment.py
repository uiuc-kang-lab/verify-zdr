#!/usr/bin/env python3
"""Check the source and replay of protected roster selection on both application dispatchers."""
import argparse
import json
import os
import subprocess
from pathlib import Path
import tempfile

import protected_enrollment_vectors as vectors
import stage_protected_enrollment as stage

prior = stage.prior
tools = prior.parent
sources = prior.prior.sources
ROOT = prior.prior.parent.ROOT
APPS = ("owned_application", prior.prior.stage.APP)
ADDED = {"confined_boundary": 2, "issued_outputs": 1, "external_continuation": 1, "public_external": 1,
         "run_custody": 1, **{app: 24 for app in APPS}}
CONTROLS = (
    ("register_without_membership", APPS[0], "reserve",
     "if !self.roster.member(owner)", "if false"),
    ("use_the_first_context", APPS[1], "claim",
     "let i=self.app.external.index(ctx)?;", "let i=self.app.external.index(0)?;"),
    ("treat_pending_as_public", APPS[0], "claim",
     "Enrollment::Public(_)=>Destination::PublicModel,", "Enrollment::Public(_)|Enrollment::Waiting=>Destination::PublicModel,"),
    ("discard_connected_worker", APPS[1], "handshake",
     "self.rows.set(slot,(ctx,Enrollment::Connected(w)));true", "let _=w;true"),
)


def verify(work, entries, verus, baseline):
    upper = ("approved_first", "client_stream_io", "client_stream", *APPS)
    counts = stage.sockets.graph.verify(work, {k: v for k, v in entries.items() if k not in upper}, verus)
    ex = work / "exports"
    for name in upper:
        root, deps = entries[name]
        flags = tools.verify_flags(verus, ex, name, deps)
        counts[name] = tools.base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
    if counts != {name: n + ADDED.get(name, 0) for name, n in baseline.items()}:
        raise ValueError("unexpected protected enrollment proof counts " + repr(counts))
    for label, app, method, old, new in CONTROLS:
        root, deps = entries[app]
        flags = tools.verify_flags(verus, ex, app, deps)
        stage.sockets.graph.reg.enrolled.reject(work, root.with_name(stage.REGISTRY.name), {label: (old, new)},
            [*flags, "--verify-root", "--verify-function", "Enrollments::" + method, root])
    return counts


def check_custody(cargo, binary, fixture):
    # Compile from the ordinary caller crate after its positive build. Each
    # forbidden extraction must fail on the private field in the named type.
    cases = {
        "extract_dispatcher": ("fn expose<A>(r: APP::Enrollments<A,BindingProvider,Toy,Tagged>)->A {r.app}", "app"),
        "extract_worker": ("fn expose(s: APP::RegisteredSocket<Toy,Tagged>) {let _=s.worker;}", "worker"),
    }
    path = cargo / "vectors.rs"
    rejected = []
    try:
        for app in APPS:
            for label, (example, field) in cases.items():
                probe = "mod custody_probe { use super::routes::enrolled::{BindingProvider,Toy,Tagged}; " + example.replace("APP", app) + " }"
                path.write_text(fixture + "\n" + probe + "\n")
                proc = subprocess.run(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name,
                                       "--message-format=json"], cwd=cargo, capture_output=True, text=True)
                messages = [json.loads(line) for line in proc.stdout.splitlines()]
                errors = [item["message"] for item in messages if item["reason"] == "compiler-message" and item["message"]["level"] == "error"]
                if (proc.returncode == 0 or len(errors) != 1 or (errors[0].get("code") or {}).get("code") != "E0616"
                        or f"field `{field}`" not in errors[0]["message"] or "private" not in errors[0]["message"]):
                    raise ValueError(f"missing custody diagnostic for {label} on {app}: {errors!r} {proc.stderr}")
                rejected.append(app + "." + label)
    finally:
        path.write_text(fixture)
    return rejected


def native(work, entries, weights):
    _, packages = sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    binary = cargo / "target/release/measured-handshake-vectors"
    fixture = vectors.fixture()
    (cargo / "vectors.rs").write_text(fixture)
    sources.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = sources.command([binary, weights], cargo).strip().splitlines()
    if lines != [vectors.EXPECTED, prior.vectors.EXPECTED, prior.stage.paired.vectors.EXPECTED,
                 stage.sockets.vectors.EXPECTED, tools.vectors.EXPECTED, prior.prior.EXPECTED,
                 prior.prior.parent.EXPECTED, sources.EXPECTED]:
        raise ValueError("different protected enrollment execution " + repr(lines))
    return packages, check_custody(cargo, binary, fixture)


def replay(work, weights):
    receipt, entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(sources.command(["rustup", "which", "rustc"], work).strip())
    if (tools.base.sha(rustc) != receipt["rustc_sha256"] or tools.base.sha(weights) != receipt["public_checkpoint_sha256"]
            or any(tools.base.sha(verus.parent / k) != h for k, h in receipt["tools_sha256"].items())
            or any(sources.source_tree(ROOT / k) != h for k, h in receipt["native_trees_sha256"].items())):
        raise ValueError("different selected tools, native source or checkpoint")
    counts = verify(work, entries, verus, receipt["verified"])
    staged = {name: sources.source_tree(entries[name][0].parent) for name in ADDED}
    packages, custody = native(work, entries, weights)
    files = [Path(__file__), Path(stage.__file__), stage.RECEIPT, stage.REGISTRY, Path(vectors.__file__), vectors.VECTOR, vectors.WORKER]
    return {"verified": counts, "rejected_custody_bypasses": custody, "staged_trees_sha256": staged, "registry_packages": packages, "native_execution": vectors.EXPECTED,
            "rejected_changes": sorted(row[0] for row in CONTROLS),
            "source_sha256": {str(p.relative_to(ROOT)): tools.base.sha(p) for p in files},
            **{k: receipt[k] for k in ("public_checkpoint_sha256", "tools_sha256", "rustc_sha256", "native_trees_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
