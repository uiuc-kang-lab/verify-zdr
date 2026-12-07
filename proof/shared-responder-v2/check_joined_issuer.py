#!/usr/bin/env python3
"""Replay one counted live issuer at the V2 Context and ResponderFlight game calls."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_single_issuer as issuer
import protected_enrollment_vectors as enrolled

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "single-issuer-evidence.json"
PACKETS = HERE / "issuer_game_packets.rs.in"
ADAPTER = HERE / "issuer_game_fixture.rs"
CASES = HERE / "issuer_game_vectors.rs.in"
ROOT = issuer.parent.ROOT
once = issuer.stage.once
APPS = issuer.parent.APPS


def attach(work):
    archive = issuer.stage.roster.sockets.graph.reg.receipt(RECEIPT, "f499a2f145d92b640b581dfcb80b951affd3fe3d6e6efec6ae9d959662987784")
    roster, entries = issuer.stage.stage(work)
    boundary = entries["confined_boundary"][0]
    if issuer.parent.sources.source_tree(boundary.parent) != archive["staged_boundary_sha256"]:
        raise ValueError("different measured issuer before game projection")
    effects = boundary.with_name("effects.rs")
    anchor = "pub open spec fn assigned_packet<"
    effects.write_text(once(effects.read_text(), anchor, PACKETS.read_text() + "\n" + anchor))
    return archive, roster, entries


def fixture():
    src = enrolled.fixture()
    cases = CASES.read_text()
    for app in APPS:
        body = cases.replace("APP_CRATE", app)
        if app == APPS[0]:
            src = once(src, "mod predicted {", body.replace("/*prediction*/", "") + "\nmod predicted {")
        else:
            anchor = "use committed_application::socket_prediction::Prediction;"
            src = once(src, anchor, anchor + "\n" + body.replace("/*prediction*/", "Prediction{request_body:3,response_body:3},"))
    # Keep the established honest, registered and public-model regressions in the same binary.
    return once(src, "    registry_run(&d,&model);", """    single_origin(&d,&model);
    predicted::single_origin(&d,&model);
    interleaved_issuers(&d,&model);
    predicted::interleaved_issuers(&d,&model);
    println!("Joined registered sockets completed under both dispatchers");
    registry_run(&d,&model);""")


def replay(work, weights):
    receipt, roster, entries = attach(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(issuer.command(["rustup", "which", "rustc"], work).strip())
    if (issuer.base.sha(rustc) != receipt["rustc_sha256"] or issuer.base.sha(weights) != roster["public_checkpoint_sha256"]
            or any(issuer.base.sha(verus.parent / n) != h for n, h in receipt["tools_sha256"].items())
            or any(issuer.parent.sources.source_tree(ROOT / n) != h for n, h in receipt["native_trees_sha256"].items())):
        raise ValueError("different native utilities, service or public model")
    root, deps = entries["confined_boundary"]
    exports = work / "exports"
    exports.mkdir()
    flags = issuer.parent.tools.verify_flags(verus, exports, "confined_boundary", deps)
    count = issuer.base.strict([*flags, "--no-cheating", root], work)
    if count != receipt["verified_confined_boundary"] + 2:
        raise ValueError("unexpected packet-projection proof count")
    # The mailbox belongs exclusively to the native fixture. Verify the actual
    # packet projections first, then assemble the two test crates.
    for app in APPS:
        root = entries[app][0]
        shutil.copyfile(ADAPTER, root.with_name(ADAPTER.name))
        with root.open("a") as f:
            f.write('\n// Native game callback used by this test binary.\npub mod source_join {include!("issuer_game_fixture.rs");}\n')
    digests = {n: issuer.parent.sources.source_tree(entries[n][0].parent) for n in ("confined_boundary", *APPS)}
    _, packages = issuer.parent.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    issuer.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = issuer.command([binary, weights], cargo).strip().splitlines()
    prior = issuer.parent.prior
    if lines != ["Joined registered sockets completed under both dispatchers", enrolled.EXPECTED,
                 prior.vectors.EXPECTED, prior.stage.paired.vectors.EXPECTED, prior.sockets.vectors.EXPECTED,
                 prior.parent.vectors.EXPECTED, prior.prior.EXPECTED, prior.prior.parent.EXPECTED, prior.prior.sources.EXPECTED]:
        raise ValueError("unexpected native registered source comparison " + repr(lines))
    inputs = (Path(__file__), RECEIPT, PACKETS, ADAPTER, CASES)
    return {"verified_boundary_with_packet_projections": count, "native_execution": lines, "registry_packages": packages,
            "staged_trees_sha256": digests, "public_checkpoint_sha256": roster["public_checkpoint_sha256"],
            "source_sha256": {str(p.relative_to(ROOT)): issuer.base.sha(p) for p in inputs},
            **{k: receipt[k] for k in ("native_trees_sha256", "tools_sha256", "rustc_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
