#!/usr/bin/env python3
"""Verify each returned external socket write and exercise the checked row installation."""
import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

import check_joined_issuer as joined
import stage_returned_socket_write as stage

parent = joined.issuer.parent
base = joined.issuer.base
APPS = joined.APPS
WRITES = stage.WRITES
PROBE = joined.HERE / "roster_loan_probe.rs.in"
CASES = joined.HERE / "roster_loan_vectors.rs.in"
SCOPED_RESULT = "Both roster loans certified reverse completions and rejected swapped seats for the same owner and context"
CONTROLS = (
    ("lose_transferred_prefix", APPS[0], "put", "app.second_bytes(ctx, n)", "app.second_bytes(ctx, 0)"),
    ("promote_failed_flush", APPS[1], "flush", "app.second_return(ctx, ok);\n    assert(accepted);\n    ok",
     "app.second_return(ctx, true);\n    assert(accepted);\n    ok"),
)


def verify(work, entries, verus, expected):
    exports = work / "exports"
    exports.mkdir()
    counts = {}
    for name, (root, deps) in entries.items():
        flags = parent.tools.verify_flags(verus, exports, name, deps)
        # The tokenizer's existing standard-library specs are the qualified spec shim.
        policy = [] if name == "tokenizer_std_specs" else ["--no-cheating"]
        counts[name] = base.strict([*flags, *policy, "--compile", "--export", exports / (name + ".vir"), root], work)
        print(f"{name} verified {counts[name]}", file=sys.stderr, flush=True)
    if counts != expected:
        raise ValueError("different returned-write proof counts " + repr(counts))
    return counts


def reject_changes(work, entries, verus):
    reject = parent.stage.sockets.graph.reg.enrolled.reject
    ex = work / "exports"
    for label, app, method, old, new in CONTROLS:
        root, deps = entries[app]
        flags = parent.tools.verify_flags(verus, ex, app, deps)
        reject(work, root.with_name(WRITES.name), {label: (old, new)},
               [*flags, "--verify-only-module", "returned_socket_write", "--verify-function", method, root])
    return sorted(row[0] for row in CONTROLS)


def native_adapter():
    # Wrap the fixture's short-write interface at the primitive boundary.
    # The measured writer calls this host once for each physical operation.
    adapter = """struct MeasuredHost<'a, H>(&'a mut H);
impl<H: Host> returned_socket_write::Host for MeasuredHost<'_, H> {
    fn write(&mut self, bytes: &[u8]) -> (usize, bool) {
        let (n, ok) = self.0.write(bytes);
        assert!(n <= bytes.len() && (!ok || n == bytes.len()));
        (n, ok)
    }
    fn flush(&mut self) -> bool { self.0.flush() }
}
"""
    source = joined.once(joined.ADAPTER.read_text(), "struct Writes<T>(T);", adapter + "struct Writes<T>(T);")
    anchor = "        let external = self.run.app.external_phase(ctx).is_some();"
    source = joined.once(source, anchor, """        if self.run.app.external_phase(ctx).is_some() {
            let body = pending.wire_bytes();
            let outcome = returned_socket_write::publish(&mut self.run.app, ctx, pending, &body, &mut MeasuredHost(host));
            return match outcome.worker {
                Some(ready) => self.run.install_flushed(slot, ctx, ready),
                None => false,
            };
        }""")
    # The game also has an ordinary protected second-flight return. It still
    # writes its frame and withholds any external registered worker.
    old = """        let Some(ready) = pending.write_second(&mut io) else {
            return false;
        };
        if !external {
            return false;
        }
        self.run.rows[slot] = (ctx, Enrollment::Connected(ready));
        true"""
    return joined.once(source, old, """        let _ = pending.write_second(&mut io);
        false""")


def fixture():
    source = joined.fixture()
    cases = CASES.read_text()
    for app in APPS:
        body = cases.replace("APP_CRATE", app)
        if app == APPS[0]:
            source = joined.once(source, "mod predicted {", body + "\nmod predicted {")
        else:
            anchor = "use committed_application::socket_prediction::Prediction;"
            source = joined.once(source, anchor, anchor + "\n" + body)
    anchor = "    single_origin(&d,&model);"
    return joined.once(source, anchor, f'    canonical_cases(&d);\n    predicted::canonical_cases(&d);\n    println!("{SCOPED_RESULT}");\n' + anchor)


def native(work, entries, weights, archive):
    for app in APPS:
        root = entries[app][0]
        root.with_name(joined.ADAPTER.name).write_text(native_adapter())
        with root.open("a") as f:
            f.write("\n" + PROBE.read_text())
            f.write('\npub mod source_join {include!("issuer_game_fixture.rs");}\n')
    digests = {app: parent.sources.source_tree(entries[app][0].parent) for app in APPS}
    _, packages = parent.sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    (cargo / "vectors.rs").write_text(fixture())
    binary = cargo / "target/release/measured-handshake-vectors"
    joined.issuer.command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", binary.name], cargo)
    lines = joined.issuer.command([binary, weights], cargo).strip().splitlines()
    if lines != [SCOPED_RESULT, *archive["native_execution"]] or packages != archive["registry_packages"]:
        raise ValueError("different registered socket execution or dependencies")
    return digests, lines, packages


def replay(work, weights):
    archive, roster, entries = stage.attach(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(joined.issuer.command(["rustup", "which", "rustc"], work).strip())
    if (base.sha(rustc) != archive["rustc_sha256"] or base.sha(weights) != archive["public_checkpoint_sha256"]
            or any(base.sha(verus.parent / n) != h for n, h in archive["tools_sha256"].items())
            or any(parent.sources.source_tree(joined.ROOT / n) != h for n, h in archive["native_trees_sha256"].items())):
        raise ValueError("different toolchain, native source or checkpoint")
    expected = roster["verified"] | {"confined_boundary": archive["verified_boundary_with_packet_projections"] + len(stage.rows.ROW_METHODS) + 1}
    for app in APPS:
        expected[app] += 14 + 1 + 4  # Immediate I/O, installer and the four roster-borrow methods.
    counts = verify(work, entries, verus, expected)
    digests = {name: parent.sources.source_tree(entries[name][0].parent) for name in ("confined_boundary", *APPS)}
    rejected = reject_changes(work, entries, verus) + stage.rows.negative_controls(work, entries, work / "exports", verus)
    custody = stage.rows.rust_controls(work, entries["confined_boundary"][0], rustc, verus.parent)
    if any(parent.sources.source_tree(entries[n][0].parent) != h for n, h in digests.items()):
        raise ValueError("verification controls changed the positive application")
    bodies = joined.issuer.erased_bodies(work, entries["confined_boundary"][0], rustc, verus.parent)
    exercised, lines, packages = native(work, entries, weights, archive)
    inputs = (Path(__file__), *stage.INPUTS, PROBE, CASES)
    return {"verified": counts, "erased_production_bodies_sha256": bodies, "rejected_changes": sorted(rejected), "rustc_rejected": custody,
            "scoped_row_methods": list(stage.rows.ROW_METHODS),
            "verified_trees_sha256": digests, "exercised_applications_sha256": exercised,
            "native_execution": lines, "registry_packages": packages,
            "source_sha256": {str(p.relative_to(joined.ROOT)): base.sha(p) for p in inputs},
            **{k: archive[k] for k in ("public_checkpoint_sha256", "rustc_sha256", "tools_sha256", "native_trees_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="retain sources and exports in a new directory")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
