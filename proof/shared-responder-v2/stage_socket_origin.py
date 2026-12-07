"""Combine the verified issuer admissions, guarded write, and delayed registered handoff."""
from pathlib import Path

import check_returned_socket_write as returned
import stage_certified_socket as certified
import stage_guarded_publish as guarded
import stage_issuer_submission as raw
import stage_paired_flight as paired

HERE = Path(__file__).resolve().parent
RECEIPT = returned.joined.HERE / "returned-socket-write-evidence.json"
RECEIPT_PIN = "66cd06aa734729b366caf1e1ecebbc58652f1603d2eeb441c8d73dcacfbd7d0c"
GRANT_WITNESS = HERE / "external_grant_witness.rs.in"
APPS = returned.APPS
DELTAS = {"confined_boundary": 7, "issued_outputs": 7, "run_custody": 2, **dict.fromkeys(APPS, 9)}
INPUTS = (Path(__file__), RECEIPT, GRANT_WITNESS, *certified.INPUTS, *guarded.INPUTS, *raw.INPUTS, *paired.INPUTS)
# Each tuple names the modified source, original function and exact expression.
CONTROLS = (
    paired.CONTROL, *guarded.CONTROLS,
    *((label, app, "protected_enrollment.rs.in", None, method, original, replacement)
      for label, app, method, original, replacement in certified.CONTROLS),
    *((label, "issued_outputs", raw.SOURCE.name, "issuer_submission", method, original, replacement)
      for label, method, original, replacement in raw.CONTROLS),
)


def attach_additions(entries):
    guarded.attach(entries)
    certified.attach(entries)
    paired.attach(entries)
    raw.attach(entries)
    # Preserve the concrete handler witness through construction of the registered client's grant.
    effects = entries["confined_boundary"][0].with_name("effects.rs")
    anchor = "    Some(ExternalGrant{owner,session,first,second,wire:cipher,request,record})"
    effects.write_text(returned.joined.once(effects.read_text(), anchor, GRANT_WITNESS.read_text() + "\n" + anchor))


def attach(work):
    pin = returned.parent.stage.sockets.graph.reg.receipt
    archive = pin(RECEIPT, RECEIPT_PIN)
    _, _, entries = returned.stage.attach(work)
    for name, expected in archive["verified_trees_sha256"].items():
        if returned.parent.sources.source_tree(entries[name][0].parent) != expected:
            raise ValueError("different returned-write predecessor source " + name)
    attach_additions(entries)
    return archive, entries


def attach_native(entries):
    adapter = raw.native_adapter(guarded.native_adapter(returned.native_adapter()))
    for name in APPS:
        root = entries[name][0]
        root.with_name(returned.joined.ADAPTER.name).write_text(adapter)
        with root.open("a") as stream:
            stream.write("\n" + returned.PROBE.read_text())
            stream.write('\npub mod source_join {include!("issuer_game_fixture.rs");}\n')
    certified.attach_native(entries)
    raw.attach_native(entries)


def fixture():
    code = certified.fixture(returned.fixture())
    anchor = "    certified_socket_cases(&d,&model);"
    return returned.joined.once(code, anchor, "    issued_outputs::issuer_submission_vectors::run();\n" + anchor)
