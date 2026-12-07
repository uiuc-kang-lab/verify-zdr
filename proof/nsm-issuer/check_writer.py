#!/usr/bin/env python3
"""Prove bounded appends by the selected native serde CBOR Vec writer."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STATIC = ROOT / "experiments/static-sha256"
sys.path.insert(0, str(STATIC))
import check_integration as integration

native = integration.native
NAMES = (
    "CANDIDATE_CBOR_WRITE_EMPTY",
    "CANDIDATE_CBOR_WRITE_IN_CAPACITY",
    "CANDIDATE_CBOR_WRITE_RESERVE_CALL",
    "CANDIDATE_CBOR_WRITE_AFTER_RESERVE",
    "CANDIDATE_NSM_BINDING_HEADER_APPENDED",
    "CANDIDATE_NSM_BINDING_PAYLOAD_APPENDED",
    "CANDIDATE_NSM_ABSENT_COMMITTED",
    "CANDIDATE_NSM_USER_DATA_COMMITTED",
)
NULL_LITERAL = 0x5EF84D


def writer_layout():
    issuer = json.loads((HERE / "layout.json").read_text())
    libc = json.loads(integration.LAYOUT.read_text())
    layout = {name: libc[name] for name in ("memcpy", "memset")}
    for name in ("nsm_write_all", "nsm_cbor_integer", "nsm_field"):
        layout[name] = issuer[name]
    layout.update(json.loads((HERE / "writer-layout.json").read_text()))
    return layout


def bind_writer(artifact, work, expected, layout):
    data = integration.bind_code(artifact, work, expected, layout)
    if native.elf._linked_data(data, NULL_LITERAL, 1, 4) != bytes([0xF6]):
        raise ValueError("Wrong linked CBOR null literal")


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = writer_layout()
    # bounded_memory.ml is shared with profiles that already loaded the ARM model.
    arm_base = work / "arm_base.ml"
    arm_base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [
        arm_base, STATIC / "bounded_memory.ml", STATIC / "memcpy_value.ml",
        HERE / "writer.ml", HERE / "writer_fields.ml",
    ]
    files = [
        artifact, Path(sys.executable).resolve(), Path(__file__),
        HERE / "layout.json", HERE / "writer-layout.json", integration.LAYOUT,
        *sources, Path(integration.__file__), Path(integration.prepare_reset.__file__),
        Path(native.__file__), Path(native.elf.__file__),
        Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
        Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json",
    ]
    digests = {str(path): native.sha(path) for path in files}
    bind_writer(artifact, work, expected, layout)
    digests.update({str(path): native.sha(path) for path in work.glob("*.bin")})
    variables = {
        name: ("ZDR_CAND_" if name in ("memcpy", "memset") else "ZDR_")
        + name.upper() + "_BIN"
        for name in layout
    }
    result = integration.replay_kernel(
        tools, work, fetch, timeout, digests, sources, NAMES, variables
    )
    if any(th.count("ensures arm") != 1 for th in result["theorems"].values()):
        raise ValueError("Missing a single native execution judgment")
    result.update(
        elf_sha256=expected,
        layout=layout,
        null_literal={"pc": hex(NULL_LITERAL), "bytes": "f6"},
        greatest_write_length=64,
        allocation_refinement_proved=False,
    )
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/nsm-writer"))
