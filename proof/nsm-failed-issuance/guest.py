"""Offline guest witness using a deliberately closed descriptor and no debugger."""

import json
from pathlib import Path
import struct
import subprocess
import tempfile

from wire_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "nsm-issuer"


def run(elf, digest, clang, lld, qemu):
    layout = json.loads((PREVIOUS / "layout.json").read_bytes())
    wire = json.loads((PREVIOUS / "wire-layout.json").read_bytes())
    layout["libc_start"] = wire["nsm_libc_start"]
    startup = (PREVIOUS / "response_fixture.S").read_text()
    marker = "// The debugger supplies"
    if startup.count(marker) != 1:
        raise ValueError("changed guest startup")
    assembly = (
        startup[: startup.index(marker)] + (HERE / "failure_fixture.S").read_text()
    )
    with tempfile.TemporaryDirectory(prefix="nsm-closed-fd-") as tmp:
        exe = build_linked_runner(elf, Path(tmp), clang, lld, layout, assembly, digest)
        child = subprocess.run(
            [qemu, exe],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=30,
            check=True,
        )
    errno, poison, first, second = struct.unpack("<IBBB", child.stdout)
    if not 1 <= errno <= 4095 or (poison, first, second) != (1, 19, 19):
        raise ValueError(
            "closed descriptor did not yield the expected two native results"
        )
    return dict(
        fd=-1,
        guest_errno=errno,
        poison=poison,
        first_error=first,
        same_handle_error=second,
    )
