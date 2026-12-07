"""Call the original linked serde decoder on public fixtures under offline QEMU."""

import json
from pathlib import Path
import struct
import subprocess
import tempfile

from failure import ABSENT, ERR_TAG
from wire_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "nsm-issuer"


def guest_cases(elf, digest, cases, clang, lld, qemu):
    layouts = json.loads((PREVIOUS / "layout.json").read_bytes())
    wire = json.loads((PREVIOUS / "wire-layout.json").read_bytes())
    layout = {
        "nsm_deserialize": layouts["nsm_deserialize"],
        "libc_start": wire["nsm_libc_start"],
    }
    startup = (PREVIOUS / "response_fixture.S").read_text()
    marker = "// The debugger supplies"
    if startup.count(marker) != 1:
        raise ValueError("changed upstream guest startup")
    assembly = startup[: startup.index(marker)] + (HERE / "decoder.S").read_text()
    with tempfile.TemporaryDirectory(prefix="nsm-returned-") as temp:
        folder = Path(temp)
        runner = build_linked_runner(elf, folder, clang, lld, layout, assembly, digest)
        answers = {}
        for name, (payload, code) in cases.items():
            if len(payload) > 32:
                raise ValueError("unexpected response fixture")
            wire = bytes([len(payload)]) + payload.ljust(32, b"\xa5")
            for cpu in ("cortex-a72", "max"):
                child = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=wire,
                    capture_output=True,
                    timeout=25,
                    check=True,
                )
                tag, subcode = struct.unpack("<QB", child.stdout)
                if (tag, subcode) != ((ERR_TAG, code) if payload else (ABSENT, 255)):
                    raise ValueError(
                        "incorrect original serde decoder result for " + name
                    )
                answers.setdefault(name, {})[cpu] = {
                    "serde_tag": hex(tag),
                    "decoded_error_code": subcode if payload else None,
                }
        return answers
