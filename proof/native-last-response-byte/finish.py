"""Run the original Awaiting::finish for the fixed public ciphertext and all final octets."""

import hashlib
from pathlib import Path
import re
import subprocess

from client_second_vectors import build_linked_runner

FINISH = 0x385714
OPEN = 0x5137D0
SOME = 0x3857A4
NONE = 0x385858
LAYOUT = {
    "awaiting_finish": {
        "symbol": "_RNvMs0_NtCsbSgeWSRvq5_17confined_boundary6clientINtB5_8AwaitingINtNtB7_8noise_nk7ChannelNtNtCsdiQ2Hg3NSmC_12confined_tee5noise10PrimitivesEE6finishCsZi164Y2yG7_12nitro_client",
        "pc": "0x385714",
        "bytes": 396,
        "sha256": "bce145ab9a0545f95d96a77f40ed06f6e190ddf984610f8a90208242e3bf189f",
    }
}
HERE = Path(__file__).resolve().parent
PATTERN = re.compile(
    rb"^Trace \d+: [^\[]*\[[0-9a-f]+/([0-9a-f]+)/[0-9a-f]+/[0-9a-f]+\]"
)


def build(client, directory, clang, lld, expected):
    return build_linked_runner(
        client, directory, clang, lld, LAYOUT, (HERE / "finish.S").read_text(), expected
    )


def run(guest, directory, qemu, cpu, watch, key, prefix):
    if len(key) != 32 or len(prefix) != 31 or len(watch) != 13 or FINISH in watch:
        raise ValueError("invalid fixed arguments or native watch set")
    data = b"".join(key + prefix + bytes([octet]) for octet in range(256))
    locs = ",".join(f"{pc:#x}+4" for pc in sorted(watch | {FINISH}))
    logfile = directory / (cpu + ".log")
    result = subprocess.run(
        [
            qemu,
            "-cpu",
            cpu,
            "-one-insn-per-tb",
            "-d",
            "exec,nochain",
            "-dfilter",
            locs,
            "-D",
            logfile,
            guest,
        ],
        input=data,
        capture_output=True,
        timeout=90,
        check=True,
    )
    if result.stdout or result.stderr:
        raise ValueError("guest emitted unexpected output")
    runs = []
    for line in logfile.read_bytes().splitlines():
        m = PATTERN.match(line)
        if not m:
            raise ValueError("unexpected executed-PC trace")
        pc = int(m[1], 16)
        if pc == FINISH:
            runs.append([])
        elif pc in watch and runs:
            runs[-1].append(pc)
        else:
            raise ValueError("instruction outside the measured alphabet")
    if len(runs) != 256:
        raise ValueError("missing native finish call")
    return runs, hashlib.sha256(data).hexdigest()
