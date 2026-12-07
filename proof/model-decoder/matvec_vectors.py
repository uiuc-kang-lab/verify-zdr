#!/usr/bin/env python3
"""Compare every byte of the real layer-zero Q, K and V for checkpoint tokens."""

import argparse
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

import numpy as np
from check_decoder import HERE, IMAGES
from embedding_vectors import MODEL_RECORD, WIDTH, VOCAB, build_linked_runner
from norm_call_vectors import OBJ, WEIGHT_OFFSET, NORM_RETURN, expanded, memory, reference, stop_at

# Offset in the layer in BF16 elements, output rows and offset into the decoder.
TABLE = (("Q", 1024, 2048, 8296), ("K", 2098176, 1024, 16488), ("V", 3146752, 1024, 20584))
RETURNS = (0xB3E41C, 0xB3E454, 0xB3E484)
TOKENS = (0, 17, 151935)


def checkpoint_matrix(model, byte_offset, rows, activation):
    """Independent BF16 eight-lane reference for the linked checkpoint matrices."""
    width = len(activation) // 4
    if width % 8 or rows % 32:
        raise ValueError("unaligned checkpoint matrix shape")
    x = np.frombuffer(activation, dtype="<f4").reshape(1, width // 8, 8)
    model.seek(byte_offset)
    dst = []
    for _ in range(0, rows, 32):
        raw = model.read(2 * 32 * width)
        if len(raw) != 2 * 32 * width:
            raise ValueError("truncated checkpoint matrix")
        weights = (
            (np.frombuffer(raw, dtype="<u2").astype("<u4") << 16)
            .view("<f4")
            .reshape(32, width // 8, 8)
        )
        # Separate binary32 ufuncs, no BLAS, tree reduction or contraction.
        product = np.multiply(weights, x, dtype=np.float32)
        accumulators = np.zeros((32, 8), dtype=np.float32)
        for group in range(width // 8):
            np.add(accumulators, product[:, group, :], out=accumulators)
        dot = np.zeros(32, dtype=np.float32)
        for lane in range(8):
            np.add(dot, accumulators[:, lane], out=dot)
        if not np.isfinite(dot).all():
            raise ValueError("finite checkpoint reference expected")
        dst.append(dot.astype("<f4", copy=False).tobytes())
    return b"".join(dst)


def checkpoint_projection(model, token):
    model.seek(2 * WIDTH * token)
    inputs = expanded(model.read(2 * WIDTH))
    model.seek(WEIGHT_OFFSET)
    normalized = reference(inputs, model.read(2 * WIDTH))
    outputs = [
        checkpoint_matrix(model, WEIGHT_OFFSET + 2 * offset, rows, normalized)
        for _, offset, rows, _ in TABLE
    ]
    return normalized, outputs


def case(qemu, cpu, runner, directory, model, token, expected):
    sock = directory / "qkv.sock"
    sock.unlink(missing_ok=True)
    with subprocess.Popen(
        [qemu, "-cpu", cpu, "-g", str(sock), runner],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        pass_fds=(model.fileno(),),
    ) as proc:
        try:
            proc.stdin.write(struct.pack("<4Q", 3, token, VOCAB, model.fileno()))
            proc.stdin.close()
            with socket.socket(socket.AF_UNIX) as conn:
                conn.settimeout(35)
                for _ in range(300):
                    try:
                        conn.connect(str(sock))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        if proc.poll() is not None:
                            raise RuntimeError(proc.stderr.read().decode())
                        time.sleep(0.01)
                else:
                    raise TimeoutError("QEMU debugger did not open")
                abi = stop_at(conn, NORM_RETURN)
                model_ptr, model_len = struct.unpack("<QQ", memory(conn, OBJ + 8, 16))
                if model_len != 1_192_099_840 or memory(conn, OBJ + 4200, 4 * WIDTH) != expected[0]:
                    raise ValueError("the verified checkpoint normalization differs")
                for j, (name, offset, rows, out) in enumerate(TABLE):
                    args = stop_at(conn, 0xB3F6B4)
                    desc = struct.unpack("<3Q", memory(conn, args[0], 24))
                    if (
                        args[:5] != (abi[31] + 272, OBJ + 4200, WIDTH, OBJ + out, rows)
                        or args[30] != RETURNS[j]
                        or desc != (2, model_ptr + WEIGHT_OFFSET + 2 * offset, 2 * WIDTH * rows)
                    ):
                        raise ValueError(f"bad {name} call for token {token}")
                    ret = stop_at(conn, RETURNS[j])
                    if ret[31] != abi[31] or memory(conn, OBJ + out, 4 * rows) != expected[1][j]:
                        raise ValueError(f"actual {name} words differ for token {token}")
                for j, (name, _, rows, out) in enumerate(TABLE):
                    if memory(conn, OBJ + out, 4 * rows) != expected[1][j]:
                        raise ValueError(f"subsequent projection changed {name}")
                if memory(conn, OBJ + 4200, 4 * WIDTH) != expected[0]:
                    raise ValueError("projection clobbered the normalized activation")
        finally:
            proc.kill()
            proc.wait()


def arithmetic_cases():
    from fractions import Fraction
    from norm_reference import encode

    one, minus_one = 0x3F800000, 0xBF800000
    # Lane 0 already contains -1. The next product rounds to +1 before
    # addition. A single fused operation would preserve its nonzero residual.
    xs = [0] * 24
    xs[0], xs[8] = minus_one, encode(Fraction(128, 129))
    weights = [0x3F80] * 48
    weights[8] = 0x3F81
    yield "separate_multiply_add", xs, weights
    # A column-major scalar sum loses the 1 between the two large values.
    xs = [0] * 24
    xs[0], xs[1], xs[8] = 0x4B800000, one, 0xCB800000
    yield "eight_chains", xs, [0x3F80] * 48
    yield (
        "nan_payloads",
        [0xFF812345, 0x7FC12345, 0x80000000, 0x7F800000] * 6,
        [0x7F83, 0xFFC4, 0x8000, 0] * 12,
    )
    yield (
        "gradual_and_zero",
        [0x1, 0x007FFFFF, 0x80000000, 0x80000001] * 6,
        [0x3F80, 0xBF00, 0x0080, 0x8001] * 12,
    )


def word_reference(xs, ws, dn):
    from norm_reference import op

    out = []
    for row in range(2):
        lanes = [0] * 8
        for i, x in enumerate(xs):
            z = op("mul", x, ws[row * len(xs) + i] << 16, dn)
            lanes[i % 8] = op("add", lanes[i % 8], z, dn)
        result = op("add", lanes[0], 0, dn)
        for v in lanes[1:]:
            result = op("add", result, v, dn)
        out.append(result)
    return out


def diagnostic_vectors(runner, cpu, qemu):
    from norm_reference import encode, finite, op

    for name, xs, ws in arithmetic_cases():
        for dn in (False, True):
            expected = word_reference(xs, ws, dn)
            if name == "separate_multiply_add":
                fused = encode(finite(xs[8]) * finite(ws[8] << 16) - 1)
                if expected[0] != 0 or fused == expected[0]:
                    raise ValueError("test does not distinguish contraction")
            if name == "eight_chains":
                serial = 0
                for x, w in zip(xs, ws):
                    serial = op("add", serial, op("mul", x, w << 16, dn), dn)
                if expected[0] != 0x3F800000 or serial == expected[0]:
                    raise ValueError("test does not distinguish a linear fold")
            fpcr = int(dn) << 25
            data = struct.pack("<Q24I48H", fpcr, *xs, *ws)
            actual = subprocess.run(
                [qemu, "-cpu", cpu, runner], input=data, capture_output=True, check=True, timeout=15
            )
            wanted = struct.pack("<Q2IQQ", 2**64 - 1, *expected, 2**64 - 1, fpcr)
            if actual.stdout != wanted:
                raise ValueError(f"{cpu} DN={dn} {name} differs in output, FPCR or canaries")


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    entries = {}
    for file in (
        "embedding-layout.json",
        "norm-call-layout.json",
        "norm-sqrt-layout.json",
        "matvec-layout.json",
    ):
        entries.update(json.loads((HERE / file).read_text()))
    entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model:
        if (
            weights.stat().st_size != record["bytes"]
            or hashlib.file_digest(model, "sha256").hexdigest() != record["sha256"]
        ):
            raise ValueError("wrong packed checkpoint")
        d = Path(tmp)
        runner = build_linked_runner(
            elf, d, clang, lld, entries, (HERE / "embedding_fixture.S").read_text(), digest
        )
        synthetic = d / "direct"
        synthetic.mkdir()
        direct_runner = build_linked_runner(
            elf,
            synthetic,
            clang,
            lld,
            {"matvec": entries["matvec"]},
            (HERE / "matvec_fixture.S").read_text(),
            digest,
        )
        expected = {t: checkpoint_projection(model, t) for t in TOKENS}
        for cpu in ("max", "cortex-a53"):
            diagnostic_vectors(direct_runner, cpu, qemu)
            for token in TOKENS:
                case(qemu, cpu, runner, d, model, token, expected[token])
    return {
        "elf_sha256": digest,
        "packed_weights": record,
        "tokens": TOKENS,
        "cpu": ["max", "cortex-a53"],
        "final_qkv_words": 2 * len(TOKENS) * sum(rows for _, _, rows, _ in TABLE),
        "qkv_sha256_by_token": {
            t: [hashlib.sha256(b).hexdigest() for b in expected[t][1]] for t in TOKENS
        },
        "direct_fpcr_cases": 16,
        "direct_words": 32,
        "numpy_version": np.__version__,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
