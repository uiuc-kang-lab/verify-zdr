#!/usr/bin/env python3
"""Observe the first real BF16 normalization call and its output for checkpoint rows."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from check_decoder import HERE, IMAGES
from embedding_breakpoint import command
from embedding_vectors import MODEL_RECORD, VOCAB, WIDTH, build_linked_runner

EMBED_RETURN = 0xb3ddf4
NORM = 0xb3a6c0
NORM_RETURN = 0xb3e3f4
SLICE_FAIL = 0xb95330
WEIGHT_OFFSET = 2 * WIDTH * VOCAB
LAYER_END = WEIGHT_OFFSET + 2 * 15_730_944
OBJ = 0x41000000
TOKENS = (0, 1, 17, 65535, 75968, 151934, 151935)


def stop_at(conn, pc):
    if command(conn, f"Z0,{pc:x},4") != "OK" or not command(conn, "c").startswith("T05"):
        raise ValueError(f"did not reach {pc:#x}")
    regs = struct.unpack_from("<33Q", bytes.fromhex(command(conn, "g")))
    if regs[32] != pc or command(conn, f"z0,{pc:x},4") != "OK":
        raise ValueError(f"unexpected debugger stop at {regs[32]:#x}")
    return regs


def memory(conn, address, size):
    result = bytearray()
    for offset in range(0, size, 256):
        block = min(size-offset, 256)
        data = bytes.fromhex(command(conn, f"m{address+offset:x},{block:x}"))
        if len(data) != block:
            raise ValueError("incomplete guest memory read")
        result.extend(data)
    return bytes(result)


def expanded(raw):
    return b"".join(b"\x00\x00" + raw[i:i+2] for i in range(0, len(raw), 2))


def f32(x):
    return struct.unpack("<f", struct.pack("<f", x))[0]


def reference(activation, weights):
    """Round each source operation to binary32 for these finite checkpoint inputs."""
    width = len(weights) // 2
    if width not in (128, WIDTH) or len(weights) != 2 * width:
        raise ValueError("unexpected normalization width")
    fmt = f"<{width}f"
    x = struct.unpack(fmt, activation)
    w = struct.unpack(fmt, expanded(weights))
    total = 0.0
    for value in x:
        total = f32(total + f32(value * value))
    regularized = f32(f32(total / width) + f32(1e-6))
    scale = f32(1.0 / f32(math.sqrt(regularized)))
    return struct.pack(fmt, *(f32(f32(value * scale) * weight) for value, weight in zip(x, w)))


def observe(conn, model, token, test_length):
    before = stop_at(conn, EMBED_RETURN)
    pointer, size = struct.unpack("<QQ", memory(conn, OBJ+8, 16))
    if size != 1_192_099_840 or before[19] != OBJ:
        raise ValueError("unexpected decoder owner or model length")
    model.seek(2*WIDTH*token)
    activation = expanded(model.read(2*WIDTH))
    if memory(conn, OBJ+104, 4*WIDTH) != activation:
        raise ValueError("embedding return differs from the model")
    if test_length is not None:
        # Change only the test process's descriptor after successful embedding.
        encoded = struct.pack("<Q", test_length)
        if command(conn, f"M{OBJ+16:x},8:{encoded.hex()}") != "OK":
            raise ValueError("failed to install the test model length")
    if test_length is not None and test_length < LAYER_END:
        error = stop_at(conn, SLICE_FAIL)
        if error[:3] != (WEIGHT_OFFSET, LAYER_END, test_length) or error[30] != 0xb3f560:
            raise ValueError("wrong native layer slice failure")
        return
    entry = stop_at(conn, NORM)
    if entry[:5] != (OBJ+104, WIDTH, before[31]+272, OBJ+4200, WIDTH):
        raise ValueError("wrong first norm ABI")
    if entry[31] != before[31] or entry[30] != NORM_RETURN:
        raise ValueError("wrong stack or BF16 return site")
    kind, start, size = struct.unpack("<3Q", memory(conn, entry[2], 24))
    if (kind, start, size) != (2, pointer+WEIGHT_OFFSET, 2*WIDTH):
        raise ValueError("norm descriptor differs from the model's first layer")
    model.seek(WEIGHT_OFFSET)
    weights = model.read(2*WIDTH)
    if memory(conn, start, size) != weights or memory(conn, entry[0], 4*WIDTH) != activation:
        raise ValueError("norm inputs differ from the checkpoint")
    wanted = reference(activation, weights)
    after = stop_at(conn, NORM_RETURN)
    if after[31] != before[31] or memory(conn, OBJ+4200, 4*WIDTH) != wanted:
        raise ValueError("normalized activation differs from the binary32 reference")


def case(args, model, token, directory, test_length=None, observer=observe):
    path = directory / "norm.sock"
    path.unlink(missing_ok=True)
    with subprocess.Popen([*args[:-1], "-g", str(path), args[-1]], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          pass_fds=(model.fileno(),)) as proc:
        try:
            proc.stdin.write(struct.pack("<4Q", 3, token, VOCAB, model.fileno()))
            proc.stdin.close()
            with socket.socket(socket.AF_UNIX) as conn:
                conn.settimeout(20)
                for _ in range(300):
                    try:
                        conn.connect(str(path))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        if proc.poll() is not None:
                            raise RuntimeError(proc.stderr.read().decode())
                        time.sleep(.01)
                else:
                    raise TimeoutError("QEMU debugger did not open")
                observer(conn, model, token, test_length)
        finally:
            proc.kill()
            proc.wait()


def run(elf, weights, clang, lld, qemu):
    with elf.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    entries = json.loads((HERE / "embedding-layout.json").read_text())
    entries.update(json.loads((HERE / "norm-call-layout.json").read_text()))
    entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    expected = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model:
        if weights.stat().st_size != expected["bytes"] or hashlib.file_digest(model,"sha256").hexdigest() != expected["sha256"]:
            raise ValueError("unexpected packed checkpoint")
        runner = build_linked_runner(elf, Path(tmp), clang, lld, entries,
                                     (HERE / "embedding_fixture.S").read_text(), digest)
        counts = {}
        for cpu in ("max", "cortex-a53"):
            args = [qemu, "-cpu", cpu, str(runner)]
            for token in TOKENS:
                case(args, model, token, Path(tmp))
            for bad in (WEIGHT_OFFSET, LAYER_END-1):
                case(args, model, 17, Path(tmp), bad)
            case(args, model, 17, Path(tmp), LAYER_END)
            counts[cpu] = {"normalized_checkpoint_rows":len(TOKENS), "exact_layer_boundary":1,
                           "truncated_layer_guards":2}
    return {"elf_sha256":digest, "packed_weights":expected, "tokens":TOKENS, "profiles":counts}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("weights",type=Path)
    p.add_argument("--clang",default="clang")
    p.add_argument("--lld",default="ld.lld")
    p.add_argument("--qemu",default="qemu-aarch64")
    args = p.parse_args()
    print(json.dumps(run(args.elf,args.weights,args.clang,args.lld,args.qemu),indent=2))
