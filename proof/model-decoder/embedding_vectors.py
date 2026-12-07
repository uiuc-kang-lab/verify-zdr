#!/usr/bin/env python3
"""Compare complete native embedding rows with all BF16 patterns and the selected checkpoint."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from embedding_breakpoint import observe
from check_decoder import HERE, IMAGES, ROOT
from check_primitive_vectors import build_linked_runner

WIDTH = 1024
VOCAB = 151936
MODEL_RECORD = ROOT / "assurance/evidence/encrypted-model-linux-2026-11-28.json"


def verify_row(args, operation, token, data, model=None):
    header = struct.pack("<4Q", operation, token, VOCAB, model.fileno() if model else 0)
    result = subprocess.run(args, input=header + (b"" if model else data),
                            pass_fds=(model.fileno(),) if model else (), capture_output=True,
                            check=True, timeout=10)
    expanded = b"".join(b"\0\0" + data[i:i+2] for i in range(0, len(data), 2))
    if result.stdout != b"\xff"*8 + expanded + b"\xff"*8:
        raise ValueError(f"native BF16 row or adjacent canary differs for token {token}")


def run(elf, weights, clang, lld, qemu):
    with elf.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model:
        if weights.stat().st_size != record["bytes"] or hashlib.file_digest(model, "sha256").hexdigest() != record["sha256"]:
            raise ValueError("unexpected packed Qwen3 model")
        entries = json.loads((HERE / "embedding-layout.json").read_text())
        entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
        runner = build_linked_runner(elf, Path(tmp), clang, lld, entries,
                                     (HERE / "embedding_fixture.S").read_text(), digest)
        # Every one of the 65,536 BF16 encodings appears once in these 64 rows.
        # Distinct token positions also test the 2048-byte row stride.
        tokens = [0, 1, 17, 1000, 65535, 65536, VOCAB//2, VOCAB-2, VOCAB-1]
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            args = [qemu, "-cpu", cpu, str(runner)]
            for chunk in range(64):
                row = struct.pack("<1024H", *range(chunk*WIDTH, (chunk+1)*WIDTH))
                verify_row(args, 0, (chunk*4537) % VOCAB, row)
            for token in tokens:
                model.seek(token*WIDTH*2)
                verify_row(args, 1, token, model.read(WIDTH*2), model)
            errors = [(VOCAB, VOCAB, 0, 3), (VOCAB+1, 0, 2, 3), (2**64-1, VOCAB, 2, 3),
                      (0, VOCAB-1, 0, 4), (VOCAB-1, VOCAB+1, 2, 4),
                      (0, VOCAB, 2, 2), (VOCAB-1, VOCAB, 2**64-1, 2)]
            for token, length, pos, wanted in errors:
                case = struct.pack("<4Q", 2, token, length, pos)
                result = subprocess.run(args, input=case, capture_output=True, check=True, timeout=10)
                if result.stdout != struct.pack("<Q", wanted):
                    raise ValueError(f"unexpected Decoder::step guard for {(token,length,pos)}")
            for token in (0, VOCAB//2, VOCAB-1):
                observe(args,model,token,Path(tmp))
            profiles[cpu] = {"constructor_step_activations":3, "synthetic_rows": 64, "model_rows": len(tokens), "step_errors": len(errors)}
        return {"elf_sha256": digest, "weights": record, "model_tokens": tokens, "profiles": profiles}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("weights", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.weights, args.clang, args.lld, args.qemu), indent=2))
