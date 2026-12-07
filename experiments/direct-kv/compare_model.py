#!/usr/bin/env python3
"""Compare all live K/V cache words and vocabulary logits of one public model step."""

import argparse
import hashlib
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/model-decoder"))
from check_decoder import HERE as PROOFS
from embedding_vectors import MODEL_RECORD, build_linked_runner

FRAMED = "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"
CACHE = 28 * 2048 * 4
LOGITS = 151936 * 4

# After a successful decoder return, emit just the owned cache and logits on
# the caller's valid normal ABI. The fixture has no access to any retired stack.
EXPORT = """
  cmp w0,#255
  b.ne failed
  add x1,x24,#32,lsl #12
  mov x2,#229376
  bl emit_all
  add x1,x24,#96,lsl #12
  movz x2,#0x4600
  movk x2,#9,lsl #16
  bl emit_all
  mov x0,#0
  b finish
emit_all:
  mov x0,#1
  mov x8,#64
  svc #0
  cmp x0,#0
  b.le failed
  add x1,x1,x0
  subs x2,x2,x0
  b.ne emit_all
  ret
"""


def run(elf, expected, entries, weights, tokens, cpu, clang, lld, qemu):
    source = (PROOFS / "embedding_fixture.S").read_text()
    end = "  bl model_step\n  b failed\n"
    if source.count(end) != 1:
        raise ValueError("missing unique constructor/decoder return")
    source = source.replace(end, "  bl model_step\n" + EXPORT)
    outputs = []
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model:
        runner = build_linked_runner(
            elf, Path(tmp), clang, lld, entries, source, expected
        )
        for token in tokens:
            reply = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=struct.pack("<4Q", 3, token, 151936, model.fileno()),
                stdout=subprocess.PIPE,
                check=True,
                timeout=600,
                pass_fds=(model.fileno(),),
            )
            if len(reply.stdout) != CACHE + LOGITS:
                raise ValueError(f"short output for token {token}")
            outputs.append(reply.stdout)
    return outputs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("framed", "candidate", "weights"):
        p.add_argument(arg, type=Path)
    p.add_argument("--cpu", default="max")
    p.add_argument("--tokens", type=int, nargs="+", default=[17])
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    if not all(0 <= n < 151936 for n in a.tokens):
        raise ValueError("token outside vocabulary")
    packed = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with a.weights.open("rb") as model:
        if (
            a.weights.stat().st_size != packed["bytes"]
            or hashlib.file_digest(model, "sha256").hexdigest() != packed["sha256"]
        ):
            raise ValueError("wrong packed checkpoint")
    old = json.loads((PROOFS / "embedding-layout.json").read_text())
    old["decoder"] = json.loads((PROOFS / "layout.json").read_text())["decoder"]
    new = json.loads((HERE / "layout.json").read_text())
    args = (a.weights, a.tokens, a.cpu, a.clang, a.lld, a.qemu)
    reference = run(a.framed, FRAMED, old, *args)
    candidate = run(a.candidate, new["sha256"], new["entries"], *args)
    published = json.loads((PROOFS / "terminal-logit-evidence.json").read_text())[
        "images"
    ]["framed"]["checkpoint"]
    golden = published.get(a.cpu, {})
    records = []
    for token, x, y in zip(a.tokens, reference, candidate, strict=True):
        if x != y:
            raise ValueError(f"live outputs differ for public token {token}")
        logit_digest = hashlib.sha256(x[CACHE:]).hexdigest()
        known = golden.get("token") == token
        if known and logit_digest != golden["logits_sha256"]:
            raise ValueError("logits differ from the independent terminal reference")
        records.append(
            {
                "token": token,
                "cache_words": CACHE // 4,
                "cache_sha256": hashlib.sha256(x[:CACHE]).hexdigest(),
                "logit_words": LOGITS // 4,
                "logits_sha256": logit_digest,
                "matched_terminal_reference": known,
            }
        )
    print(
        json.dumps(
            {
                "reference": FRAMED,
                "candidate": new["sha256"],
                "packed_model": packed["sha256"],
                "cpu": a.cpu,
                "results": records,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
