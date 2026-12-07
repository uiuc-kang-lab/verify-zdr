#!/usr/bin/env python3
"""Package checked BF16 storage with FP32 arithmetic as a read-only linker object, without Rust parsing GBs of literals.

The tiny linker-symbol adapter in deployment/embedded.rs is outside the safe
no_std inference library. The object has no code or relocations.
"""
import hashlib
import json
from pathlib import Path
import platform
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'target/embedded'
OUT.mkdir(parents=True, exist_ok=True)
weights = ROOT / '.tools/qwen3/weights.f32'
baseline = json.loads((ROOT / 'validation/qwen3-reference.json').read_text())
lock = json.loads((ROOT / 'models/qwen3-0.6b.json').read_text())
if baseline.get('passed') is not True or baseline.get('model') != lock:
    raise SystemExit('baseline report must pass and identify the current model lock')
expected = baseline['weights_sha256']
if weights.stat().st_size != 2384199680:
    raise SystemExit('incorrect weight length')
with weights.open('rb') as file:
    digest = hashlib.file_digest(file, 'sha256').hexdigest()
if digest != expected:
    raise SystemExit('converted weight hash does not match validated model')
# The source checkpoint was BF16. Reject ANY value that would require rounding;
# this is a lossless representation change, not new numerical quantization.
import numpy as np
packed = ROOT / '.tools/qwen3/weights.bf16'
with weights.open('rb') as source, packed.with_suffix('.tmp').open('wb') as output:
    while chunk := source.read(4 * 1024 * 1024):
        words = np.frombuffer(chunk, dtype='<u4')
        if np.any(words & 0xffff):
            raise SystemExit('weight is not exactly representable as BF16')
        high = (words >> 16).astype('<u2')
        if not np.array_equal(high.astype('<u4') << 16, words):
            raise SystemExit('BF16 bit-exact roundtrip failed')
        high.tofile(output)
packed.with_suffix('.tmp').replace(packed)
with packed.open('rb') as file:
    packed_digest = hashlib.file_digest(file, 'sha256').hexdigest()
path = str(packed.resolve()).replace('\\', '\\\\').replace('"', '\\"')
if '\n' in path:
    raise SystemExit('newline in model path is unsupported')
if platform.system() == 'Darwin':
    header = '.section __DATA_CONST,__qwen\n.globl _qwen_weights\n.p2align 12\n_qwen_weights:'
else:
    header = '.section .qwen_weights,"a",@progbits\n.globl qwen_weights\n.p2align 12\nqwen_weights:'
(OUT / 'weights.ld').write_text('SECTIONS { .qwen_weights : ALIGN(4096) { KEEP(*(.qwen_weights)) } } INSERT AFTER .rodata;\n')
source = OUT / 'weights.S'
source.write_text(header + '\n.incbin "' + path + '"\n')
subprocess.run(['cc', '-c', str(source), '-o', str(OUT / 'weights.o')], check=True)
manifest = {'model_revision': lock['revision'],
            'expanded_f32_sha256': digest, 'weight_sha256': packed_digest, 'weight_bytes': packed.stat().st_size,
            'lossless_bf16_roundtrip_checked': True, 'arithmetic': 'FP32',
            'storage': 'original BF16 in read-only linker section; FP32 on read',
            'platform': platform.platform()}
(OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('Prepared checked read-only weights object.', flush=True)
