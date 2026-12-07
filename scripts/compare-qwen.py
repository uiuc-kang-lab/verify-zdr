#!/usr/bin/env python3
"""Compare all Rust logits to pinned Transformers FP32 eager CPU inference.

Fixtures are public synthetic prompts. This host test intentionally persists
inputs/outputs; it is not part of the no_std runtime or a privacy demonstration.
"""
import gc
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import time
os.environ['HF_HUB_OFFLINE'] = '1'
os.environ['TOKENIZERS_PARALLELISM'] = 'false'
import numpy as np
import torch
import transformers
from qwen_provenance import verify_assets
from transformers import AutoModelForCausalLM, AutoTokenizer

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '.tools/qwen3'
OUT = ROOT / 'target/qwen-reference'
OUT.mkdir(parents=True, exist_ok=True)
provenance = verify_assets(ROOT / "target/release/examples/qwen_logits")
ATOL, RTOL = 0.002, 0.0002  # Fixed before running; every individual logit must pass.
GENERATE = 8
torch.set_num_threads(4)
torch.manual_seed(0)
snapshot = (DATA / 'snapshot.txt').read_text().strip()
tokenizer = AutoTokenizer.from_pretrained(snapshot, local_files_only=True)
model = AutoModelForCausalLM.from_pretrained(snapshot, torch_dtype=torch.float32,
    attn_implementation='eager', local_files_only=True).eval()
texts = ['The capital of France is', '2 + 2 =', 'def fibonacci(n):\n',
         'Bonjour ! Comment allez-vous ? 你好，世界！']
cases = [(f'plain-{i}', tokenizer.encode(text, add_special_tokens=False)) for i, text in enumerate(texts)]
cases += [('chat', tokenizer.apply_chat_template([{'role': 'user', 'content': 'Name two planets.'}],
    tokenize=True, add_generation_prompt=True, enable_thinking=False))]
cases += [('long-128', tokenizer.encode('One two three four five six seven eight. ' * 24,
    add_special_tokens=False)[:128])]
cases += [('single', [tokenizer.eos_token_id]), ('reset-repeat', cases[0][1].copy())]
records = []
all_ids = []
start = time.monotonic()
with torch.inference_mode():
    for index, (name, prompt) in enumerate(cases):
        output = model(torch.tensor([prompt]), use_cache=True)
        blocks = [output.logits[0].numpy().copy()]
        cache = output.past_key_values
        ids = list(prompt)
        generated = []
        for _ in range(GENERATE):
            token = int(output.logits[0, -1].argmax())
            ids.append(token)
            generated.append(token)
            output = model(torch.tensor([[token]]), past_key_values=cache, use_cache=True)
            cache = output.past_key_values
            blocks.append(output.logits[0].numpy().copy())
        reference = np.concatenate(blocks)
        reference.astype('<f4').tofile(OUT / f'reference-{index}.f32')
        records.append({'name': name, 'prompt_tokens': len(prompt), 'positions': len(ids),
            'generated_ids': generated, 'generated_text': tokenizer.decode(generated)})
        all_ids.append(ids)
        print(f'Reference {name}: {len(ids)} positions', flush=True)
del model, output, cache, blocks, reference
gc.collect()
(OUT / 'inputs.txt').write_text(''.join(' '.join(map(str, ids)) + '\n' for ids in all_ids))
subprocess.run([str(ROOT / 'target/release/examples/qwen_logits'), str(DATA / 'weights.f32'),
    str(OUT / 'inputs.txt'), str(OUT / 'rust')], check=True)
passed = True
for index, record in enumerate(records):
    reference = np.fromfile(OUT / f'reference-{index}.f32', dtype='<f4').reshape(-1, 151936)
    actual = np.fromfile(OUT / f'rust/{index}.f32', dtype='<f4').reshape(reference.shape)
    difference = np.abs(actual - reference)
    finite = bool(np.isfinite(actual).all() and np.isfinite(reference).all())
    close = finite and bool((difference <= ATOL + RTOL * np.abs(reference)).all())
    top1 = int((actual.argmax(-1) == reference.argmax(-1)).sum())
    prompt_len = record['prompt_tokens']
    # Equality at these positions proves the teacher-forced generated sequence
    # is also exactly the Rust free-running greedy sequence, by induction.
    generation_matches = bool(np.array_equal(actual.argmax(-1)[prompt_len-1:-1], record['generated_ids']))
    record.update(max_abs_error=float(difference.max()), rmse=float(np.sqrt(np.mean(difference**2))),
        all_logits_close=close, top1_matches=top1, greedy_generation_matches=generation_matches)
    passed &= close and generation_matches
    print(json.dumps(record), flush=True)
reset_identical = (OUT / 'rust/0.f32').read_bytes() == (OUT / 'rust/7.f32').read_bytes()
passed &= reset_identical
report = {'provenance': provenance, 'passed': bool(passed), 'model': json.loads((ROOT / 'models/qwen3-0.6b.json').read_text()),
    'torch': torch.__version__, 'transformers': transformers.__version__, 'platform': platform.platform(),
    'precision': 'FP32 weights, activations and KV; CPU eager reference',
    'atol': ATOL, 'rtol': RTOL, 'reset_bit_identical': reset_identical,
    'weights_sha256': hashlib.file_digest((DATA / 'weights.f32').open('rb'), 'sha256').hexdigest(),
    'elapsed_seconds': time.monotonic() - start, 'cases': records}
(OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
assert passed, 'Qwen parity check failed; see target/qwen-reference/report.json'
print('PASS: all logits within tolerance, greedy continuations match, reset is bit-identical.', flush=True)
