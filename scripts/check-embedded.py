#!/usr/bin/env python3
"""Public end-to-end text fixtures for the self-contained model executable."""
import argparse
import gc
import json
from pathlib import Path
import platform
import subprocess
import time
import resource
import os
os.environ['HF_HUB_OFFLINE'] = '1'
os.environ['TOKENIZERS_PARALLELISM'] = 'false'
from qwen_provenance import verify_assets
ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--report', type=Path, default=ROOT / 'validation/embedded-reference.json',
                    help='Output report path; existing reference evidence can be preserved with a separate destination.')
args = parser.parse_args()
BINARY = ROOT / 'target/embedded/qwen-embedded'
provenance = verify_assets(BINARY)
manifest = json.loads((ROOT/'target/embedded/manifest.json').read_text())
for key, expected_value in {
    'model_revision': provenance['revision'],
    'expanded_f32_sha256': provenance['weights_sha256'],
    'executable_sha256': provenance['executable']['sha256'],
    'executable_bytes': provenance['executable']['bytes'],
}.items():
    if manifest.get(key) != expected_value:
        raise SystemExit(f'embedded manifest does not match the tested assets: {key}')
import torch
from transformers import AutoTokenizer, AutoModelForCausalLM
snapshot = (ROOT/'.tools/qwen3/snapshot.txt').read_text().strip()
torch.set_num_threads(4)
tokenizer = AutoTokenizer.from_pretrained(snapshot, local_files_only=True)
model = AutoModelForCausalLM.from_pretrained(snapshot, local_files_only=True,
    torch_dtype=torch.float32, attn_implementation='eager').eval()
users = ['Name two planets.', 'What is 2 + 2?', 'Say hello in French.', 'こんにちは。']
expected = []
with torch.inference_mode():
    for user in users:
        ids = tokenizer.apply_chat_template([{'role':'user','content':user}], tokenize=True,
            add_generation_prompt=True, enable_thinking=False, return_tensors='pt')
        output = model.generate(ids, attention_mask=torch.ones_like(ids), do_sample=False,
            max_new_tokens=8, pad_token_id=tokenizer.eos_token_id)
        expected.append(tokenizer.decode(output[0,ids.shape[1]:], skip_special_tokens=True,
            clean_up_tokenization_spaces=False))
del model, output
gc.collect()
records = []
for user, wanted in zip(users, expected):
    start = time.monotonic()
    # The subprocess receives only a user message. There is no weight/tokenizer
    # file path argument, and cwd is unrelated to the workspace/model location.
    p = subprocess.run([str(BINARY), '8'], input=user, text=True, capture_output=True, cwd='/tmp')
    elapsed = time.monotonic() - start
    assert p.returncode == 0, p.stderr
    assert p.stdout == wanted+'\n', (user, wanted, p.stdout)
    records.append({'user':user, 'output':wanted, 'exact':True,
        'elapsed_seconds':elapsed, 'process_summary':p.stderr.strip()})
    print(json.dumps(records[-1],ensure_ascii=False), flush=True)
# This value is a high-water mark across the child runs, not per-request RSS.
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
if platform.system() != 'Darwin': rss *= 1024
report = {'passed':True, 'provenance':provenance, 'cases':records,
    'max_child_rss_bytes':rss, 'worker_stack_budget_bytes':512*1024,
    'stack_note':'All cases ran on a thread requested with a 512KiB stack; not a peak-stack measurement.',
    'embedded_manifest':manifest,
    'scope':'Single-turn non-thinking chat, Rust tokenizer, losslessly packed BF16 weights with FP32 arithmetic, greedy decode, UTF8 output.'}
args.report.parent.mkdir(parents=True, exist_ok=True)
args.report.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print('PASS: embedded Rust text responses exactly match Transformers.',flush=True)
