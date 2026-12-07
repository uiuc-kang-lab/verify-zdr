#!/usr/bin/env python3
"""Compare autonomous Rust greedy generation to pinned Transformers.generate.

Public synthetic fixtures are intentionally persisted by these host-only tools.
Rust receives only prompt IDs, limits and a cancellation schedule: reference
continuation tokens are never supplied to the Rust process.
"""
import argparse
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time
from qwen_provenance import file_sha256, require_same_assets, verify_assets

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '.tools/qwen3'
EOS = [151643, 151645]
VOCAB = 151936


def measured_run(command):
    start = time.monotonic()
    process = subprocess.Popen(command)
    _, status, usage = os.wait4(process.pid, 0)
    process.returncode = os.waitstatus_to_exitcode(status)
    result = {'elapsed_seconds': time.monotonic() - start,
        'peak_rss_bytes': int(usage.ru_maxrss if sys.platform == 'darwin' else usage.ru_maxrss * 1024),
        'user_cpu_seconds': usage.ru_utime, 'system_cpu_seconds': usage.ru_stime}
    if process.returncode:
        raise subprocess.CalledProcessError(process.returncode, command)
    return result


def prepare_reference(args, out):
    provenance = verify_assets()
    os.environ['HF_HUB_OFFLINE'] = '1'
    os.environ['TOKENIZERS_PARALLELISM'] = 'false'
    import torch
    import transformers
    from transformers import AutoModelForCausalLM, AutoTokenizer
    torch.set_num_threads(args.threads)
    torch.manual_seed(0)
    snapshot = (DATA / 'snapshot.txt').read_text().strip()
    tokenizer = AutoTokenizer.from_pretrained(snapshot, local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(snapshot, torch_dtype=torch.float32,
        attn_implementation='eager', local_files_only=True).eval()

    def greedy(prompt, maximum, capacity):
        allowed = min(maximum, capacity - len(prompt))
        if not allowed:
            return [], 'OutputLimit' if maximum == 0 else 'ContextLimit'
        with torch.inference_mode():
            inputs = torch.tensor([prompt])
            result = model.generate(inputs, attention_mask=torch.ones_like(inputs),
                max_new_tokens=allowed, do_sample=False, num_beams=1,
                eos_token_id=EOS, pad_token_id=EOS[0], use_cache=True)
        generated = result[0, len(prompt):].tolist()
        reason = ('Eos' if generated[-1] in EOS else
                  'OutputLimit' if len(generated) == maximum else 'ContextLimit')
        return generated, reason

    def success(name, prompt, maximum=8, capacity=128):
        generated, reason = greedy(prompt, maximum, capacity)
        print(f'Reference {name}: {len(generated)} tokens, {reason}', flush=True)
        return {'name': name, 'prompt': prompt, 'generated_ids': generated,
            'generated_text': tokenizer.decode(generated), 'status': 'ok',
            'stop_reason': reason, 'error': None}

    texts = [('plain', 'The capital of France is'), ('code', 'def fibonacci(n):\n'),
             ('multilingual', 'Bonjour ! Comment allez-vous ? 你好，世界！')]
    normal = [success(name, tokenizer.encode(text, add_special_tokens=False)) for name, text in texts]
    chat = tokenizer.apply_chat_template([{'role': 'user', 'content': 'Reply with exactly the word OK.'}],
        tokenize=True, add_generation_prompt=True, enable_thinking=False)
    chat_ids, _ = greedy(chat, 64, 256)
    if not chat_ids or chat_ids[-1] not in EOS:
        raise RuntimeError('EOS fixture did not reach EOS within 64 reference tokens')
    # This is a fixed prompt fixture ending just before EOS; Rust must generate
    # EOS itself, not receive it as an input or teacher-forced continuation.
    eos_prompt = chat + chat_ids[:-1]
    normal.append(success('eos', eos_prompt))
    for name, prompt, error in [('empty', [], 'EmptyPrompt'),
            ('invalid-token', [VOCAB], 'InvalidToken'),
            ('too-long', [0] * 129, 'PromptTooLong')]:
        normal.append({'name': name, 'prompt': prompt, 'generated_ids': [],
            'status': 'error', 'stop_reason': None, 'error': error})
    repeat = dict(normal[0], name='reset-repeat')
    normal.append(repeat)
    prompt = normal[0]['prompt']
    capacity = len(prompt) + 2
    boundary = [success('context-limit', prompt, capacity=capacity),
                success('context-full', prompt + [0, 0], capacity=capacity)]
    zero = [success('zero-budget', prompt, maximum=0)]
    cancelled = {'name': 'cancelled', 'prompt': prompt, 'generated_ids': [],
        'status': 'ok', 'stop_reason': 'Cancelled', 'error': None}
    if normal[0]['generated_ids'][0] in EOS:
        raise RuntimeError('Partial-output cancellation fixture must not immediately produce EOS')
    groups = [
        {'name': 'normal', 'maximum': 8, 'capacity': 128, 'cases': normal},
        {'name': 'boundary', 'maximum': 8, 'capacity': capacity, 'cases': boundary},
        {'name': 'zero', 'maximum': 0, 'capacity': 128, 'cases': zero},
        {'name': 'cancel-entry', 'maximum': 8, 'capacity': 128, 'cancel_at_poll': 0,
         'cases': [dict(cancelled, name='cancel-entry')]},
        {'name': 'cancel-partial', 'maximum': 8, 'capacity': 128,
         'cancel_at_poll': len(prompt) + 2, 'cases': [dict(cancelled, name='cancel-partial')]},
    ]
    report = {'torch': importlib.metadata.version('torch'),
            'transformers': importlib.metadata.version('transformers'),
            'runtime_versions': {'torch': torch.__version__, 'transformers': transformers.__version__},
        'precision': 'FP32 weights, activations and KV; CPU eager reference',
        'reference_api': 'transformers.GenerationMixin.generate, greedy, one beam',
        'eos_ids': EOS, 'threads': args.threads, 'groups': groups,
        'provenance': provenance, 'reference_script_sha256': file_sha256(Path(__file__))}
    input_hashes = {}
    for group in groups:
        path = out / group['name']
        path.mkdir(parents=True, exist_ok=True)
        (path / 'inputs.txt').write_text(''.join(
            ' '.join(map(str, case['prompt'])) + '\n' for case in group['cases']))
        input_hashes[group['name']] = file_sha256(path / 'inputs.txt')
    report['inputs_sha256'] = input_hashes
    (out / 'reference.json').write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=4)
    parser.add_argument('--out', type=Path, default=ROOT / 'target/qwen-generation')
    parser.add_argument('--reference-only', action='store_true', help=argparse.SUPPRESS)
    parser.add_argument('--reuse-reference', action='store_true')
    args = parser.parse_args()
    if args.threads < 1:
        parser.error('threads must be positive')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.reference_only:
        prepare_reference(args, out)
        return
    executable = ROOT / 'target/release/examples/qwen_generate'
    if not executable.exists():
        parser.error('build --release --features decoder --example qwen_generate first')
    provenance = verify_assets(executable)
    reference_resources = None
    if not args.reuse_reference:
        reference_resources = measured_run([sys.executable, str(Path(__file__).resolve()),
            '--reference-only', '--threads', str(args.threads), '--out', str(out)])
    reference = json.loads((out / 'reference.json').read_text())
    require_same_assets(reference['provenance'], provenance)
    if reference['reference_script_sha256'] != file_sha256(Path(__file__)):
        parser.error('saved reference was created by a different script version')
    if reference['threads'] != args.threads:
        parser.error('saved reference thread count differs from requested settings')
    for package in ('torch', 'transformers'):
        if reference[package] != importlib.metadata.version(package):
            parser.error('saved reference package version differs: ' + package)
    passed = True
    records = []
    resources = {}
    for group in reference['groups']:
        path = out / group['name']
        if reference['inputs_sha256'][group['name']] != file_sha256(path / 'inputs.txt'):
            parser.error('saved input file changed: ' + group['name'])
        command = [str(executable), str(DATA / 'weights.f32'), str(path / 'inputs.txt'),
            str(path / 'rust'), str(group['maximum']), str(group['capacity'])]
        if 'cancel_at_poll' in group:
            command.append(str(group['cancel_at_poll']))
        resources[group['name']] = measured_run(command)
        cleanup = json.loads((path / 'rust/summary.json').read_text())
        passed &= cleanup['cache_zero_after_decoder_drop'] is True
        resources[group['name']]['cache_zero_after_decoder_drop'] = cleanup['cache_zero_after_decoder_drop']
        for index, expected in enumerate(group['cases']):
            actual = json.loads((path / f'rust/{index}.json').read_text())
            tokens = list(map(int, (path / f'rust/{index}.tokens').read_text().split()))
            same = (tokens == expected['generated_ids']
                and actual['generated'] == len(tokens)
                and actual['status'] == expected['status']
                and actual['stop_reason'] == expected['stop_reason']
                and actual['error'] == expected['error']
                and actual['output_logits_cleanup_checked'] is True)
            passed &= same
            record = {'name': expected['name'], 'passed': same,
                'prompt_tokens': len(expected['prompt']), 'expected_ids': expected['generated_ids'],
                'actual_ids': tokens, 'actual': actual,
                'expected_stop_reason': expected['stop_reason'], 'expected_error': expected['error']}
            records.append(record)
            print(json.dumps(record), flush=True)
    report = {'passed': bool(passed), 'reference': {key: value for key, value in reference.items() if key != 'groups'},
        'model': json.loads((ROOT / 'models/qwen3-0.6b.json').read_text()),
        'weights_sha256': provenance['weights_sha256'], 'provenance': provenance,
        'platform': platform.platform(), 'reference_process': reference_resources,
        'rust_processes': resources, 'cases': records}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    if not passed:
        raise SystemExit('Autonomous generation parity failed; see ' + str(out / 'report.json'))
    print('PASS: autonomous greedy tokens, EOS/limits, cancellation, errors and reset reuse.', flush=True)


if __name__ == '__main__':
    main()
