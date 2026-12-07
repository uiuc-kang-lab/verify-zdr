#!/usr/bin/env python3
"""Full-context FP32 parity at selected positions against pinned Transformers.

This host validation intentionally saves public synthetic tokens and logits. It
does not run inside a confidential boundary. Only selected logit rows are saved,
and the reference prefills in chunks so a 2048-token run does not materialize a
2048 x vocabulary logits tensor. All vocabulary entries at selected positions
must pass the same tolerance used by compare-qwen.py.
"""
import argparse
import gc
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time
from qwen_provenance import file_sha256, require_same_assets, verify_assets

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '.tools/qwen3'
ATOL, RTOL = 0.002, 0.0002
VOCAB = 151936


def rss_bytes(value):
    return int(value if sys.platform == 'darwin' else value * 1024)


def measured_run(command):
    """wait4 attributes resource use to this child, rather than earlier runs."""
    start = time.monotonic()
    process = subprocess.Popen(command)
    _, status, usage = os.wait4(process.pid, 0)
    process.returncode = os.waitstatus_to_exitcode(status)
    result = {'elapsed_seconds': time.monotonic() - start,
              'peak_rss_bytes': rss_bytes(usage.ru_maxrss),
              'user_cpu_seconds': usage.ru_utime, 'system_cpu_seconds': usage.ru_stime}
    if process.returncode:
        raise subprocess.CalledProcessError(process.returncode, command)
    return result


def reference(args, out):
    provenance = verify_assets()
    os.environ['HF_HUB_OFFLINE'] = '1'
    os.environ['TOKENIZERS_PARALLELISM'] = 'false'
    import numpy as np
    import torch
    import transformers
    from transformers import AutoModelForCausalLM, AutoTokenizer

    torch.set_num_threads(args.threads)
    torch.manual_seed(0)
    snapshot = (DATA / 'snapshot.txt').read_text().strip()
    tokenizer = AutoTokenizer.from_pretrained(snapshot, local_files_only=True)
    # A public varied passage exercises rotary positions across the full range.
    passage = ('The archive lists numbered observations about rivers, mountains, '
               'birds, algorithms, and distant planets. At dawn a blue bird flew '
               'over the river; by evening the researchers had counted 17 birds. '
               'Compare each observation carefully before writing the next entry. ')
    period = tokenizer.encode(passage, add_special_tokens=False)
    tokens = (period * ((args.tokens + len(period) - 1) // len(period)))[:args.tokens]
    defaults = [0, 1, 31, 127, 255, 511, 1023, 1535, args.tokens - 2, args.tokens - 1]
    positions = sorted(set(p for p in defaults if 0 <= p < args.tokens))
    (out / 'inputs.txt').write_text(' '.join(map(str, tokens)) + '\n')
    (out / 'positions.txt').write_text(' '.join(map(str, positions)) + '\n')

    model = AutoModelForCausalLM.from_pretrained(snapshot, torch_dtype=torch.float32,
        attn_implementation='eager', local_files_only=True).eval()
    cache = None
    selected = []
    start = time.monotonic()
    with torch.inference_mode():
        for offset in range(0, len(tokens), args.chunk):
            end = min(offset + args.chunk, len(tokens))
            local = [p - offset for p in positions if offset <= p < end]
            # Even chunks without selected positions retain the KV cache, but
            # compute only one discarded logits row to keep memory bounded.
            keep = torch.tensor(local, dtype=torch.long) if local else 1
            output = model(torch.tensor([tokens[offset:end]]),
                past_key_values=cache, use_cache=True, logits_to_keep=keep)
            cache = output.past_key_values
            if local:
                selected.append(output.logits[0].numpy().copy())
            print(f'Reference context: {end}/{len(tokens)}', flush=True)
    logits = np.concatenate(selected, axis=0)
    assert logits.shape == (len(positions), VOCAB)
    logits.astype('<f4').tofile(out / 'reference.f32')
    info = {'tokens': len(tokens), 'positions': positions, 'chunk_tokens': args.chunk,
            'torch': importlib.metadata.version('torch'),
            'transformers': importlib.metadata.version('transformers'),
            'runtime_versions': {'torch': torch.__version__, 'transformers': transformers.__version__},
            'precision': 'FP32 weights, activations and KV; CPU eager reference',
            'inference_seconds': time.monotonic() - start,
            'peak_rss_bytes': rss_bytes(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),
            'threads': args.threads, 'provenance': provenance,
            'reference_script_sha256': file_sha256(Path(__file__)),
            'inputs_sha256': file_sha256(out / 'inputs.txt'),
            'positions_sha256': file_sha256(out / 'positions.txt')}
    (out / 'reference.json').write_text(json.dumps(info, indent=2) + '\n')
    del model, cache, output, selected, logits
    gc.collect()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tokens', type=int, default=2048)
    parser.add_argument('--chunk', type=int, default=64)
    parser.add_argument('--threads', type=int, default=4)
    parser.add_argument('--out', type=Path, default=ROOT / 'target/qwen-long-context')
    parser.add_argument('--reference-only', action='store_true', help=argparse.SUPPRESS)
    parser.add_argument('--reuse-reference', action='store_true',
                        help='Reuse an existing reference with identical requested settings')
    args = parser.parse_args()
    if not 1 <= args.tokens <= 2048 or args.chunk < 1 or args.threads < 1:
        parser.error('tokens must be 1..2048; chunk and threads must be positive')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.reference_only:
        reference(args, out)
        return
    executable = ROOT / 'target/release/examples/qwen_logits'
    if not executable.exists():
        parser.error('build --release --features decoder --example qwen_logits first')
    provenance = verify_assets(executable)
    reference_resources = None
    if not args.reuse_reference:
        # A separate process releases the reference model before Rust runs.
        reference_resources = measured_run([sys.executable, str(Path(__file__).resolve()),
            '--reference-only', '--tokens', str(args.tokens), '--chunk', str(args.chunk),
            '--threads', str(args.threads), '--out', str(out)])
    info = json.loads((out / 'reference.json').read_text())
    if info['tokens'] != args.tokens or info['chunk_tokens'] != args.chunk:
        parser.error('saved reference settings differ from requested settings')
    require_same_assets(info['provenance'], provenance)
    if info['threads'] != args.threads or info['reference_script_sha256'] != file_sha256(Path(__file__)):
        parser.error('saved reference thread count or script version differs')
    for package in ('torch', 'transformers'):
        if info[package] != importlib.metadata.version(package):
            parser.error('saved reference package version differs: ' + package)
    for filename, key in [('inputs.txt', 'inputs_sha256'), ('positions.txt', 'positions_sha256')]:
        if info[key] != file_sha256(out / filename):
            parser.error('saved input file changed: ' + filename)
    (out / 'rust/0.f32').unlink(missing_ok=True)
    rust_resources = measured_run([str(executable), str(DATA / 'weights.f32'),
        str(out / 'inputs.txt'), str(out / 'rust'), str(out / 'positions.txt')])
    import numpy as np
    shape = (len(info['positions']), VOCAB)
    expected = np.fromfile(out / 'reference.f32', dtype='<f4').reshape(shape)
    actual = np.fromfile(out / 'rust/0.f32', dtype='<f4').reshape(shape)
    difference = np.abs(actual - expected)
    finite = np.isfinite(actual) & np.isfinite(expected)
    within = finite & (difference <= ATOL + RTOL * np.abs(expected))
    cases = []
    for row, position in enumerate(info['positions']):
        cases.append({'position': position, 'all_logits_close': bool(within[row].all()),
            'max_abs_error': float(difference[row].max()),
            'rmse': float(np.sqrt(np.mean(difference[row] ** 2))),
            'rust_top1': int(actual[row].argmax()), 'reference_top1': int(expected[row].argmax())})
    passed = bool(within.all())
    report = {'passed': passed, 'reference': info, 'atol': ATOL, 'rtol': RTOL,
        'all_positions_compared': args.tokens == len(info['positions']),
        'model': json.loads((ROOT / 'models/qwen3-0.6b.json').read_text()),
        'weights_sha256': provenance['weights_sha256'], 'provenance': provenance,
        'platform': platform.platform(), 'reference_process': reference_resources,
        'rust_process': rust_resources, 'saved_logits_bytes_per_engine': expected.nbytes,
        'reference_output_sha256': file_sha256(out / 'reference.f32'),
        'rust_output_sha256': file_sha256(out / 'rust/0.f32'),
        'cases': cases}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'passed': passed, 'tokens': args.tokens,
        'selected_positions': len(cases), 'rust_process': rust_resources, 'cases': cases}), flush=True)
    if not passed:
        raise SystemExit('Long-context parity failed; see ' + str(out / 'report.json'))


if __name__ == '__main__':
    main()
