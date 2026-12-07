#!/usr/bin/env python3
"""Check successful NSM fill tape and clamp fibers and reject altered semantics."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/entropy-sampling'))
spec = importlib.util.spec_from_file_location('signed_checker', HERE.parent / 'signed-report/check.py')
signed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(signed)
signed.OUT = signed.gate.OUT = OUT
signed.SOURCE_CONTROLS = {
    'repeat-final-reply-byte': ('entropy_sampling',
        'raw.take(32) + selected(extra.skip(1), raw.skip(32 + extra[0] as int))',
        'raw.take(32) + selected(extra.skip(1), raw.skip(31 + extra[0] as int))',
        'entropy_sampling', 'recover_inputs'),
    'discard-a-returned-byte': ('entropy_sampling',
        'raw.subrange(32, 32 + extra[0] as int)', 'raw.subrange(31, 32 + extra[0] as int)',
        'entropy_sampling', 'recover_tape'),
    'pin-the-surplus-tape': ('entropy_sampling',
        'interleave(extra,seeds,finite::bytes(i,surplus(extra)))', 'interleave(extra,seeds,finite::bytes(0,surplus(extra)))',
        'entropy_sampling', 'fiber_forward'),
    'count-old-replies-again': ('entropy_sampling',
        'let added = after.skip(before.len() as int);', 'let added = after;',
        'entropy_sampling', 'next_fill'),
    'forget-a-clamp-bit': ('entropy_clamping',
        'encoding::restore(seeds.take(32),(i%32) as u8)', 'encoding::restore(seeds.take(32),(i%16) as u8)',
        'entropy_clamping', 'clamped_inverse'),
    'miscount-hidden-clamp-bits': ('entropy_clamping',
        'as nat + 32*mask_index(raw.skip(32)', 'as nat + 31*mask_index(raw.skip(32)',
        'entropy_clamping', 'raw_inverse'),
    'omit-the-surplus-coordinate': ('entropy_clamping',
        'let raw = fill::tape(extra,restore_all(target,extra.len(),bits),drop);',
        'let raw = fill::tape(extra,restore_all(target,extra.len(),bits),0);',
        'entropy_clamping', 'clamped_fiber_forward'),
}


def inputs():
    files = [*signed.SRC.glob('*.rs'), Path(__file__), Path(signed.__file__), Path(signed.gate.__file__),
             ROOT/'tee/nitro/src/nsm.rs', ROOT/'tee/src/noise.rs', ROOT/'tee/Cargo.lock', ROOT/'scripts/env.sh']
    return {str(p.relative_to(ROOT)): signed.gate.digest(p) for p in files}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    receipt = OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before = inputs()
    print('Checking the complete boundary crate', flush=True)
    proof = signed.gate.verus(signed.SRC, 'boundary')
    jobs = int(os.environ.get('ZDR_RECEIPT_PROOF_JOBS','1'))
    if not 1 <= jobs <= len(signed.SOURCE_CONTROLS):
        raise ValueError('Invalid control worker count')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        controls = dict(pool.map(signed.rejected,signed.SOURCE_CONTROLS))
    if before != inputs():
        raise ValueError('Proof inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1, 'inputs':before, 'verus':proof, 'semantic_controls':controls},
        sort_keys=True, indent=2)+'\n')
    print(f'{proof["verified"]} verified, seven semantic controls rejected. {os.path.relpath(receipt, ROOT)}', flush=True)


if __name__ == '__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise SystemExit(f'Entropy sampling check failed: {error}')
