#!/usr/bin/env python3
"""Verify finite conditional draws against one already announced public byte string."""
import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARTICLE = HERE / 'independent_offer_key.rs'
VECTORS = HERE / 'independent_offer_key_vectors.rs'
BOUNDARY = ROOT / 'tee/boundary/src/lib.rs'
NATIVE = 'experiments/static-sha256/native-responder-constructor-evidence.json'
COUNT = 'proof/public-key-sampling/collision-count-evidence.json'
ORIGIN = 'proof/noise-packets/packet_context_origin_evidence.json'
PINS = {
    NATIVE: '3716fab309b8440d0227e0928bc87b1b091554912aa1498865ad110a36768102',
    COUNT: '0032fd8a22e56f3c3c7831629705139673e716ecd0afd3cf593f827aebd0d2cb',
    ORIGIN: 'ae611b1cf13015362da517d7f769f88e32d5d003015ac2beb538d87679c5e778',
}
SHARED = 'proof/public-key-sampling/rfc7748_ladder_result.ml'
NATIVE_EXPORTS = ('CANDIDATE_FIXED_BASE_RFC7748', 'CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE',
                  'DALEK_FIXED_BASE_ENCODED_REMAINDERS', 'CANDIDATE_RESPONDER_ORIGINAL_EXECUTION')
CONTROLS = (
    ('bound every target by one input', 'one_draw', 'fiber(public,target,fixed::alphabet())<=2',
     'fiber(public,target,fixed::alphabet())<=1'),
    ('count unattempted draws after stopping', 'bounds', 'if q==0 || !run(history) {0}',
     'if q==0 || !run(history) {1}'),
    ('treat every published key as a hit', 'rows_bound', 'if agrees(public,target,x) && publish(history.push(x))',
     'if publish(history.push(x))'),
    ('credit a suppressed one-draw offer', 'one_row', 'if agrees(public,target,x) && publish(history.push(x))',
     'if agrees(public,target,x)'),
    ('double the mass of a matching prefix', 'rows_bound', '{fair::power(fixed::alphabet(),r)}',
     '{2*fair::power(fixed::alphabet(),r)}'),
    ('declare distinct public bytes equal', 'public_equal', 'if context[i]!=key[i]', 'if context[i]==key[i]'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def count(log):
    match = re.search(r'verification results:: (\d+) verified, 0 errors', log)
    if not match:
        raise ValueError(log)
    return int(match.group(1))


def run(cmd):
    p = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise ValueError(p.stdout)
    return p.stdout


def references():
    for path, digest in PINS.items():
        if sha(ROOT / path) != digest:
            raise ValueError('changed predecessor ' + path)
    native, counted, origin = (json.loads((ROOT / path).read_bytes()) for path in (NATIVE, COUNT, ORIGIN))
    if native['repository_inputs'][SHARED] != counted['input_files_sha256'][SHARED] or sha(ROOT / SHARED) != native['repository_inputs'][SHARED]:
        raise ValueError('the native and counted encodings select different ladder articles')
    for path in ('experiments/static-sha256/edwards_provider_handshake.ml',
                 'experiments/static-sha256/edwards_provider_return.ml', 'experiments/static-sha256/snow_native_key.ml'):
        if sha(ROOT / path) != native['repository_inputs'][path]:
            raise ValueError('changed native proof source ' + path)
    count_statement = 'DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY'
    statement = counted['checked_statements'][count_statement]
    if hashlib.sha256(statement.encode()).hexdigest() != counted['checked_statement_sha256'][count_statement]:
        raise ValueError('archived exact pair statement differs from its checked hash')
    path = 'proof/public-key-sampling/rfc7748_ladder_count.ml'
    if sha(ROOT / path) != counted['input_files_sha256'][path]:
        raise ValueError('changed candidate pair law ' + path)
    key_event = 'inj-event(key_announced(ctx, pk))'
    if key_event not in origin['exact_queries']['advertisement']:
        raise ValueError('packet context registration no longer requires the announced key')
    a, c = 2**251, 27742317777372353535851937790883648493
    ratio = Fraction(a+c+1, a*a)
    counts = counted['two_independent_uniform_seeds']
    if (counts['reduced_rational'] != [str(ratio.numerator), str(ratio.denominator)]
            or int(counts['ordered_colliding_seed_pairs']) != (a+c+1)*32**2
            or int(counts['ordered_seed_pairs']) != 2**512):
        raise ValueError('unexpected exact native-value pair count')
    return {'original_service_elf_sha256': native['elf_sha256'],
            'kernel_log_sha256': native['joint_kernel_log_sha256'],
            'native_statement_sha256': {k: native['statement_sha256'][k] for k in NATIVE_EXPORTS},
            'independent_pair_statement_sha256': counted['checked_statement_sha256']['DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY'],
            'fixed_target_uniform_clamped_denominator': str(a), 'fixed_target_max_numerator': 2,
            'two_independent_native_clamped_pairs': {'equal': str(a+c+1), 'total': str(a*a)}}


def flags(verus, work):
    return [verus, '--crate-type', 'lib', '--num-threads', '2', '--rlimit', '30',
            '--triggers-mode', 'silent', '--no-cheating', '--out-dir', work]


def product(work, verus, boundary_count):
    refs = references()
    args = [*flags(verus, work), '--crate-name', 'independent_offer_key',
            '--import', f'confined_boundary={work}/boundary.vir',
            '--extern', f'confined_boundary={work}/libconfined_boundary.rlib']
    strict = count(run([*args, '--compile', ARTICLE]))
    with tempfile.TemporaryDirectory(dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as executable:
        rustc = os.environ.get('RUSTC', 'rustc')
        binary = Path(executable) / 'public-keys'
        run([rustc, '--edition=2021', '-C', 'opt-level=s', '-C', 'strip=symbols',
             '-L', f'dependency={verus.parent}', '-L', f'dependency={work}',
             '--extern', f'confined_boundary={work}/libconfined_boundary.rlib',
             '--extern', f'independent_offer_key={work}/libindependent_offer_key.rlib', VECTORS, '-o', binary])
        output = run([binary]).strip()
        if output != '6 public ZTO1 field comparisons':
            raise ValueError(output)
    source = ARTICLE.read_text()
    rejected = {}
    for label, function, old, new in CONTROLS:
        if source.count(old) != 1:
            raise ValueError('expected one mutation site: '+label)
        test = work / 'negative.rs'
        test.write_text(source.replace(old,new))
        # Verus restricts --no-cheating to whole-crate runs. The positive build
        # above checks the whole article; each negative check selects its site.
        targeted = [item for item in args if item != '--no-cheating']
        result = subprocess.run([*targeted, '--verify-root', '--verify-function', '*'+function, test],
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        match = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$', result.stdout, re.M)
        if (not result.returncode or not match or 'negative.rs:' not in result.stdout
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', result.stdout)
                or re.search('timeout|resource limit|rlimit|error\\[E|internal error', result.stdout,re.I)):
            raise ValueError(label+'\n'+result.stdout)
        rejected[label] = match.group(1)
    files = [ARTICLE, VECTORS, Path(__file__).resolve(), BOUNDARY,
             *(BOUNDARY.with_name(n) for n in ('public_key_sampling.rs','challenge_sampling.rs','entropy_clamping.rs','offer.rs'))]
    return {'parents_sha256': PINS, 'pinned_native_and_sampling': refs,
            'verified': {'boundary': boundary_count, 'conditional_key_article': strict},
            'public_vectors': output, 'semantic_controls': rejected,
            'inputs_sha256': {str(p.relative_to(ROOT)):sha(p) for p in files},
            'tools_sha256': {k: sha(verus.parent/k) for k in ('verus','rust_verify','vstd.vir','z3')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or pass --verus')
    verus = args.verus.resolve()
    with tempfile.TemporaryDirectory(prefix='independent-offer-key-') as tmp:
        work = Path(tmp)
        verified = count(run([*flags(verus,work), '--crate-name','confined_boundary', '--compile',
                              '--export',work/'boundary.vir',BOUNDARY]))
        data = product(work,verus,verified)
    print(json.dumps(data,sort_keys=True,indent=2))
