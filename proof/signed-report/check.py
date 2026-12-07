#!/usr/bin/env python3
"""Replay the multi-leaf signing game, verified source bridge and sampling bound."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SRC = ROOT / 'tee/boundary/src'
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/signed-report'))
TOOL = ROOT / '.tools/formal/cryptoverif2.13/cryptoverif'
LIB = TOOL.parent / 'default.cvl'
LIB_SHA = '70789e037bcecdfd0ea40c410b1cc2ac519d87bb7c80b790c2b0ffc091d5dbff'
QUERY = 'forall tbs: bitstring, k: pkey; event(accepted(k, tbs)) ==> event(issued(k, tbs))'
spec = importlib.util.spec_from_file_location('gate', HERE.parent / 'attested-receipt/check.py')
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
gate.OUT = OUT

MODEL_CONTROLS = {
    'log-different-bytes': ('event issued(pk,msg);', 'event issued(pk,unrelated);'),
    'verify-different-bytes': ('check(H(hk,inp),pk,s)', 'check(H(hk,unrelated),pk,s)'),
    'expose-signing-seed': ('out(leaf,pk);', 'out(leaf,(pk,seed));'),
}
# Mutate a dependency in the copied crate, then check the precise downstream obligation.
SOURCE_CONTROLS = {
    'unbound-report-field': ('attestation_document', '&&& v.report_data@==c.report_data.view(bytes)',
                            '&&& true', 'signed_fields', 'determinate'),
    'omit-signing-input-collision': ('signed_origin',
        '|| (exists|i:int| 0<=i<log.len() && #[trigger] signed_digest::<A>(log[i],key,input) && log[i].input!=input)',
        '', 'signed_origin', 'resolve'),
    'assign-foreign-leaf': ('signed_origin', 'r.leaf==key && A::sha384(r.input)==A::sha384(input)',
                            'A::sha384(r.input)==A::sha384(input)', 'signed_origin', 'resolve'),
    'omit-hardware-provisioning': ('signed_origin',
        '|| (exists|i:int| 0<=i<log.len() && log[i].leaf==key && log[i].input==input && !provisioned::<A,N>(log[i],epochs))',
        '', 'signed_origin', 'resolve'),
    'repeat-sample-in-row': ('challenge_sampling', 'wins(m,s.push((n-1) as nat),r)',
                             'wins(m,s.push(0),r)', 'challenge_sampling', 'row_sum'),
    'discard-winning-tapes': ('challenge_sampling', 'if repeats(s) {1} else {0}',
                              'if repeats(s) {0} else {0}', 'challenge_sampling', 'two_draws'),
    'truncate-challenge-byte': ('challenge_sampling', '256*rank(s.drop_last())+s.last() as nat',
                                '256*rank(s.drop_last())+(s.last()%2) as nat', 'challenge_sampling', 'byte_roundtrip'),
}


def replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f'Mutation anchor is ambiguous: {old}')
    return source.replace(old, new)


def fingerprints():
    paths = [*SRC.glob('*.rs'), HERE/'issuance.cv', Path(__file__),
             ROOT/'proof/attested-receipt/check.py', ROOT/'proof/noise/tools.lock.json',
             ROOT/'tee/src/channel.rs', ROOT/'tee/nitro/src/protocol.rs', ROOT/'tee/nitro/src/verify.rs',
             ROOT/'tee/nitro/src/bin/client.rs', ROOT/'tee/nitro/aws-root.der',
             ROOT/'tee/Cargo.lock', ROOT/'scripts/env.sh']
    return {str(p.relative_to(ROOT)):gate.digest(p) for p in paths}


def game(name, path):
    log = OUT/(name+'.log')
    code, output = gate.run([str(TOOL), '-lib', str(LIB.with_suffix('')), str(path)], log)
    if code or 'Error:' in output:
        raise ValueError(f'CryptoVerif execution failed: {log}')
    return output, gate.digest(log)


def model():
    version = subprocess.check_output([str(TOOL),'-help'],text=True,stderr=subprocess.STDOUT).splitlines()[0]
    if not version.startswith('Cryptoverif 2.13.'):
        raise ValueError('Unexpected CryptoVerif version')
    if gate.digest(LIB) != LIB_SHA:
        raise ValueError('Unexpected default.cvl for CryptoVerif 2.13')
    source = HERE/'issuance.cv'
    good, log_hash = game('issuance', source)
    target = 'RESULT Proved '+QUERY+' up to probability '
    results = [line[len(target):] for line in good.splitlines() if line.startswith(target)]
    if (len(results) != 1 or 'All queries proved.' not in good or 'RESULT Could not prove' in good
            or sorted(results[0].split(' + ')) != sorted([
                'Psha384(time_3)', 'Psha384(time_2)', 'Nleaf * Psign(time_1, Nissue)'])):
        raise ValueError('Unexpected correspondence or probability expression')
    times = dict(re.findall(r'^RESULT (time_\d+) = (.+)$', good, re.M))
    if set(times) != {'time_1','time_2','time_3'}:
        raise ValueError('Incomplete running-time definitions')
    controls = {}
    with tempfile.TemporaryDirectory(prefix='zdr-signed-model-') as d:
        for name,(old,new) in MODEL_CONTROLS.items():
            path = Path(d)/(name+'.cv')
            path.write_text(replace(source.read_text(),old,new))
            bad, controls[name] = game(name,path)
            if (bad.splitlines().count('RESULT Could not prove '+QUERY+'.') != 1
                    or 'All queries proved.' in bad or target in bad):
                raise ValueError(f'The altered model did not lose its correspondence: {name}')
    return {'version':version,'bound':results[0],'time_definitions':times,'log_sha256':log_hash,'controls':controls}


def rejected(name, verified_subgoals=0):
    file, old, new, module, function = SOURCE_CONTROLS[name]
    with tempfile.TemporaryDirectory(prefix='zdr-signed-source-') as d:
        src = Path(d)/'src'
        shutil.copytree(SRC,src)
        path = src/(file+'.rs')
        path.write_text(replace(path.read_text(),old,new))
        log = OUT/(name+'.log')
        code, output = gate.run(['bash','-c','source scripts/env.sh && exec "$ZDR_VERUS" "$@"',
            'verus','--crate-type','lib','--triggers-mode','silent','--verify-only-module',module,
            '--verify-function',function,str(src/'lib.rs')], log)
        if (not code or not re.search(rf'^verification results:: {verified_subgoals} verified, 1 errors?',output,re.M)
                or not re.search(r'error: (assertion failed|precondition not satisfied|postcondition not satisfied)',output)
                or f'/{module}.rs:' not in output
                or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E',output,re.I)):
            raise ValueError(f'Missing a substantive verification failure: {log}')
        print('Rejected '+name,flush=True)
        return name, {'module':module,'function':function,'log_sha256':gate.digest(log)}


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    receipt = OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before = fingerprints()
    print('Checking signed-report correspondence and three model controls',flush=True)
    cv = model()
    print('Checking the full boundary crate',flush=True)
    full = gate.verus(SRC,'boundary')
    jobs = int(os.environ.get('ZDR_RECEIPT_PROOF_JOBS','1'))
    if not 1 <= jobs <= len(SOURCE_CONTROLS):
        raise ValueError('Invalid control worker count')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        controls = dict(pool.map(rejected,SOURCE_CONTROLS))
    if before != fingerprints():
        raise ValueError('Inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1,'inputs':before,'cryptoverif_binary_sha256':gate.digest(TOOL),
        'default_cvl_sha256':LIB_SHA,'game':cv,'verus':full,'semantic_controls':controls},
        sort_keys=True,indent=2)+'\n')
    print(f'{full["verified"]} verified, one signed-report query proved, ten negative controls rejected. '
          f'{os.path.relpath(receipt, ROOT)}',flush=True)


if __name__=='__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        raise SystemExit(f'Signed report check failed: {error}')
