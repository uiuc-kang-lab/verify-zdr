#!/usr/bin/env python3
"""Verify the Nitro receipt path, its byte simulator, and semantic controls."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/attested-receipt'))
SRC = ROOT / 'tee' / 'boundary' / 'src'
MUTATIONS = [
    ('unrelated-signed-report', 'nitro_client', 'binding:*view.binding', 'binding:[0;32]'),
    ('empty-trust-root', 'nitro_client', 'verify_claims_at(a,a.root(),bytes,now)', 'verify_claims_at(a,&[],bytes,now)'),
    ('drop-deployment-collision', 'receipt_gate',
     '|| collision(digest,preimage::deployment_input(&a.deployment),preimage::deployment_input(&log[i].deployment))', ''),
    ('ignore-challenge', 'receipt_gate', 'epoch.challenge@==nonce@ && epoch.key@==a.key@',
     'epoch.challenge@!=nonce@ && epoch.key@==a.key@'),
    ('receipt-starts-with-private-digest', 'receipt_gate', 'if n<=4 {offer::word_bytes(32).take(n as int)}',
     'if n<=4 {D::digest(received)@.take(n as int)}'),
    ('ignore-attempt-and-cut', 'receipt_gate', 'l!=x.leak || request_prefix', 'request_prefix'),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, file):
    with file.open('w') as log:
        result = subprocess.run(args, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, timeout=600)
    return result.returncode, file.read_text()


def verus(src, name, module=None):
    flags = ['--verify-only-module', module] if module else ['--no-cheating']
    log = OUT / (name+'.log')
    code, output = run(['bash', '-c', 'source scripts/env.sh && exec "$ZDR_VERUS" "$@"', 'verus',
                        '--crate-type', 'lib', '--triggers-mode', 'silent', *flags, str(src/'lib.rs')], log)
    match = re.search(r'^verification results:: (\d+) verified, (\d+) errors?', output, re.M)
    if not match or int(match[1])==0:
        raise ValueError(f'Missing completed verifier summary: {log}')
    if module:
        if (code==0 or match[2]=='0' or (module+'.rs:') not in output
                or not re.search(r'error: (assertion failed|postcondition not satisfied|precondition not satisfied)',output)
                or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E',output,re.I)):
            raise ValueError(f'Expected substantive proof failure: {log}')
    elif code or match[2]!='0' or 'partial verification' in output:
        raise ValueError(f'Boundary verification failed: {log}')
    return {'verified':int(match[1]),'errors':int(match[2]),'log_sha256':digest(log)}


def fingerprints():
    files = list(SRC.glob('*.rs'))
    for rel in ['tee/nitro/src/protocol.rs','tee/nitro/src/verify.rs','tee/nitro/src/bin/client.rs',
                'tee/nitro/aws-root.der','tee/nitro/tests/observable_writes.rs','tee/nitro/tests/session.rs','tee/src/channel.rs','tee/Cargo.lock','scripts/env.sh',
                'proof/attested-receipt/check.py']:
        files.append(ROOT/rel)
    return {str(p.relative_to(ROOT)):digest(p) for p in files}


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    receipt=OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before=fingerprints()
    print('Verifying the complete boundary crate',flush=True)
    baseline=verus(SRC,'boundary')
    controls={}
    for name,module,old,new in MUTATIONS:
        with tempfile.TemporaryDirectory(prefix='zdr-receipt-') as folder:
            src=Path(folder)/'src'
            shutil.copytree(SRC,src)
            path=src/(module+'.rs')
            source=path.read_text()
            if source.count(old)!=1:
                raise ValueError(f'Mutation anchor changed: {name}')
            path.write_text(source.replace(old,new))
            controls[name]=verus(src,name,module)
            print(f'Rejected {name}',flush=True)
    print('Testing Nitro client, signed fixtures, session and partial writes',flush=True)
    runtime_log=OUT/'runtime.log'
    args=['bash','-c','source scripts/env.sh && exec cargo "$@"','cargo','test','--manifest-path','tee/Cargo.toml',
          '--locked','--offline','-p','confined-nitro','--lib','--bin','nitro-client',
          '--test','session','--test','observable_writes']
    code,output=run(args,runtime_log)
    passed=re.findall(r'^test result: ok\. (\d+) passed; 0 failed;',output,re.M)
    if (code or len(passed)!=4 or 'verify::tests::signed_fixture_passes_but_not_aws_root ... ok' not in output
            or 'production_client_rejects_fixture_issuer_before_handshake ... ok' not in output):
        raise ValueError(f'Runtime tests failed or missing: {runtime_log}')
    if before!=fingerprints():
        raise ValueError('Inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1,'inputs':before,'boundary':baseline,'controls':controls,
        'runtime':{'passed':sum(map(int,passed)),'log_sha256':digest(runtime_log)}},indent=2,sort_keys=True)+'\n')
    print(f'{baseline["verified"]} verified, {len(controls)} semantic controls rejected, '
          f'{sum(map(int,passed))} runtime tests passed. {os.path.relpath(receipt, ROOT)}',flush=True)


if __name__=='__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        raise SystemExit(f'Attested receipt check failed: {error}')
