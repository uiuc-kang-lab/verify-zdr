#!/usr/bin/env python3
"""Check the actual AEAD buffer bridge and reject semantic source mutations."""
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'target' / 'crypto-bridge-regressions'
LOGS.mkdir(parents=True, exist_ok=True)
(LOGS / 'receipt.json').unlink(missing_ok=True)
MUTATIONS = [
    ('seal-limit-expanded', 'if plain.len()>65519', 'if plain.len()>65520'),
    ('seal-valid-limit-rejected', 'if plain.len()>65519', 'if plain.len()>=65519'),
    ('seal-capacity-short-tag', 'output.len()<plain.len()+16', 'output.len()<plain.len()+15'),
    ('seal-wrong-nonce', 'p.encrypt(key,nonce,ad,', 'p.encrypt(key,0,ad,'),
    ('seal-wrong-associated-data', 'p.encrypt(key,nonce,ad,', 'p.encrypt(key,nonce,&[],') ,
    ('staging-repeated-byte', 'staging.push(cipher[i]);', 'staging.push(cipher[0]);'),
    ('open-short-tag-accepted', 'if cipher.len()<16', 'if cipher.len()<15'),
    ('open-limit-expanded', 'cipher.len()>65535 ||', 'cipher.len()>65536 ||'),
    ('open-capacity-too-small', 'output.len()<cipher.len()-16', 'output.len()<cipher.len()-17'),
    ('open-wrong-key', 'p.decrypt(key,nonce,ad,', 'p.decrypt(&[0u8;32],nonce,ad,'),
    ('open-wrong-nonce', 'p.decrypt(key,nonce,ad,', 'p.decrypt(key,0,ad,'),
    ('open-wrong-associated-data', 'p.decrypt(key,nonce,ad,', 'p.decrypt(key,nonce,&[],'),
    ('copy-unauthenticated-input', 'copy_from_slice(&staged[..n]);', 'copy_from_slice(&cipher[..n]);'),
    ('success-staging-wipe-omitted', 'p.wipe(staged);\n            proof {\n', '// wipe omitted\n            proof {\n'),
    ('failure-staging-wipe-omitted', 'p.wipe(staged);\n            proof {assert', '// wipe omitted\n            proof {assert'),
    ('capacity-failure-output-wipe-omitted', 'p.wipe(output);\n        proof', '// wipe omitted\n        proof'),
    ('authentication-failure-output-wipe-omitted', 'p.wipe(output);\n            proof', '// wipe omitted\n            proof'),
]


def verify(entry):
    command = [os.environ['ZDR_VERUS'], '--crate-type', 'lib', '--no-cheating',
               '--triggers-mode', 'silent', str(entry)]
    process = subprocess.Popen(command, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = process.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        return -1, output + '\nVerifier timed out; not a semantic rejection.\n'
    return process.returncode, output


def semantic_failure(code, output):
    return (code != 0
            and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', output)
            and re.search(r'error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied|decreases not satisfied|possible arithmetic underflow/overflow)', output)
            and 'crypto_bridge.rs:' in output
            and not re.search(r'rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E', output, re.I))


source = (ROOT / 'src' / 'crypto_bridge.rs').read_text()
with tempfile.TemporaryDirectory(prefix='zdr-crypto-bridge-') as temporary:
    directory = Path(temporary)
    entry = directory / 'lib.rs'
    entry.write_text('extern crate alloc;\npub mod crypto_bridge;\n')
    module = directory / 'crypto_bridge.rs'
    module.write_text(source)
    code, output = verify(entry)
    (LOGS / 'baseline.log').write_text(output)
    baseline = re.search(r'verification results:: (\d+) verified, 0 errors', output)
    if code or not baseline:
        raise SystemExit('Baseline proof failed: ' + str(LOGS / 'baseline.log'))
    checked = []
    for name, before, after in MUTATIONS:
        if source.count(before) != 1:
            raise SystemExit('Mutation source drift: ' + name)
        module.write_text(source.replace(before, after))
        code, output = verify(entry)
        (LOGS / (name + '.log')).write_text(output)
        module.write_text(source)
        if not semantic_failure(code, output):
            raise SystemExit('Mutation not rejected semantically: ' + name)
        checked.append(name)
        print('Rejected by proof: ' + name, flush=True)
    receipt = {
        'schema': 'zdr.crypto-bridge.source-check.v1',
        'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
        'verified_obligations': int(baseline.group(1)),
        'semantic_mutations_rejected': checked,
        'claim': 'Source buffer adaptation conditional on native AEAD, wipe and Rust allocation contracts; no machine or cryptographic implementation proof.',
    }
    (LOGS / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(f'All {len(checked)} AEAD buffer bridge regressions rejected.')
