#!/usr/bin/env python3
"""Require the symbolic secrecy proof to reject stronger attacker rules.

These mutate the explicitly modeled deduction rules, not runtime code. They
check that protected-key guessing, ciphertext projection and wrong-key decryption
are excluded by substantive proof obligations. They are not cryptographic tests.
"""
from pathlib import Path
import shutil
import tempfile

from mutation_verus import baseline_passed, rejected, verify

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'target' / 'observer-regressions'
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ('guess-protected-key',
     'Rule::AttackerKey(k)=>!protected.contains(k)&&result==Term::Key(k),',
     'Rule::AttackerKey(k)=>result==Term::Key(k),'),
    ('decrypt-with-wrong-key',
     '(Term::Cipher(k,p),Term::Key(k2))=>k==k2&&result==*p,_=>false',
     '(Term::Cipher(k,p),Term::Key(k2))=>result==*p,_=>false'),
    ('project-ciphertext-plaintext',
     'Term::Pair(a,_)=>result==*a,_=>false',
     'Term::Pair(a,_)=>result==*a,Term::Cipher(_,p)=>result==*p,_=>false'),
    ('public-rule-creates-private-atom',
     'Rule::Public(bytes)=>result==Term::Public(bytes),',
     'Rule::Public(bytes)=>result==Term::Private(0),'),
]


baseline = verify(ROOT / 'src')
(LOGS / 'baseline.log').write_text(baseline.stdout)
if not baseline_passed(baseline):
    raise SystemExit('Baseline proof failed: ' + str(LOGS / 'baseline.log'))
for name, old, new in MUTATIONS:
    with tempfile.TemporaryDirectory(prefix='zdr-observer-mutation-') as temporary:
        source = Path(temporary) / 'src'
        shutil.copytree(ROOT / 'src', source)
        path = source / 'confidentiality.rs'
        code = path.read_text()
        if code.count(old) != 1:
            raise SystemExit('Expected one mutation site: ' + name)
        path.write_text(code.replace(old, new, 1))
        result = verify(source, module='confidentiality', function='deduction_preserves_confidentiality')
        (LOGS / (name + '.log')).write_text(result.stdout)
        if not rejected(result, path):
            raise SystemExit('Mutation did not fail a proof obligation: ' + name)
        print('Rejected by proof: ' + name, flush=True)
print('All ' + str(len(MUTATIONS)) + ' symbolic-attacker regressions rejected.')
