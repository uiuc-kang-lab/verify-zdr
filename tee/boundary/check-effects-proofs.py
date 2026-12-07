#!/usr/bin/env python3
"""Reject changes that leak plaintext, mislabel public bytes, or alter write framing.

Each case changes packet selection or its public reconstruction and requires a substantive
Verus obligation failure. Syntax, type, timeout, and solver-budget failures do
not count as successful mutation rejection. All cases use one source snapshot.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'target' / 'effects-regressions'
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ('accept-truncated-body', 'if !ok { return Err(Error::Io); }', 'if !ok { return Ok(n); }'),
    ('read-past-body', 'let ok=io.read_exact(&mut bytes[..n]);', 'let ok=io.read_exact(bytes);'),
    ('accept-empty-frame', 'if n==0 || n>maximum || n>bytes.len()', 'if n>maximum || n>bytes.len()'),
    ('substitute-receipt-input', 'let digest=D::sha256(&incoming[..n]);', 'let digest=D::sha256(&incoming[..n-1]);'),
    ('skip-received-receipt-check', 'if received!=32 || !crate::same_digest(&receipt,&digest)',
     'if received!=32'),
    ('wrong-frame-length',
     'offer::write_word(&mut header,0,bytes.len() as u32);',
     'offer::write_word(&mut header,0,0);'),
    ('server-response-plaintext-on-wire',
     'emit::<I,ServerTransport<P>>(io,&encrypted[..n],61440+26,\n        Ghost(Emission::Encrypted {before,ciphertext,plaintext})',
     'emit::<I,ServerTransport<P>>(io,&response[..n-16],61440+26,\n        Ghost(Emission::Encrypted {before,ciphertext:plaintext,plaintext})'),
    ('private-buffer-as-public-handshake',
     'let emitted=emit::<I,ServerTransport<P>>(io,&second,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:second@}),Ghost(events),Ghost(base));',
     'let public_second=if response.len()>=48 { &response[..48] } else { &second[..] };\n'
     '    let emitted=emit::<I,ServerTransport<P>>(io,public_second,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:public_second@}),Ghost(events),Ghost(base));'),
    ('receipt-hashes-private-plaintext',
     'let digest=D::sha256(&incoming[..n]);',
     'let digest=D::sha256(&plaintext[..n-16]);'),
    ('client-request-plaintext-on-wire',
     'emit::<I,T>(io,&encrypted[..n],61440+26,\n        Ghost(Emission::Encrypted {before,ciphertext:encrypted@.take(n as int),plaintext:record@})',
     'emit::<I,T>(io,record,61440+26,\n        Ghost(Emission::Encrypted {before,ciphertext:record@,plaintext:record@})'),
    ('unapproved-client-handshake',
     'let emitted=emit::<I,ClientTransport<P>>(io,&first,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:first@}),Ghost(events),Ghost(base));',
     'let first=&offer_buffer[..48];\n'
     '    let emitted=emit::<I,ClientTransport<P>>(io,first,48,Ghost(Emission::Public {kind:PublicKind::Handshake,bytes:first@}),Ghost(events),Ghost(base));'),
]


TRANSCRIPT_MUTATIONS = [
    ('project-private-record',
     'Emission::Encrypted { before:_, ciphertext, plaintext:_ }=>Packet::Ciphertext(ciphertext)',
     'Emission::Encrypted { before:_, ciphertext:_, plaintext }=>Packet::Ciphertext(plaintext)'),
    ('receipt-for-other-ciphertext',
     'Packet::ReceiptFor(ciphertext)=>D::digest(ciphertext)@',
     'Packet::ReceiptFor(_)=>D::digest(Seq::empty())@'),
    ('publish-unwritten-suffix',
     'wire::<D>(self.items).take(self.accepted as int)', 'wire::<D>(self.items)'),
    ('reuse-other-direction-cursor',
     'let cursor=consumed(view,poll.lane);', 'let cursor=consumed(view,(poll.lane.0,!poll.lane.1));'),
    ('double-charge-receipt-query',
     'Some(poll)=>receipt_hashes(oracle(history,poll.lane).items)+hash_queries::<D>',
     'Some(poll)=>2*receipt_hashes(oracle(history,poll.lane).items)+hash_queries::<D>'),
    ('discard-packet-trial-weight',
     'packet_score::<D,A>(trials.drop_last(),scheduler,observe,fuel).record(t.weight,',
     'packet_score::<D,A>(trials.drop_last(),scheduler,observe,fuel).record(1,'),
]


def verify(source, *, mutation=False):
    command = [os.environ['ZDR_VERUS'], '--crate-type', 'lib', '--no-cheating',
               '--triggers-mode', 'silent']
    if mutation:
        # One failed obligation suffices. Avoid further solver queries for other
        # diagnostics in a function whose first obligation already failed.
        command.extend(['--multiple-errors', '0'])
    return subprocess.run([*command, str(source / 'lib.rs')],
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=int(os.environ['ZDR_EFFECTS_VERUS_TIMEOUT']) if 'ZDR_EFFECTS_VERUS_TIMEOUT' in os.environ else None)


def semantic_failure(result, filename):
    output = result.stdout
    diagnostics = re.findall(
        r'^error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)[^\n]*\n'
        r'\s*--> ([^\n]+):\d+:\d+[ \t]*$', output, re.M)
    return (result.returncode != 0
            and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', output)
            and any(Path(path).name == filename for path in diagnostics)
            and not re.search(r'rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E', output, re.I))


def framing_crate(source):
    # Keep the original root definitions and the complete framing dependency
    # graph. Missing dependencies must fail during verification of the baseline.
    modules = {'agreement', 'client', 'composition', 'effects', 'handshake', 'offer',
               'policy', 'preimage', 'records', 'server', 'transcript'}
    entry = source / 'lib.rs'
    declarations = r'(?m)^(?:#\[cfg\([^\n]*\)\]\n)*pub mod (\w+);\n'
    entry.write_text(re.sub(declarations,
                            lambda m: m[0] if m[1] in modules else '', entry.read_text()))


with tempfile.TemporaryDirectory(prefix='zdr-effects-baseline-') as baseline_dir:
    baseline_source = Path(baseline_dir) / 'src'
    shutil.copytree(ROOT / 'src', baseline_source)
    baseline = verify(baseline_source)
    (LOGS / 'baseline.log').write_text(baseline.stdout)
    if baseline.returncode:
        raise SystemExit('Baseline proof failed: ' + str(LOGS / 'baseline.log'))
    framing_crate(baseline_source)
    framing = verify(baseline_source)
    (LOGS / 'framing-baseline.log').write_text(framing.stdout)
    if framing.returncode:
        raise SystemExit('Framing dependency proof failed: ' + str(LOGS / 'framing-baseline.log'))
    cases = [('effects.rs', *case) for case in MUTATIONS]
    cases += [('transcript.rs', *case) for case in TRANSCRIPT_MUTATIONS]
    for filename, name, old, new in cases:
        with tempfile.TemporaryDirectory(prefix='zdr-effects-mutation-') as temporary:
            source = Path(temporary) / 'src'
            shutil.copytree(baseline_source, source)
            path = source / filename
            code = path.read_text()
            if code.count(old) != 1:
                raise SystemExit('Expected one mutation site: ' + name)
            path.write_text(code.replace(old, new, 1))
            result = verify(source, mutation=True)
            (LOGS / (name + '.log')).write_text(result.stdout)
            if not semantic_failure(result, filename):
                raise SystemExit('Mutation did not fail a proof obligation: ' + name)
            print('Rejected by proof: ' + name, flush=True)
print('All ' + str(len(cases)) + ' observable-write regressions rejected.')
