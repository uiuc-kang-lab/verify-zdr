#!/usr/bin/env python3
"""Check actual loader/entropy code and reject semantic control-flow mutations.

The harness copies the actual same_digest implementation from lib.rs and the
unchanged production modules. No assumptions/stubs replace executable helpers.
Unrelated modules are excluded so their evolution cannot mask a mutant failure.
Syntax errors, solver exhaustion, and timeouts never count as proof rejection.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'target' / 'loader-entropy-regressions'
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ('loader-bypasses-size-bound', 'artifact_loader', 'if expected > maximum {', 'if false && expected > maximum {'),
    ('loader-allocates-short-buffer', 'artifact_loader', 'p.allocate(expected)', 'p.allocate(expected - 1)'),
    ('loader-restarts-read', 'artifact_loader', 'p.read_once(buffer, offset)', 'p.read_once(buffer, 0)'),
    ('loader-undercounts-read', 'artifact_loader', 'offset += n;', 'offset += 1;'),
    ('loader-accepts-truncation', 'artifact_loader', 'if n == 0 { return Err(Error::Truncated); }', 'if n == 0 { return Ok(()); }'),
    ('loader-accepts-read-error', 'artifact_loader', 'return Err(Error::ReadFailed(error));', 'return Ok(());'),
    ('loader-accepts-trailing-byte', 'artifact_loader', 'if n != 0 { return Err(Error::TrailingBytes); }', 'if n > 1 { return Err(Error::TrailingBytes); }'),
    ('loader-accepts-probe-error', 'artifact_loader', 'return Err(Error::ProbeFailed(error));', 'return Ok(());'),
    ('loader-bypasses-hash-equality', 'artifact_loader', 'if !crate::same_digest(&actual, digest)', 'if false && !crate::same_digest(&actual, digest)'),
    ('loader-skips-read-failure-wipe', 'artifact_loader', 'p.clear(&mut buffer);', '', 0, 3),
    ('loader-skips-probe-failure-wipe', 'artifact_loader', 'p.clear(&mut buffer);', '', 1, 3),
    ('loader-skips-hash-failure-wipe', 'artifact_loader', 'p.clear(&mut buffer);', '', 2, 3),
    ('loader-returns-wrong-digest', 'artifact_loader', 'Ok(Authenticated { buffer, digest: actual })', 'Ok(Authenticated { buffer, digest: [0u8; 32] })'),
    ('entropy-bypasses-poison', 'entropy', 'if *failed {', 'if false && *failed {'),
    ('entropy-copies-wrong-chunk-end', 'entropy', '&bytes[..n]', '&bytes[bytes.len() - n..]'),
    ('entropy-skips-copy', 'entropy', 'output[offset..offset + n].copy_from_slice(&bytes[..n]);', ''),
    ('entropy-undercounts-copy', 'entropy', 'offset += n;', 'offset += 1;'),
    ('entropy-skips-empty-chunk-wipe', 'entropy', 'source.wipe_chunk(&mut chunk);', '', 0, 2),
    ('entropy-skips-successful-chunk-wipe', 'entropy', 'source.wipe_chunk(&mut chunk);', '', 1, 2),
    ('entropy-skips-poisoned-output-wipe', 'entropy', 'source.wipe_output(output);', '', 0, 3),
    ('entropy-skips-error-output-wipe', 'entropy', 'source.wipe_output(output);', '', 1, 3),
    ('entropy-skips-empty-output-wipe', 'entropy', 'source.wipe_output(output);', '', 2, 3),
    ('entropy-error-does-not-poison', 'entropy', '*failed = true;', '*failed = false;', 0, 2),
    ('entropy-empty-does-not-poison', 'entropy', '*failed = true;', '*failed = false;', 1, 2),
    ('entropy-accepts-request-error', 'entropy', 'return false;', 'return true;', 1, 3),
    ('entropy-accepts-empty-chunk', 'entropy', 'return false;', 'return true;', 2, 3),
]


def mutate(code, case):
    name, _, old, new, *selection = case
    occurrence, expected = selection if selection else (0, 1)
    if code.count(old) != expected:
        raise SystemExit('Mutation source count drift: ' + name)
    pos = -1
    for _ in range(occurrence + 1):
        pos = code.index(old, pos + 1)
    return code[:pos] + new + code[pos + len(old):]


def verify(directory):
    return subprocess.run([os.environ['ZDR_VERUS'], '--crate-type', 'lib',
                           '--no-cheating', '--triggers-mode', 'silent', str(directory / 'lib.rs')],
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)


def semantic_failure(result, module):
    output = result.stdout
    return (result.returncode != 0
            and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', output)
            and re.search(r'error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied|decreases not satisfied)', output)
            and module + '.rs:' in output
            and not re.search(r'rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E', output, re.I))


source = (ROOT / 'src' / 'lib.rs').read_text()
start = source.index('pub fn same_digest(')
end = source.index('\n/// Changing bytes outside', start)
helper = source[start:end]
# Extraction must remain exactly one function, not accidentally import axioms.
if helper.count('pub fn ') != 1 or any(s in helper for s in ('assume(', 'external_body', 'admit(')):
    raise SystemExit('same_digest extraction changed')
harness = 'use vstd::prelude::*;\nverus! {\n' + helper + '\n}\npub mod artifact_loader;\npub mod entropy;\n'
modules = {name: (ROOT / 'src' / (name + '.rs')).read_text()
           for name in ('artifact_loader', 'entropy')}
with tempfile.TemporaryDirectory(prefix='zdr-loader-entropy-') as temporary:
    directory = Path(temporary)
    (directory / 'lib.rs').write_text(harness)
    for name, code in modules.items():
        (directory / (name + '.rs')).write_text(code)
    baseline = verify(directory)
    (LOGS / 'baseline.log').write_text(baseline.stdout)
    if baseline.returncode:
        raise SystemExit('Baseline proof failed: ' + str(LOGS / 'baseline.log'))
    for case in MUTATIONS:
        name, module, *_ = case
        path = directory / (module + '.rs')
        path.write_text(mutate(modules[module], case))
        result = verify(directory)
        (LOGS / (name + '.log')).write_text(result.stdout)
        path.write_text(modules[module])
        if not semantic_failure(result, module):
            raise SystemExit('Mutation did not fail a proof obligation: ' + name)
        print('Rejected by proof: ' + name, flush=True)
print('All ' + str(len(MUTATIONS)) + ' checked loader/entropy regressions rejected.')
