#!/usr/bin/env python3
"""Require semantic proof failures for stream byte-accounting regressions.

Each mutant is checked against the same source snapshot. Compiler failures,
solver budget exhaustion, and timeouts are failures of this checker, never
successful mutation rejection. Liveness is deliberately not a proved claim.
"""
from pathlib import Path
import shutil
import tempfile

from mutation_verus import baseline_passed, rejected, verify

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'target' / 'stream-regressions'
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ('read-restarts-at-buffer-start', 'read_exact', '&mut bytes[offset..]', '&mut bytes[..]'),
    ('read-skips-first-byte', 'read_exact', 'let mut offset = 0usize;', 'let mut offset = 1usize;'),
    ('read-undercounts-progress', 'read_exact', 'offset += n;', 'offset += 1;'),
    ('read-eof-reported-complete', 'read_exact', 'return false;', 'return true;', 0),
    ('read-error-reported-complete', 'read_exact', 'return false;', 'return true;', 1),
    ('read-interruption-reported-complete', 'read_exact', 'Step::Interrupted => {},', 'Step::Interrupted => { return true; },'),
    ('write-repeats-emitted-prefix', 'write_all', '&bytes[offset..]', '&bytes[..]'),
    ('write-skips-first-byte', 'write_all', 'let mut offset = 0usize;', 'let mut offset = 1usize;'),
    ('write-undercounts-progress', 'write_all', 'offset += n;', 'offset += 1;'),
    ('write-zero-reported-complete', 'write_all', 'if n == 0 { return false; }', 'if n == 0 { return true; }'),
    ('write-error-reported-complete', 'write_all', 'Step::Failed => { return false; },', 'Step::Failed => { return true; },'),
    ('write-interruption-reported-complete', 'write_all', 'Step::Interrupted => {},', 'Step::Interrupted => { return true; },'),
]


def mutate(code, case):
    name, function, old, new, *occurrence = case
    start = code.index('pub fn ' + function + '<')
    end = code.index('\npub struct Checked', start) if function == 'write_all' else code.index('\n#[verifier::exec_allows_no_decreases_clause]', start)
    part = code[start:end]
    expected = 2 if occurrence else 1
    if part.count(old) != expected:
        raise SystemExit('Expected mutation site count changed: ' + name)
    index = occurrence[0] if occurrence else 0
    # Select an exact occurrence while retaining earlier sites byte-for-byte.
    position = -1
    for _ in range(index + 1):
        position = part.index(old, position + 1)
    part = part[:position] + new + part[position + len(old):]
    return code[:start] + part + code[end:]


with tempfile.TemporaryDirectory(prefix='zdr-stream-baseline-') as baseline_dir:
    baseline_source = Path(baseline_dir) / 'src'
    shutil.copytree(ROOT / 'src', baseline_source)
    baseline = verify(baseline_source)
    (LOGS / 'baseline.log').write_text(baseline.stdout)
    if not baseline_passed(baseline):
        raise SystemExit('Baseline proof failed: ' + str(LOGS / 'baseline.log'))
    for case in MUTATIONS:
        with tempfile.TemporaryDirectory(prefix='zdr-stream-mutation-') as temporary:
            source = Path(temporary) / 'src'
            shutil.copytree(baseline_source, source)
            path = source / 'stream.rs'
            path.write_text(mutate(path.read_text(), case))
            result = verify(source, module='stream', function=case[1])
            (LOGS / (case[0] + '.log')).write_text(result.stdout)
            if not rejected(result, path):
                raise SystemExit('Mutation did not fail a proof obligation: ' + case[0])
            print('Rejected by proof: ' + case[0], flush=True)
print('All ' + str(len(MUTATIONS)) + ' checked stream regressions rejected.')
