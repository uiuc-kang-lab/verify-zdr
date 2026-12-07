#!/usr/bin/env python3
"""Verify first-flight receive ownership, exercise schedules and reject invalid ownership operations."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / 'first_read_pool.rs'
VECTORS = HERE / 'first_read_pool_vectors.rs'
SOURCES = ('flight_stream.rs', 'flight_history.rs', 'query_driver.rs')
EXPECTED = '53 two-context publication cuts, 107 terminal reads, 2 isolated pools, 1 refused complete dispatch'
MUTATIONS = {
    'inherit_wrong_context': ('FirstRead::new(context)', 'FirstRead::new(0)'),
    'reopen_spent_context': ('!matches!(self.slots[context], Cell::Available)',
                             'matches!(self.slots[context], Cell::Reading(_, _))'),
    'register_attempt_as_epoch': ('if let (Command::Epoch, Action::Enrolled(i))',
                                 'if let (Command::Attempt(_), Action::Enrolled(i))'),
    'retain_invalid_header': ('ReadCut::InvalidHeader => {},',
                              'ReadCut::InvalidHeader => self.slots.set(context, Cell::Reading(next, n)),'),
    'retain_short_body': ('ReadCut::Complete if n != 52', 'ReadCut::Complete if n == 52'),
    'discard_retry': ('let n = match event {', 'if matches!(event, Transfer::Interrupted) { return true; } let n = match event {'),
    'reopen_after_eof': ('let mut previous = Cell::Spent;\n        self.slots.set_and_swap(context, &mut previous);\n        let Cell::Reading(reader, length)',
                         'let mut previous = Cell::Available;\n        self.slots.set_and_swap(context, &mut previous);\n        let Cell::Reading(reader, length)'),
    'reopen_after_dispatch': ('let mut previous = Cell::Spent;\n        self.slots.set_and_swap(context, &mut previous);\n        let Cell::Reading(reader, _)',
                              'let mut previous = Cell::Available;\n        self.slots.set_and_swap(context, &mut previous);\n        let Cell::Reading(reader, _)'),
    'lose_publication_charge': ('self.published += 1;', 'self.published += 0;'),
    'understate_buffer_bound': ('self.stored_bytes() <= 52 * self.registered()', 'self.stored_bytes() <= 51 * self.registered()'),
}

API_PROBE = '''
use first_read_pool::ReadPool;
use first_read_pool::flight_stream::{FirstRead, Transfer};
use first_read_pool::flight_stream::flight_history::{HandshakeOracle, PublicProjection};
fn probe<G: HandshakeOracle, P: PublicProjection>(a: &mut ReadPool<G,P>, b: &mut ReadPool<G,P>) {BODY}
'''
PRIVACY = {
    'moving_slots_between_pools': ('std::mem::swap(&mut a.slots, &mut b.slots);', 'E0616', 'slots'),
    'moving_history_out_from_under_cursor': ('std::mem::swap(&mut a.history, &mut b.history);', 'E0616', 'history'),
    'supplying_foreign_cursor': ('let other = FirstRead::new(0); b.receive(0, other);', 'E0308', 'FirstRead'),
    'turning_public_status_into_cursor': ('let cursor = a.status(0); b.receive(0, cursor);', 'E0308', 'ReadCut'),
}


def run(work, verus, rustc):
    flags = [verus, '--crate-type', 'lib', '--crate-name', 'first_read_pool', '--num-threads', '2',
             '--triggers-mode', 'silent', '--no-cheating', '--out-dir', work]
    verified = strict([*flags, ARTICLE], work)
    if verified != 73:
        raise ValueError(f'unexpected proof coverage: {verified}')
    rust = [rustc, '--edition=2021', '-L', f'dependency={verus.parent}', '-L', f'dependency={work}']
    capture([*rust, '--crate-type', 'rlib', '--crate-name', 'first_read_pool', '--extern',
             f'vstd={verus.parent}/libvstd.rlib', '--out-dir', work, ARTICLE], work)
    rust += ['--extern', f'first_read_pool={work}/libfirst_read_pool.rlib']
    capture([*rust, '-o', work / 'vectors', VECTORS], work)
    _, report = capture([work / 'vectors'], work)
    if report.strip() != EXPECTED:
        raise ValueError('unexpected interleaving results: ' + report)
    for path in SOURCES:
        shutil.copyfile(HERE / path, work / path)
    source = ARTICLE.read_text()
    mutant = work / ARTICLE.name
    for name, (old, new) in MUTATIONS.items():
        if source.count(old) != 1:
            raise ValueError('ambiguous mutation site: ' + name)
        mutant.write_text(source.replace(old, new))
        status, log = capture([*flags, mutant], work, ok=False)
        if (not status or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)', log, re.M)
                or not re.search(r'first_read_pool\.rs:\d+:\d+', log)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E', log, re.I)):
            raise ValueError(f'{name} lacked a semantic counterexample:\n{log}')
    probe = work / 'api_probe.rs'
    for name, (body, code, term) in PRIVACY.items():
        probe.write_text(API_PROBE.replace('BODY', body))
        status, log = capture([*rust, '--crate-type', 'lib', '--emit=metadata', probe], work, ok=False)
        if not status or f'error[{code}]' not in log or term not in log:
            raise ValueError(f'{name} lacked its Rust type/privacy rejection:\n{log}')
    replay = HERE / 'flight-stream-evidence.json'
    prior = json.loads(replay.read_bytes())
    if (prior['verified_including_history_and_driver'] != 63
            or any(prior['input_sha256'][p] != sha(HERE / p) for p in SOURCES)):
        raise ValueError('the pool sources differ from the previously checked stream')
    inputs = [ARTICLE, VECTORS, Path(__file__).resolve(), HERE / 'check_executable_observer.py',
              replay, *(HERE / p for p in SOURCES)]
    return {'verified_including_stream': verified, 'runtime': report.strip(),
            'semantic_rejections': sorted(MUTATIONS), 'rust_privacy_rejections': sorted(PRIVACY),
            'input_sha256': {p.name: sha(p) for p in inputs},
            'tools_sha256': {n: sha(verus.parent / n) for n in ('verus', 'rust_verify', 'vstd.vir', 'z3')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--rustc', default='rustc')
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or give --verus')
    with tempfile.TemporaryDirectory() as tmp:
        evidence = run(Path(tmp), args.verus.resolve(), args.rustc)
    print(json.dumps(evidence, indent=2, sort_keys=True))
