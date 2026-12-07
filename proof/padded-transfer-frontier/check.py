"""Verify the exact causal count interval and instantiate the measured application transfers."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
OBS = PROOF / 'padded-transfer-observations'
RANK = PROOF / 'padded-rank-joint-law/check.py'
PARENT = PROOF / 'padded-overlapping-publication'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def observed_cases():
    saved = json.loads((OBS / 'evidence.json').read_bytes())
    for key, pin in saved['inputs_sha256'].items():
        if sha(OBS / key) != pin:
            raise ValueError(f'changed observer: {key}')
    runpy.run_path(str(OBS / 'audit.py'))['verify_public'](saved['cases'])
    cases = []
    for case in saved['cases']:
        timeline = []
        outcomes = []
        for worker in case['workers']:
            for phase in ('request', 'response'):
                events = []
                for i, call in enumerate(worker['calls']):
                    if not any(row['phase'] == phase for row in call['phases']):
                        continue
                    if len(call['phases']) != 1 or call['returned'] != call['phases'][0]['bytes']:
                        raise ValueError('expected a single attributed positive transfer')
                    start = call['start_us']
                    end = start + call['duration_us']
                    send_role = 'client' if phase == 'request' else 'service'
                    if call['syscall'] == 'sendto' and call['role'] == send_role:
                        events += [(start, 0, i, 0, 'Begin', call['attempted']),
                                   (end, 0, i, 1, 'SenderReturn', call['returned'])]
                    elif call['syscall'] == 'recvfrom' and call['role'] != send_role:
                        events.append((end, 1, i, 1, 'PeerReturn', call['returned']))
                    else:
                        raise ValueError('unexpected socket role or operation')
                lane = len(outcomes)
                timeline.extend((stamp, order, lane, index, stage, event, count)
                                for stamp, order, index, stage, event, count in events)
                sender = 16425 if phase == 'request' else 61474
                peer = case['cut'] if phase == 'response' and worker['worker'] == case['interrupted'] else sender
                outcomes.append((sender, peer))
        log = [(lane, event, count) for _, _, lane, _, _, event, count in sorted(timeline)]
        cases.append((log, outcomes))
    return cases


def certificate(cases):
    text = ['use crate::{frontier::*,interleaved::*}; use vstd::prelude::*; verus! {']
    for index, (log, outcomes) in enumerate(cases):
        items = ','.join(f'Addressed{{lane:{lane},event:Event::{event}({count})}}'
                         for lane, event, count in log)
        name = f'case_{index}'
        text.append(f'pub open spec fn {name}_log()->Seq<Addressed> {{seq![{items}]}}')
        kernels = []
        for lane, (sender, peer) in enumerate(outcomes):
            state = f'State{{returned:{sender},received:{peer},outstanding:None}}'
            kernels.append(f'at({state},{sender})')
            text.append(f'pub proof fn {name}_lane_{lane}() ensures '
                        f'scan(selected({name}_log(),{lane}))==Some({state}) {{'
                        f'reveal_with_fuel(selected,{len(log) + 1}); '
                        f'reveal_with_fuel(scan,{sum(item[0] == lane for item in log) + 1});}}')
        end = 'seq![' + ','.join(kernels) + ']'
        branches = ' else '.join(f'if i=={lane} {{ {name}_lane_{lane}(); }}'
                                 for lane in range(len(outcomes)))
        text.append(f'pub proof fn {name}_joint() ensures possible({name}_log(),{end}) {{'
                    f'let log={name}_log(); let end={end}; joint_interval(log,end); '
                    f'reveal_with_fuel(enrolled,{len(log) + 1}); '
                    f'assert forall|i:int| 0<=i<end.len() implies '
                    f'#[trigger] describes(scan(selected(log,i)),end[i]) by {{ {branches} }} }}')
    return '\n'.join([*text, '}\n'])


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank['load']('driver', rank['BOUNDARY_CHECK'])
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    identity = rank['tools_identity'](verus)
    receipt = PARENT / 'evidence.json'
    pins = json.loads(receipt.read_bytes())['inputs_sha256']
    paths = [HERE / 'check.py', HERE / 'frontier.rs', HERE / 'source.rs', HERE / 'interleaved.rs', OBS / 'audit.py', OBS / 'check.py',
             OBS / 'evidence.json', RANK, rank['BOUNDARY_CHECK'], receipt, PARENT / 'stage.py']
    for path in paths:
        key = str(path.relative_to(ROOT))
        digest = sha(path)
        if key in pins and pins[key] != digest:
            raise ValueError(f'different parent source: {key}')
        pins[key] = digest
    cases = observed_cases()
    boundary, base_count = driver.boundary(work, verus)
    native = rank['load']('native', rank['ROSTER_BUILD'])
    roster, closure = native.exports(work, boundary, verus)
    with native.checkout_reads() as reads:
        lib, files = runpy.run_path(str(PARENT / 'stage.py'))['stage'](work)
    for path in set(files) | reads:
        if path.is_file():
            name = str(path.relative_to(ROOT))
            if pins.get(name) != sha(path):
                raise ValueError(f'unqualified publication staging input: {name}')
    observed = lib.with_name('observed.rs')
    observed.write_text(certificate(cases))
    src = lib.with_name('frontier.rs')
    shutil.copyfile(HERE / src.name, src)
    shutil.copyfile(HERE / 'source.rs', lib.with_name('source.rs'))
    interleaved = lib.with_name('interleaved.rs')
    shutil.copyfile(HERE / interleaved.name, interleaved)
    with lib.open('a') as declarations:
        declarations.write('pub mod frontier; pub mod observed; pub mod source; pub mod interleaved;\n')
    flags = rank['flags'](verus, boundary, roster)
    total = driver.strict([*flags, '--no-cheating', '--compile', lib], work)
    rejected = []
    for target, label, function, before, after in [
        (src, 'allow_sender_to_retract_read_bytes', 'read_ahead_example', '&& s.received<=s.returned+n', ''),
        (src, 'treat_requested_bytes_as_already_accepted', 'sound', 'low(s)<=node.accepted<=high(s)', 'node.accepted==high(s)'),
        (interleaved, 'apply_another_socket_event', 'idle_cuts', 'if row.lane==lane', 'if true'),
    ]:
        original = target.read_text()
        if original.count(before) != 1:
            raise ValueError(label)
        target.write_text(original.replace(before, after))
        code, output = driver.run([*flags, '--verify-only-module', target.stem, '--verify-function', function, lib], work)
        error = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)', output, re.M)
        if code != 1 or not error or re.search(r'resource limit|timed out|internal error|^error\[E', output, re.I | re.M):
            raise ValueError(label + '\n' + output[-3000:])
        target.write_text(original)
        rejected.append({'change': label, 'target': function, 'error': error[1]})
    for key, pin in {**pins, **closure['inputs_sha256']}.items():
        if sha(ROOT / key) != pin:
            raise ValueError(f'changed source: {key}')
    return {'verified': {'boundary': base_count, **closure['verified'], 'frontier_and_source': total},
            'observed_directional_streams': sum(len(outcomes) for _, outcomes in cases),
            'joint_interruption_cases': len(cases), 'generated_cases_sha256': sha(observed),
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected, 'toolchain': identity,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
