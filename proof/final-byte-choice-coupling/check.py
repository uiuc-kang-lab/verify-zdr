#!/usr/bin/env python3
"""Join the independent native and Snow octet experiments with a verified public-prefix comparison."""
import argparse
import copy
import importlib.util
import json
import os
from pathlib import Path
import tempfile
from projection import build_arm, canonical, commitment, digest, encoded, must, word
from verify import command, verify

HERE = Path(__file__).resolve().parent
BASE = 'proof/blocked-client-continuations/evidence.json'
QUEUED = 'proof/queued-authentication-verdict/evidence.json'
STOP = 'proof/ideal-attestation/stopped_public_observer_evidence.json'
NATIVE = 'proof/native-last-response-byte/evidence.json'
SNOW = 'proof/snow-last-response-byte/evidence.json'
PINS = {
    BASE: 'c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6',
    QUEUED: 'e529fb7c7bdf8bd4d1af60f9e1f111e7a340d5d76cbd5055cd397198a548a6e4',
    STOP: 'e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929',
    NATIVE: '5c048555b835d0bfdd255359c8986ade1891d89177b5604ec67da87a868a8478',
    SNOW: 'bed334997be63ddfb179789d562d02f154dbfe9a5ba3f672d8572602be8c3e60',
}
PROFILES = ('cortex-a53', 'max')


def read_parents(root):
    parents = {}
    for path, pin in PINS.items():
        data = (root / path).read_bytes()
        must(digest(data) == pin, 'parent receipt differs: '+path)
        parents[path] = json.loads(data)
    return parents


def reader(root, path, parent):
    filename = (root / path).with_name('rows.py')
    relative = filename.relative_to(root).as_posix()
    recorded = {**parent.get('inputs_sha256', {}), **parent.get('source_inputs_sha256', {})}
    must(recorded.get(relative) == digest(filename.read_bytes()), 'different independently pinned adapter: '+relative)
    spec = importlib.util.spec_from_file_location('expand_'+filename.parent.name.replace('-','_'), filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.expand, relative


def compare(work, first, second):
    one, two = work/'native.bin', work/'snow.bin'
    one.write_bytes(encoded(first))
    two.write_bytes(encoded(second))
    _, answer = command([work/'compare', one, two], work)
    must(answer.strip() in ('true','false'), 'unexpected comparison verdict')
    return answer.strip() == 'true'


def controls(work, native, snow):
    result = []
    for name in ('drop_EOF','move_authentication_to_next_octet','invent_EOF_receipt',
                 'forget_corrupt_return_PC','different_common_schedule'):
        word, rows = changed = copy.deepcopy(snow)
        if name == 'drop_EOF':
            rows.pop()
        elif name == 'move_authentication_to_next_octet':
            rows[0x54], rows[0x55] = rows[0x55], rows[0x54]
        elif name == 'invent_EOF_receipt':
            rows[-1] = (rows[-1][0], rows[0x54][1])
        elif name == 'forget_corrupt_return_PC':
            rows[0][0].pop(-2)
        else:
            word[0] ^= 2
        must(not compare(work,native,changed), 'accepted divergent observation '+name)
        result.append(name)
    return result


def evidence(root, work, verus):
    docs = read_parents(root)
    tool_pins = docs[QUEUED]['tools_sha256']
    for filename, pin in tool_pins.items():
        must(digest((verus.parent/filename).read_bytes())==pin, 'tool differs: '+filename)
    count, failures, sources = verify(root,work,verus)
    must(all(docs[STOP]['inputs_sha256'].get(p) == h for p,h in sources.items()), 'different stopped-observer source')
    native_rows, native_adapter = reader(root,NATIVE,docs[NATIVE])
    snow_rows, snow_adapter = reader(root,SNOW,docs[SNOW])
    for path in (native_adapter,snow_adapter):
        sources[path] = digest((root/path).read_bytes())
    native_source, snow_source, client = docs[NATIVE], docs[SNOW], docs[BASE]['client_sha256']
    must(native_source['client_sha256'] == snow_source['native_client_sha256'] == docs[QUEUED]['native_client_sha256'] == client,
         'different selected client')
    must(native_source['parents_sha256'].get(BASE) == snow_source['parents_sha256'].get(BASE) == PINS[BASE],
         'different common-cut acquisition')
    snow_common = docs[SNOW]['common_watched_word']
    must(len(snow_common)==36 and digest(canonical(snow_common))==docs[SNOW]['common_watched_word_sha256'],
         'different supplied Snow prefix')
    must(native_source['common_watched_word'] == snow_common
         and native_source['common_watched_word_sha256'] == snow_source['common_watched_word_sha256']
         and native_source['response_ciphertext_prefix_hex'] == snow_source['response_ciphertext_prefix_hex']
         and native_source['monitor_certificate_sha256'] == snow_source['monitor_certificate_sha256'],
         'different response prefix or monitored word')
    ns = native_source['scope']
    must((ns['fresh_finish_inputs_per_cpu'], ns['fresh_socket_runs'], ns['prior_paired_runs_per_cpu']) == (256, 0, 3),
         'unexpected provenance of native branch and socket evidence')
    snow = build_arm(snow_common, snow_rows(docs[SNOW]))
    measured = {}
    for cpu in PROFILES:
        base = docs[BASE]['profiles'][cpu]
        native = build_arm(base['cut']['watched_word'], native_rows(docs[NATIVE],cpu))
        must(compare(work,native,snow), 'different public choice experiment on '+cpu)
        buckets = {}
        for index,(monitored,terminal) in enumerate(native[1]):
            buckets.setdefault((tuple(monitored),tuple(terminal)),[]).append(index)
        must(sorted(len(rows) for rows in buckets.values())==[1,1,255], 'changed observation partition')
        must({tuple(rows) for rows in buckets.values() if len(rows)==1} == {(0x54,), (256,)}, 'different unique outcomes')
        for index, row in enumerate(native[1]):
            name = 'close' if index == 256 else 'complete' if index == 0x54 else 'corrupt'
            sample = base['continuations'][name]
            result = sample['result']
            n, h = commitment(result)
            expected = (word(sample['watched_suffix']), [result['guest_socket_sent'], result['guest_socket_received'], n, *h])
            must(row == expected, 'choice differs from native '+name+' observation')
        good, bad, eof = base['continuations']['complete'], base['continuations']['corrupt'], base['continuations']['close']
        must(good['result'].get('complete_status') is True and good['result']['receipt_bytes'] == 36
             and bad['result']['receipt_bytes'] == eof['result']['receipt_bytes'] == 0
             and good['watched_suffix'][-1] == [1, 0x3857a4] and bad['watched_suffix'][-1] == [1, 0x385858]
             and eof['watched_suffix'] == [[0,0]], 'different terminal caller sites or receipt')
        measured[cpu] = {'compared_rows':len(native[1]), 'comparison_input_sha256':digest(encoded(native)),
                         'runtime_controls':controls(work,native,snow)}
    for filename in ('check.py','verify.py','projection.py','compare.rs','coupling.rs','README.md'):
        sources['proof/final-byte-choice-coupling/'+filename]=digest((HERE/filename).read_bytes())
    return {'schema':'final_byte_choice_coupling_v1','parents_sha256':PINS, 'inputs_sha256':sources,
            'tools_sha256':tool_pins,'verified_including_dependencies':count,'formal_controls':failures,
            'selected_client_sha256':docs[QUEUED]['native_client_sha256'], 'profiles':measured,
            'supplied_prefix_sha256':digest(canonical(snow_common)), 'snow_comparison_input_sha256':digest(encoded(snow)),
            'scope':{'byte_choices':256,'eof_choices':1,'hold_extends_word':False,'authentic_octet':0x54,
                     'strategy_uses_common_prefix_and_seed':True,'shared_seed_law':'arbitrary finite nonnegative weights',
                     'stopped_projected_acceptance_mass_difference':0,'receipt_published_only_at_terminal_observation':True,
                     'prefix_supplied':True,'native_finish_inputs_per_cpu':256,'new_native_socket_runs':0,
                     'socket_summary_uses_caller_contract_and_archives':True,'wall_clock_or_interleaved_socket_law':None,'production_probability':None}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources', type=Path, default=HERE.parents[1])
    p.add_argument('--verus', type=Path, default=os.getenv('ZDR_VERUS'))
    p.add_argument('--check', action='store_true')
    a=p.parse_args()
    if not a.verus: p.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory(prefix='final-byte-coupling-') as tmp:
        result=evidence(a.sources.resolve(),Path(tmp),a.verus.resolve())
    data=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if a.check:
        must(data==(HERE/'evidence.json').read_text(),'frozen evidence differs')
        print('Verified equality of the stopped final-byte experiment on both profiles')
    else:
        print(data,end='')

if __name__=='__main__':
    main()
