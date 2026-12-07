#!/usr/bin/env python3
"""Check the selected encoder's address-only header decoder and replay original request traffic."""
import argparse
import hashlib
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT_NAMES = ('native-request-queue', 'request-header-source-view', 'native-reference-approval')
PARENT_PINS = {
    'native-request-queue': 'da2536727c08e199ac5e812dcbe6543acc1bfa1350d251f25a7dac19f65839f2',
    'request-header-source-view': 'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
    'native-reference-approval': 'e11fe4de4cfbe815922ba02160d169d42b5ba24a532f0e607c211bbb1cc2faea',
}
CPUS = ('cortex-a53', 'max')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def verify_decoder(verus, work):
    source = (HERE / 'decode.rs').read_text()
    common = [str(verus), '--no-cheating', '--num-threads', '1', '--triggers-mode', 'silent']
    binary = work / 'decode'
    run = subprocess.run([*common, '--compile', '-o', binary, HERE / 'decode.rs'], cwd=work,
                         text=True, capture_output=True, check=True)
    require('verification results:: 4 verified, 0 errors' in run.stdout + run.stderr, 'unexpected proof count')
    changes = {
        'forget_record_overhead': ('Some(end_offset + 25)', 'Some(end_offset + 24)'),
        'treat_any_join_as_empty': ('if pc == 0x38edec && successor == 0x38ee00 && width == 0 {',
                                    'if successor == 0x38ee00 && width == 0 {'),
        'publish_at_incomplete_cut': ('Cut::Pending => None,', 'Cut::Pending => Some(33),'),
    }
    for name, (before, after) in changes.items():
        require(source.count(before) == 1, 'changed decoder mutation site')
        mutant = work / 'mutant.rs'
        mutant.write_text(source.replace(before, after))
        cmd = subprocess.run([*common, mutant], cwd=work, text=True, capture_output=True)
        log = cmd.stdout + cmd.stderr
        require(cmd.returncode != 0 and 'postcondition not satisfied' in log, 'wrong negative result: ' + name)
    return binary, list(changes)


def native_controls(raw, image, machine):
    from request_execution import Counterexample
    changes = (
        ('base_from_source', 0x56c2f4, 0x56c2f0, lambda code: machine.copy_path(code, machine.CASES[0])),
        ('small_tail_at_start', 0x56c374, 0x56c36c, lambda code: machine.copy_path(code, machine.CASES[0])),
        ('long_tail_at_previous_pair', 0x56c474, 0x56c470,
         lambda code: machine.copy_path(code, machine.CASES[-1], 'tail')),
    )
    for name, dst, src, verify in changes:
        altered = bytearray(raw)
        offset = next(o + dst - v for v, _, o, n, flags in image.segments if flags == 5 and v <= dst < v+n)
        altered[offset:offset+4] = image.static(src, 4, 5)
        try:
            verify(bytes(altered))
        except Counterexample as exc:
            require('committed store address' in str(exc), 'unexpected failing claim: ' + name)
        else:
            raise ValueError('native mutation escaped: ' + name)
    return [case[0] for case in changes]


def replay(args, work):
    dirs = ('native-request-queue','model-decoder','native-client-record-sites','committed-tcp-reader',
            'causal-tcp-flight','nsm-issuer')
    sys.path[:0] = [str(ROOT / 'proof' / d) for d in dirs]
    import encoder_machine as machine
    import encoder_observer as observe
    import probe
    from response_loops import Slice
    import triton
    parents = {f'proof/{n}/evidence.json': PARENT_PINS[n] for n in PARENT_NAMES}
    require(all(sha(ROOT / p) == h for p,h in parents.items()), 'different predecessor')
    read = lambda n: json.loads((ROOT / 'proof' / n / 'evidence.json').read_bytes())
    queue = read('native-request-queue')
    require(sha(args.client) == queue['images']['client'], 'different selected client')
    require(queue['reference_request_limits'] == {'original':16392,'framed':16392}, 'different body limit')
    native_tools = {k: sha(getattr(args,k)) for k in ('clang','lld','qemu')}
    require(native_tools == queue['native_tools_sha256'], 'different fixture tools')
    strict_tools = queue['strict_tools_sha256']
    require(sha(args.verus) == strict_tools['verus'] and
            all(sha(args.verus.parent / k) == v for k,v in strict_tools.items()), 'different verifier')
    module = Path(inspect.getfile(triton))
    solvers = {'triton':sha(module), **{p.name:sha(p) for p in module.with_name('triton_library.libs').glob('*.so*')}}
    require(solvers == read('native-reference-approval')['root_guard']['tools_sha256'], 'different dual-solver engine')
    raw = args.client.read_bytes()
    image = Slice(raw, machine.PREFIX)
    linked = {name: {'pc':hex(pc),'bytes':size,'sha256':hashlib.sha256(image.static(pc,size,5)).hexdigest()}
              for name,pc,size in (('protocol::encode_request',0x38ed68,196),('memcpy',machine.COPY,396))}
    require(linked['protocol::encode_request']['sha256'] == queue['linked']['protocol::encode_request']['sha256'],
            'different request encoder')
    native = machine.replay(raw)
    machine_negatives = native_controls(raw, image, machine)
    decoder, decoder_negatives = verify_decoder(args.verus, work)
    # One retired store cannot authorize a header. Returning to the zero-case join
    # from nonempty memcpy cannot be credited as the zero branch.
    controls = ((0, 0, 0, 0), (0x56c478, machine.AFTER_COPY, 0, 0),
                (0x56c474, 0x56c474, 512, 16), (0x56c474, 0x56c478, 512, 8))
    require(all(observe.decide(decoder, 32, *case) == 'wait' for case in controls), 'incomplete projection accepted')
    guest = probe.build(ROOT, work, args.client, args.clang, args.lld)
    rows = {}
    for n in observe.PROMPTS:
        per_cpu = [observe.capture(work, guest, args.qemu, cpu, n, decoder) for cpu in CPUS]
        require(per_cpu[0] == per_cpu[1], 'different CPU result')
        rows[str(n)] = per_cpu[0]
    paths = [HERE / n for n in ('encoder_machine.py','encoder_observer.py','check.py','decode.rs')]
    extra = ('proof/native-request-queue/probe.py','proof/native-request-queue/client.S',
             'proof/committed-tcp-reader/tcp_reader.py','proof/causal-tcp-flight/loopback.py',
             'proof/nsm-issuer/response_loops.py','proof/nsm-issuer/request_execution.py',
             'proof/nsm-issuer/wire_vectors.py','proof/model-decoder/second_flight_ingress_vectors.py',
             'tee/nitro/src/protocol.rs','assurance/security-experiment.md')
    return {'schema':'native-encoder-access-v1','parents_sha256':parents,
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in [*paths,*(ROOT / f for f in extra)]},
            'images':queue['images'], 'reference_request_limits':queue['reference_request_limits'], 'linked':linked,
            'native_tools_sha256':native_tools,'strict_tools_sha256':strict_tools,'solver_tools_sha256':solvers,
            'machine_paths':native,'native_controls':machine_negatives,'strict_obligations':4,
            'strict_controls':decoder_negatives,'rejected_partial_projections':len(controls),
            'cpus':list(CPUS),'sessions':len(rows)*len(CPUS),'cases':rows,
            'scope':{'prompt_bytes':[0,16384], 'encoder_entry':'successful allocation in the trusted ARM64 client',
                     'observation':'addressed architectural writes with exact byte addresses and widths, or direct empty branch',
                     'calibration':'post-approval public fixture and separate relay queue',
                     'simulator_receives_register_values':False,'coarse_location_always_suffices':False,
                     'observed_before_first_request_send':True,'deployed_client_view_delivered':None,
                     'native_distribution':None,'live_approval':False}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('client','clang','lld','qemu'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not args.verus:
        parser.error('supply the pinned Verus executable')
    for name in ('client','clang','lld','qemu','verus'):
        setattr(args,name,getattr(args,name).resolve(strict=True))
    with tempfile.TemporaryDirectory() as tmp:
        record = replay(args, Path(tmp))
    data = json.dumps(record, sort_keys=True, indent=2) + '\n'
    if args.check:
        require(data == (HERE / 'evidence.json').read_text(), 'reference receipt changed')
    sys.stdout.write(data)


if __name__ == '__main__':
    main()
