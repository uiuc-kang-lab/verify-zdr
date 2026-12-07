#!/usr/bin/env python3
"""Check the concrete first-traffic equations and both ARM64 directions."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import runpy
import struct
import subprocess
import tempfile

from native import DECODER, PRIMITIVES, replay
from stage import DUPLEX, DUPLEX_HASH, HANDOFF, HANDOFF_HASH, HERE, ROOT, sha, stage

PINS = {
    'client_request_seal_evidence.json':'b8db9284f91820c903d97b022c660e430a4e799827dfafb68ce150ae5302055f',
    'transport-open-complete-evidence.json':'4905e5fa73b7849daf2bf0761d6ef7a412d69fa4be5d2fd17bc8fff03c21e6d8',
    'transport-seal-evidence.json':'249430051600fa80c856bdedd20c40023868860d1933054e90cdb5c7c26b98f0',
    'client_response_open_evidence.json':'ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828',
    'service_transport_handoff_evidence.json':'1294ac78ee54c970d1b2076e3835106ddbd68d521a3d8b45b0ef58e6f9ada933',
    'client_transport_handoff_evidence.json':'1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def relative(path):
    return str(path.relative_to(ROOT))


def elf_symbol(image, row):
    pc = int(row['pc'],16)
    size = row['bytes']
    table = struct.unpack_from('<Q',image,32)[0]
    entry, count = struct.unpack_from('<HH',image,54)
    for i in range(count):
        kind, flags, offset, addr, _, filesz, _, _ = struct.unpack_from('<II6Q',image,table+i*entry)
        if kind == 1 and flags & 1 and addr <= pc and pc+size <= addr+filesz:
            lo = offset+pc-addr
            return hashlib.sha256(image[lo:lo+size]).hexdigest()
    raise ValueError('instruction range missing at '+row['pc'])


def links(client, original, framed):
    reports = {}
    for name, expected in PINS.items():
        path = DECODER/name
        require(sha(path)==expected, 'different native proof '+name)
        reports[name] = json.loads(path.read_bytes())
    cs = reports['client_request_seal_evidence.json']
    co = reports['client_response_open_evidence.json']
    ss = reports['transport-seal-evidence.json']
    so = reports['transport-open-complete-evidence.json']
    ch = reports['client_transport_handoff_evidence.json']['layout']
    sh = reports['service_transport_handoff_evidence.json']['abi']
    require(ch['request_key']=='initiator Split T1' and sh['receive_key']=='T1', 'wrong request direction')
    require(ch['response_key']=='initiator Split T2' and sh['send_key']=='T2', 'wrong response direction')
    require([ch[k] for k in ('send_key_in_established','receive_key_in_established','receive_key_in_awaiting')]
            ==[0,32,40], 'wrong live client slots')
    for row in (ch,sh,cs['interface'],co['call']):
        require((row['nonce'],row['ad_bytes'])==(0,0), 'wrong transport input domain')
    require(cs['lengths']=={'minimum_plaintext':9,'maximum_plaintext':61449,'minimum_wire_body':25,
                            'maximum_wire_body':61465,'tag_bytes':16}, 'wrong client seal sizes')
    require(co['call']['payload_range']==[10,61450] and co['call']['wire_range']==[26,61466], 'wrong client open sizes')
    require(so['scope']['admitted_payload_bytes']==[1,65519] and sh['received_request_wire_bytes']==[25,16417],
            'wrong service provider/caller ranges')
    require(sh['sent_response_wire_bytes']==[26,61466] and so['scope']['public_machine']=='CANDIDATE_SNOW_OPEN_PUBLIC',
            'different service proof')
    require(ch['public_seal']==cs['interface']['entry'] and ch['public_open']==co['call']['open'], 'different client entries')
    kernel_log = (DECODER/'snow-open-complete-kernel.log.gz').read_bytes()
    require(hashlib.sha256(gzip.decompress(kernel_log)).hexdigest()==so['common_results']['kernel_log_sha256'],
            'different service open kernel transcript')
    layouts = [cs['symbols'],co['symbols'],ss['same_image_replay']['linked_layout'],so['common_results']['native_symbols']]
    require(layouts[2]['aead_noise_encrypt']['pc']==sh['public_response_seal'] and
            layouts[3]['aead_noise_decrypt']['pc']==sh['public_request_open'], 'different service entries')
    service_images = [original.read_bytes(),framed.read_bytes()]
    client_image = client.read_bytes()
    for service_name, data in zip(('original','framed'),service_images):
        digest = hashlib.sha256(data).hexdigest()
        require(digest==ss['images'][service_name]['elf_sha256']==so['images'][service_name]['elf_sha256']
                ==cs['service_elf_sha256'][service_name]==co['service_elf_sha256'][service_name], 'different service image')
    require(hashlib.sha256(client_image).hexdigest()==cs['client_elf_sha256']==co['client_elf_sha256'], 'different client image')
    kernels = {}
    for name in ('chacha_apply','chacha_block','poly_key','poly_block','poly_proc','poly_finalize','poly_final'):
        expected = layouts[0][name]['sha256']
        for index, layout in enumerate(layouts):
            row = layout[name]
            for image in ([client_image] if index<2 else service_images):
                require(row['sha256']==expected==elf_symbol(image,row), 'different native arithmetic leaf '+name)
        kernels[name] = {'sha256':expected,'bytes':layouts[0][name]['bytes'],
                         'client':layouts[0][name]['pc'],'service':layouts[2][name]['pc']}
    common = set(cs['hol_statement_sha256']) & set(co['hol_statement_sha256'])
    require(all(cs['hol_statement_sha256'][k]==co['hol_statement_sha256'][k] for k in common),
            'client kernel statement differs by direction')
    return kernels,{k:cs['hol_statement_sha256'][k] for k in sorted(common)}


MUTATIONS = [
    ('accept unequal numerical tag','traffic','traffic','first_packet',
     'cipher.skip(boundary) == tag(key,encrypted)','cipher.skip(boundary) != tag(key,encrypted)'),
    ('drop directional key alignment','traffic','traffic','same_key',
     's.send_key()==r.receive_key(), sending(s)','s.send_key()==r.send_key(), sending(s)'),
    ('omit post-send receiving relation','attested_client_session','traffic_application','completed',
     '&&& crate::traffic::unchanged(start,next)','&&& true'),
    ('restrict handshake tag to wrong associated-data size','source_transport_handoff','source_transport_handoff','honest_flight',
     'ad.len()==32 ==>','ad.len()==31 ==>'),
    ('wrong final ChaCha rotation','traffic','traffic','numerical_examples','let b = rot(b ^ c, 7);','let b = rot(b ^ c, 8);'),
]


def controls(work, lib, flags):
    result = {}
    for label, file, module, function, original, changed in MUTATIONS:
        path = lib.with_name(file+'.rs')
        positive = path.read_text()
        require(positive.count(original)==1, 'mutation anchor differs '+label)
        path.write_text(positive.replace(original,changed))
        try:
            args = [*flags,'--verify-only-module',module,'--verify-function','*'+function,lib]
            proc = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=130)
        finally:
            path.write_text(positive)
        out = proc.stdout+proc.stderr
        semantic = re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|Computation resulted in .*)$',out,re.M|re.I)
        # Verus reports a false computed numeral before its SMT summary.
        if re.search(r'^error: (?:`assert_by_compute_only` failed to simplify down to true; instead got: false|assertion failed by computation; evaluated to false|expression simplifies to false|expression simplifies to `.*`, which evaluates to false)\s*$',out,re.M):
            semantic.append('numerical equality evaluated to false')
        require(proc.returncode!=0 and semantic and f'{module}.rs:' in out and
                not re.search(r'error\[E|timed out|time.?out|rlimit exceeded|resource limit exceeded',out,re.I),
                'missing scoped semantic failure '+label+'\n'+out)
        result[label] = {'function':module+'::'+function,'diagnostic':sorted(set(semantic))}
    return result


def evidence(work, args):
    lib = stage(work)
    parent = json.loads((DUPLEX/'evidence.json').read_bytes())
    tools = dict(parent['tools_sha256'])
    for name, expected in tools.items():
        require(sha(args.verus.parent/name)==expected, 'different verifier '+name)
    native_tools = json.loads((DECODER/'client_request_seal_evidence.json').read_bytes())['tools_sha256']
    for name in ('clang','lld','qemu'):
        actual = sha(getattr(args,name))
        require(actual==native_tools[name], 'different native tool '+name)
        tools[name] = actual
    kernel, common = links(args.client,args.original,args.framed)
    flags = [args.verus,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','1',
             '--rlimit','60','--triggers-mode','silent']
    strict = runpy.run_path(str(DUPLEX/'stage.py'))['session']['strict']
    count = strict([*flags,'--no-cheating',lib],work)
    semantic = controls(work,lib,flags)
    native = replay(work,args.client,args.original,args.framed,args.clang,args.lld,args.qemu)
    files = [p for p in HERE.iterdir() if p.suffix in ('.py','.rs','.S','.md')]
    files.extend([HANDOFF/'check_source_transport_handoff.py',HANDOFF/'source_transport_handoff.rs',DUPLEX/'stage.py',
                  DUPLEX/'response.rs',DECODER/'snow-open-complete-kernel.log.gz',PRIMITIVES/'check_primitive_vectors.py',
                  PRIMITIVES/'check_integration.py',PRIMITIVES/'client-writer-layout.json',PRIMITIVES/'primitive-layout.json',
                  DECODER/'client-second-layout.json',ROOT/'tee/boundary/src/noise_nk.rs'])
    parents = {relative(DECODER/k):v for k,v in PINS.items()}
    parents[relative(DUPLEX/'evidence.json')] = DUPLEX_HASH
    parents[relative(HANDOFF/'source_transport_handoff_evidence.json')] = HANDOFF_HASH
    return {'schema':1,'parents_sha256':parents,'strict_verus_obligations':count,'semantic_controls':semantic,
            'native_common_kernels':kernel,'shared_client_hol_statements_sha256':common,'native':native,
            'tools_sha256':tools,'inputs_sha256':{relative(p):sha(p) for p in files},
            'staged_modules_sha256':{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob('*.rs')},
            'application':{'theorem':'traffic_application::completed','same_handshake_slot_correspondence_required':True,
                           'post_request_incoming_preserved':True,'unconditional_key_agreement':False,
                           'requires_observed_relay_segments':True,'protocol_handshake_tag_plaintext_bytes':0,
                           'separate_sender_receiver_numerical_interpretations':True,'live_deployment':False}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('client','original','framed'):
        parser.add_argument(name,type=Path)
    for name in ('verus','clang','lld','qemu'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    for name in ('client','original','framed','verus','clang','lld','qemu'):
        setattr(args,name,getattr(args,name).resolve())
    with tempfile.TemporaryDirectory(prefix='duplex-traffic-') as tmp:
        report = evidence(Path(tmp),args)
    encoded = json.dumps(report,sort_keys=True,indent=2)+'\n'
    if args.check:
        require(encoded==(HERE/'evidence.json').read_text(),'different traffic evidence')
        print('matched duplex traffic proof and native exchanges')
    else:
        print(encoded,end='')
