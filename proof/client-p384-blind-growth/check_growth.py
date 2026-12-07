#!/usr/bin/env python3
"""Verify positive growth and its aggregate bound for the selected coordinate blinder."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import relocation
import reducer
import budget

routes = relocation.routes
base = routes.base
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORAGE = 'proof/client-p384-blind-storage/evidence.json'
CALLER = 'proof/client-p384-blind-caller/evidence.json'
PINS = {
    STORAGE: 'a2fda587a87c0d225223aa0d59402460882cdc93841e9cdc287023a3300f560d',
    CALLER: 'db8b4abd1ab243273fd38bbfffb127f5a90b568935792f48a1b28211a1783d1c',
}
GUEST = ('BN_new','BN_secure_new','BN_CTX_new','BN_CTX_start','BN_CTX_get','BN_CTX_end',
         'BN_CTX_free','BN_free','BN_bin2bn','BN_bn2binpad','bn_wexpand','write','__libc_start_main','memset')
PROVIDERS = ('bn_expand2','CRYPTO_calloc','CRYPTO_secure_calloc','CRYPTO_clear_free',
             'CRYPTO_secure_clear_free','memcpy')


def document(name):
    return json.loads((ROOT/name).read_text())


def fixture(args, entries, digest):
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as tmp:
        work = Path(tmp)
        assembly = work/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-vectorize','-fno-slp-vectorize','-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',assembly],check=True)
        prefix = (HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        links = {('libc_start' if n == '__libc_start_main' else n):entries[n] for n in GUEST}
        image = base.build_linked_runner(args.elf,work,args.clang,args.lld,links,
                                         prefix+assembly.read_text(),digest)
        counts = {}
        for cpu in ('max','cortex-a53'):
            result = subprocess.run([args.qemu,'-cpu',cpu,image],capture_output=True,check=True,timeout=60)
            base.require(result.stdout == bytes([24,16]) and not result.stderr,'public allocation fixture')
            counts[cpu] = {'grown_public_numbers':result.stdout[0],'released_and_reborrowed_contexts':result.stdout[1]}
    return counts


def verify(args):
    base.require(__debug__,'Python assertions must be enabled')
    for path, checksum in PINS.items():
        base.checked(ROOT/path,checksum)
    storage = document(STORAGE)
    caller = document(CALLER)
    base.require(caller['client_sha256']==storage['client_sha256'] and
                 caller['native']['copy_then_blind_cases']==64,'different reached caller')
    parents = {**storage['parents_sha256'],**PINS}
    for path, checksum in parents.items():
        base.checked(ROOT/path,checksum)
        for source,h in document(path).get('inputs_sha256',{}).items():
            base.checked(ROOT/source,h)
    point = document('proof/client-p384-point-blind/evidence.json')
    base.require(point['completed_field_calls']==['BN_to_montgomery']+['BN_mod_mul_montgomery']*5
                 and point['decoded_operations']==[['mul','z','l'],['mul','l','l'],['mul','x','v1'],
                                                   ['mul','v1','l'],['mul','y','v3']]
                 and point['coordinates']==['v2','v4','v0'],'different output roles')
    base.checked(args.elf,storage['client_sha256'])
    base.checked(args.solver,storage['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),storage['decoder_library_sha256'])
    for name in ('clang','lld','qemu'):
        base.checked(Path(shutil.which(str(getattr(args,name)))),storage['native_tool_sha256'][name])
    import triton
    libraries = document('proof/client-p384-field-sub/evidence.json')['tools_sha256']
    base.checked(Path(triton.__file__),libraries['triton'])
    for path in Path(triton.__file__).with_name('triton_library.libs').iterdir():
        if path.is_file():base.checked(path,libraries[path.name])
    names = tuple(dict.fromkeys((*routes.SYMS,routes.ENTRY_ENCODE,'bn_sub_words',*GUEST,*PROVIDERS)))
    with patch.object(base,'FUNCS',names):
        entries,code = base.linked(args.elf)
    pcs = routes.parent.PCs(entries)
    linked = {n:[e[k] for k in ('pc','bytes','sha256')] for n,e in entries.items()}
    for name,symbol in storage['linked_symbols'].items():
        if name in linked:base.require(linked[name]==symbol,'changed linked '+name)
    services = subprocess.run([sys.executable,'-B',HERE/'services.py',args.elf],
        input=json.dumps({n:int(e['pc'],16) for n,e in entries.items()}),
        text=True,stdout=subprocess.PIPE,check=True,timeout=600)
    paths = storage['checked_helper_shapes']
    base.require({k:len(v) for k,v in paths.items()} ==
                 {routes.FIELD:49,routes.SQUARE:7,routes.ENTRY_ENCODE:6},'missing call shapes')
    field = relocation.field_cases(code,pcs,paths)
    patterns = {tuple(v) for v in field['move_patterns']}
    expected = {(),('output',),('scratch',),('scratch','output'),
                ('scratch','scratch'),('scratch','scratch','output')}
    base.require(patterns == expected and field['additional_recycled_base_cases']>0,
                 'missing positive move, recycled-base or stable-storage control')
    lit = base.integration.native.elf._linked_data(args.elf.read_bytes(),0x22dd60,8,4)
    base.require(lit==bytes.fromhex('0000000001000000'),'changed Montgomery padding constant')
    reduce = reducer.checked(args.solver,code,pcs,int.from_bytes(lit,'little'))
    limits = budget.verify(args.solver,paths,routes.FIELD,routes.SQUARE,routes.ENTRY_ENCODE)
    native = fixture(args,entries,storage['client_sha256'])
    adapted = [HERE.parent/'client-p384-blind-storage/routes.py', HERE.parent/'client-p384-mont-decode/decode_paths.py']
    pins = [*sorted(HERE.glob('*.py')), HERE/'public.c', HERE/'README.md', *adapted,
            HERE.parent/'client-p384-field-add/native.py', HERE.parent/'client-cose-signature/machine.py',
            HERE.parent/'client-p384/fixture.S', ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    checksums = lambda seq:{str(p.relative_to(ROOT)):base.sha(p) for p in seq}
    return {'schema':1,'source_revision':storage['source_revision'],'client_sha256':storage['client_sha256'],
            'parents_sha256':parents,'inputs_sha256':checksums(pins),'restored_proof_sources_sha256':checksums(adapted),
            'linked_symbols':linked,'solver_sha256':storage['solver_sha256'],'native_tool_sha256':storage['native_tool_sha256'],
            'decoder_library_sha256':storage['decoder_library_sha256'],'triton_tools_sha256':libraries,
            'caller_site':caller['native']['caller_site'],'field':field,'services':json.loads(services.stdout),
            'reducer':reduce,'budget':limits,'native':native,
            'sufficient_resources':{'spare_frame_indexes':2,'spare_pool_descriptors':2,
              'initial_output_and_product_words':'valid live top only','active_pool_count':'1..4294967293',
              'maximum_active_frame_depth':1073741821,'growth':'successful fresh allocation and framed library services'},
            'controls':['ordinary zero-move and output-only classes both reached',
                        'two consecutive scratch moves followed by an output move reached',
                        'empty descriptors use either an absent or an owned pointer',
                        'new backing is retained after complete context release and reborrow']}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf',type=Path)
    parser.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for name in ('clang','lld','qemu'):
        parser.add_argument('--'+name,required=True)
    parser.add_argument('--tmpdir',default=tempfile.gettempdir())
    print(json.dumps(verify(parser.parse_args()),sort_keys=True,indent=2))
