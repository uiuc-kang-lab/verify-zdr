#!/usr/bin/env python3
"""Resource conditions for successful coordinate-blinding arithmetic in the selected client."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch

from routes import base,parent,short,P,SYMS,FIELD,SQUARE,TMP,A,ENTRY_ENCODE,HERE,resource_walk,require
from dispatch import CLIENT,GX,GY
ROOT=HERE.parents[1]
BLIND='proof/client-p384-point-blind/evidence.json'
PINS={BLIND:'3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02',
      'proof/client-p384-field-sub/evidence.json':'6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc'}
GUEST=('EC_GROUP_new_by_curve_name','EC_GROUP_get0_generator','EC_POINT_dup','EC_GROUP_free','EC_POINT_free',
       'BN_CTX_new','BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free','bn_wexpand','BN_bin2bn','BN_bn2binpad',
       FIELD,SQUARE,ENTRY_ENCODE,'read','write','__libc_start_main')


def fixture(args,entries):
    draws=[1,2,17,P-1,*(1<<(64*j) for j in range(1,6)),sorted((GX,GY))[0]]
    records=b''.join(v.to_bytes(48,'big') for v in draws)
    radix=1<<384
    out={}
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as tmp:
        work=Path(tmp);asm=work/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',asm],check=True)
        start=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        links={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in GUEST}
        exe=base.build_linked_runner(args.elf,work,args.clang,args.lld,links,start+asm.read_text(),CLIENT)
        cold=[]
        for cpu in ('max','cortex-a53'):
            r=subprocess.run([args.qemu,'-cpu',cpu,exe],input=records,capture_output=True,check=True,timeout=60)
            require(len(r.stdout)==164*len(draws) and not r.stderr,'incorrect resource snapshot size')
            for j,v in enumerate(draws):
                row=r.stdout[164*j:164*(j+1)]
                h=list(struct.unpack('<5I',row[:20]))
                require(h==[6,6,3,0,0],'unexpected fresh copied generator or fresh pool')
                cold=h
                vals=[GX*v**2%P,GY*v**3%P,v]
                require(row[20:]==b''.join((z*radix%P).to_bytes(48,'big') for z in vals),'wrong ordinary coordinate result')
            out[cpu]=sha256(r.stdout).hexdigest()
    return {'draws_per_cpu':len(draws),'checked_field_calls_per_cpu':6*len(draws),
            'fresh_x_y_z_temp_next_capacities':cold,'output_sha256':out}


def reducer(solver,elf,code,pcs):
    sys.path.insert(0,str(HERE.parent/'client-p384-mont-decode'))
    import decode_paths as rules
    from decode_machine import OD,WD
    literal=base.integration.native.elf._linked_data(elf.read_bytes(),0x22dd60,8,4)
    require(literal==bytes.fromhex('0000000001000000'),'different padding constant')
    for t in range(13):rules.prologue(solver,code,pcs,P,t,int.from_bytes(literal,'little'))
    for j in range(6):rules.row(solver,code,pcs,P,j)
    for place in (OD,WD-0x1000):
        for h,b in ((0,0),(0,1),(1,1)):rules.tail(solver,code,pcs,P,h,b,place)
    return {'entry_top_classes':13,'window_steps':6,'tail_classes':6,
            'growth_requests':[['product',12],['output',6]]}


def run(args):
    require(__debug__,'Python assertions must be active')
    for path,h in PINS.items():base.checked(ROOT/path,h)
    prior=json.loads((ROOT/BLIND).read_text())
    for path,h in prior['parents_sha256'].items():base.checked(ROOT/path,h)
    require(prior['completed_field_calls']==['BN_to_montgomery']+['BN_mod_mul_montgomery']*5 and
            prior['decoded_operations']==[['mul','z','l'],['mul','l','l'],['mul','x','v1'],['mul','v1','l'],['mul','y','v3']]
            and prior['coordinates']==['v2','v4','v0'],'different successful blinding call chain')
    for path in ('client-p384-mont-short','client-p384-mont-decode','client-p384-mont-encode'):
        doc=json.loads((HERE.parent/path/'evidence.json').read_text())
        for rel,h in doc['inputs_sha256'].items():base.checked(ROOT/rel,h)
    base.checked(args.elf,CLIENT);base.checked(args.solver,prior['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),prior['decoder_library_sha256'])
    for name in ('clang','lld','qemu'):base.checked(Path(shutil.which(str(getattr(args,name)))),prior['native_tool_sha256'][name])
    import triton
    tools=json.loads((HERE.parent/'client-p384-field-sub/evidence.json').read_text())['tools_sha256']
    base.checked(Path(triton.__file__),tools['triton'])
    for p in Path(triton.__file__).with_name('triton_library.libs').iterdir():
        if p.is_file():base.checked(p,tools[p.name])
    names=tuple(dict.fromkeys((*SYMS,*GUEST,'bn_sub_words')))
    with patch.object(base,'FUNCS',names):entries,code=base.linked(args.elf)
    pcs=parent.PCs(entries)
    for n in (FIELD,SQUARE,ENTRY_ENCODE,'BN_to_montgomery','BN_mod_mul_montgomery','BN_CTX_start','BN_CTX_get','BN_CTX_end'):
        if n in prior['linked_symbols']:
            require(prior['linked_symbols'][n]==[entries[n][k] for k in ('pc','bytes','sha256')],'different outer body')
    layer=json.loads(subprocess.check_output([sys.executable,'-B',str(HERE/'pool.py'),str(args.elf)],text=True,timeout=160))
    reduction=reducer(args.solver,args.elf,code,pcs)
    shapes={};profiles=set()
    for entry,classes in ((ENTRY_ENCODE,[(n,6) for n in range(1,7)]),
                          (FIELD,[(a,b) for a in range(7) for b in range(7)]),
                          (SQUARE,[(a,a) for a in range(7)])):
        items={}
        for a,b in classes:
            events,reqs=resource_walk(code,pcs,entry,a,b)
            require(not events or events in layer['nonallocating_pool_service_classes'],'unknown pool pattern')
            profiles.add(events)
            items[f'{a}/{b}']=[events,reqs]
        shapes[entry]=items
    require(profiles=={'','SGE','SGSEE','SGSGEE'},'uncovered pool schedule')
    neg=[layer.pop('negative')]
    for name,obj,n in [('eleven-word-product-buffer',TMP,11),('five-word-coordinate-output',A,5)]:
        try:resource_walk(code,pcs,FIELD,2,4,(obj,n))
        except ValueError as e:require(str(e)=='capacity too small for actual arithmetic request','unrelated resource rejection')
        else:raise ValueError('inadequate capacity accepted')
        neg.append(name)
    native=fixture(args,entries)
    dependencies=[*sorted(HERE.glob('*.py')),HERE/'README.md',HERE/'public.c',
                  HERE.parent/'client-p384-field-add/native.py',HERE.parent/'client-cose-signature/machine.py',
                  HERE.parent/'nsm-issuer/response_loops.py',HERE.parent/'nsm-issuer/request_execution.py',
                  HERE.parent/'client-p384/fixture.S',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return {'schema':1,'client_sha256':CLIENT,'source_revision':prior['source_revision'],
            'parents_sha256':PINS|prior['parents_sha256'],'inputs_sha256':{str(f.relative_to(ROOT)):base.sha(f) for f in dependencies},
            'solver_sha256':prior['solver_sha256'],'decoder_library_sha256':prior['decoder_library_sha256'],
            'native_tool_sha256':prior['native_tool_sha256'],'triton_sha256':tools['triton'],
            'linked_symbols':{n:[entries[n][k] for k in ('pc','bytes','sha256')] for n in names},
            'resource_invariant':{'destination_words_each':6,'first_free_bignum_words':12,'extra_descriptor_words':0,
                'unused_pool_descriptors':2,'unused_frame_slots':2,'pool_offset_min':1,'pool_offset_max':14,
                'active_depth_max':0x3ffffffd,'after_successful_nonzero_draw':True},
            'checked_helper_shapes':shapes,'shape_count':sum(map(len,shapes.values())),
            'pool':layer,'reducer':reduction,'semantic_controls':neg,'native':native,
            'caller_scope':'Sufficient conditional invariant at arithmetic entry. Actual fresh group and caller-pool fixture fails it before explicit reservation. The wNAF caller has no proved general establishment here.'}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('elf',type=Path);cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for n in ('clang','lld','qemu'):cli.add_argument('--'+n,required=True)
    cli.add_argument('--tmpdir',default=tempfile.gettempdir())
    print(json.dumps(run(cli.parse_args()),indent=2,sort_keys=True))
