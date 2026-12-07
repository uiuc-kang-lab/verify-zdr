#!/usr/bin/env python3
"""Replay the selected native P-384 field subtraction and its two ordered magnitudes."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import subtract as proof
import triton
import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'proof/client-p384'))
import scalars
from dispatch import CLIENT
v_spec=importlib.util.spec_from_file_location('p384_sub_public_vectors',ROOT/'proof/client-p384/vectors.py')
vectors=importlib.util.module_from_spec(v_spec)
v_spec.loader.exec_module(vectors)
P=proof.P
PINS={
    'proof/client-p384/scalar-evidence.json':'5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998',
    'proof/client-p384-field-add/evidence.json':'af9ab7a55642882a393cfdfc10d737dec0f1ac6c9deb4f29e373cdfbd8044912',
    'proof/client-p384-point-mul/evidence.json':'70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e',
    'proof/client-p384-wnaf/evidence.json':'51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c',
}
CALLS={
    'ossl_ec_GFp_simple_add':('BN_mod_sub_quick',[0x3d39c4,0x3d39dc,0x3d3c3c,0x3d3c68,0x3d3cd8]),
    'ossl_ec_GFp_simple_dbl':('BN_mod_sub_quick',[0x3d3ed8,0x3d4084,0x3d40cc,0x3d4104]),
    'ossl_ec_GFp_simple_invert':('BN_usub',[0x3d4198]),
}
GUEST=('BN_new','BN_bin2bn','BN_bn2binpad','BN_mod_sub_quick','BN_usub','BN_free','read','write','__libc_start_main')

def sha(data):return hashlib.sha256(data).hexdigest()

def strict(verus,work):
    art=(HERE/'field.rs').read_text()
    def run(text):
        (work/'field.rs').write_text(text)
        return subprocess.run([verus,'--no-cheating','--rlimit','45','--num-threads','1','--triggers-mode','silent',
                               '--crate-type','lib','field.rs'],cwd=work,capture_output=True,text=True,timeout=90)
    ok=run(art)
    verified=re.search(r'verification results:: (\d+) verified, 0 errors',ok.stdout)
    if not verified or ok.returncode:raise ValueError(ok.stderr+ok.stdout)
    neg={}
    for name,a,b in (
        ('reverse high block borrow','self.a_high-self.low_borrow==','self.a_high+self.low_borrow=='),
        ('mistake signed difference for canonical residue','returned(a,b,first,correction)==(a-b)%prime()','returned(a,b,first,correction)==a-b'),
        ('reverse projective inversion','sub.magnitude()==(-y)%prime()','sub.magnitude()==y%prime()')):
        if art.count(a)!=1:raise ValueError('ambiguous arithmetic control')
        r=run(art.replace(a,b));log=r.stdout+r.stderr
        if not r.returncode or not re.search(r'error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)',log) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) or re.search(r'time.?out|rlimit|resource limit|error\[E',log,re.I):
            raise ValueError('different Verus rejection '+name+' '+log)
        neg[name]='rejected proof obligation'
    return int(verified[1]),neg

def machine_checks(image):
    cases={
        'word_blocks':{f'{n}/{mode}':proof.word_block(image,n,mode) for n in range(7) for mode in proof.MODES},
        'borrow_tail':{f'{n}/{int(alias)}':proof.high_tail(image,n,alias) for n in range(7) for alias in (False,True)},
        'normalization':{f'{n}/{k}':proof.normalize(image,n,k) for n in range(7) for k in range(n+1)},
        'expansion':{f'{mode}/{int(fail)}':proof.prologue(image,mode,fail) for mode in proof.MODES for fail in (False,True)},
        'field_wrapper':{f'{mode}/{order}':proof.wrapper(image,mode,order) for mode in proof.MODES for order in ('lt','eq','gt')},
        'identical_object':{mode:proof.wrapper(image,mode,'eq') for mode in ('equal','in_place_equal')},
        'failure_propagation':{f'{order}/{k}':proof.wrapper(image,'right',order,k) for order,k in [('lt',1),('lt',2),('gt',1)]},
    }
    return cases

def native_controls(image):
    f=HERE/'subtract.py';src=f.read_text()
    cases=[
        ('swap ordered operands','x0=op,x1=ap,x2=bp,x3=m','x0=op,x1=bp,x2=ap,x3=m','prologue',('right',False)),
        ('ignore low word borrow','sum(actual[1:],actual[0]),borrow)','sum(actual[1:],actual[0]),0)','word_block',(1,'right')),
        ('discard propagated high borrow','value-s.a.zx(64*count-1,before)','value','high_tail',(1,True)),
        ('retain excess top limb','cell(s,obj+8,4),k)','cell(s,obj+8,4),k+1)','normalize',(6,2)),
        ('signed result stays negative','cell(s,out+16,4),0)','cell(s,out+16,4),1)','wrapper',('left','lt')),
        ('deny valid prime correction','p-(b-a)))','p-(b-a)-1))','wrapper',('right','lt')),
    ]
    out={}
    for name,a,b,fn,args in cases:
        if src.count(a)!=1:raise ValueError('ambiguous native rejection '+name)
        ns={'__name__':'altered_field_subtraction','__file__':str(f)}
        exec(compile(src.replace(a,b),str(f),'exec'),ns)
        try:ns[fn](image,*args)
        except proof.Counterexample as e:
            if 'witness mismatch' in str(e):out[name]='concrete public counterexample'
            elif 'solver status' in str(e):out[name]='satisfiable symbolic negation'
            else:raise
        else:raise ValueError('accepted false transfer claim '+name)
    return out

def bindings(image,pts):
    elf=replay.old.proof.native.elf
    names=set(GUEST)|set(CALLS)|{'BN_ucmp','BN_sub','BN_add','bn_sub_words','bn_wexpand','BN_zero_ex'}
    syms=elf._symbol_locations(image)
    entries={}
    for name in sorted(names):
        (r,)=[s for s in syms if s['symbol']==name]
        addr,n=r['address'],r['size']
        entries[name]={'pc':hex(addr),'symbol':name,'bytes':n,'sha256':sha(elf._linked_data(image,addr,n,5))}
    for name,(fn,want) in CALLS.items():
        row=entries[name];pc=int(row['pc'],16)
        if row['sha256']!=pts['routine_sha256'][name]:raise ValueError('point method differs from selected semantics')
        code=elf._linked_data(image,pc,row['bytes'],5)
        found=[]
        for off in range(0,len(code),4):
            insn=struct.unpack_from('<I',code,off)[0]
            disp=4*(((insn&0x3ffffff)^0x2000000)-0x2000000)
            if insn>>26 in (5,0x25) and pc+off+disp==int(entries[fn]['pc'],16):found.append(pc+off)
        if found!=want:raise ValueError('wrong original field call sites')
    return entries

def native_vectors(work,target,clang,lld,qemu,entries):
    B=proof.BASE
    magnitudes={0,1,2,P-1,P-2,*[B**k for k in range(1,6)],*[B**k-1 for k in range(1,6)]}
    inputs={(a,b) for a in magnitudes for b in magnitudes}
    for key,_,_ in vectors.historical_signatures():
        x,y=(int.from_bytes(key[o:o+48],'big') for o in (1,49))
        for a,b in ((x,y),(y,x),(x*proof.LIMIT%P,y*proof.LIMIT%P)):
            inputs.add((a,b));inputs.add((a,a));magnitudes.update((a,b))
    rows=[(mode,flags,a,b) for a,b in sorted(inputs) for mode in range(5 if a==b else 3) for flags in (0,4)]
    rows += [(5,flags,0,b) for b in sorted(magnitudes) for flags in (0,4)]
    inp=bytearray();expected=bytearray()
    for mode,flags,a,b in rows:
        inp+=bytes([mode,flags])+P.to_bytes(48,'big')+a.to_bytes(48,'big')+b.to_bytes(48,'big')
        z=P-b if mode==5 else (a-b)%P
        expected+=bytes([(z.bit_length()+63)//64,0])+z.to_bytes(48,'big')
    asm=work/'sub.s'
    subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-fno-stack-protector','-Os','-fno-asynchronous-unwind-tables',
                    '-S',HERE/'public.c','-o',asm],check=True)
    start=(ROOT/'proof/client-p384/fixture.S').read_text().split('run_case:\n',1)[0]
    stubs={('libc_start' if k=='__libc_start_main' else k):entries[k] for k in GUEST}
    exe=replay.old.build_linked_runner(target,work,clang,lld,stubs,start+asm.read_text(),CLIENT)
    results={}
    for cpu in ('cortex-a53','max'):
        r=subprocess.run([qemu,'-cpu',cpu,exe],input=inp,capture_output=True,timeout=75)
        if r.returncode or r.stderr or r.stdout!=expected:raise ValueError(f'{cpu} field subtraction or inversion mismatch, rc={r.returncode} bytes={len(r.stdout)}')
        results[cpu]=sha(r.stdout)
    return {'cases_per_cpu':len(rows),'negative_before_correction':sum(a<b for m,_,a,b in rows if m<5),
            'unsigned_prime_minus_y':sum(m==5 for m,*_ in rows),'comparison_flags':[0,4],
            'input_sha256':sha(inp),'complete_normalized_outputs_sha256':results}

def run(work,target,verus,clang,lld,qemu):
    parents={}
    for rel,h in PINS.items():
        data=(ROOT/rel).read_bytes()
        if sha(data)!=h:raise ValueError('wrong parent '+rel)
        parents[Path(rel).parent.name]=json.loads(data)
    scalar=parents['client-p384'];wnaf=parents['client-p384-wnaf'];shared=parents['client-p384-field-add']
    for rel,h in shared['inputs_sha256'].items():
        if sha((ROOT/rel).read_bytes())!=h:raise ValueError('different ELF loader or shared machine transfer source '+rel)
    for rel,h in scalar['inputs'].items():
        if rel.endswith('/scalars.py') and sha((ROOT/rel).read_bytes())!=h:raise ValueError('different comparator source')
    image=target.read_bytes()
    if sha(image)!=CLIENT or any(v['client_sha256']!=CLIENT for v in parents.values()):raise ValueError('mismatched client image')
    paths={k:Path(shutil.which(str(tool))).resolve() for k,tool in [('clang',clang),('lld',lld),('qemu',qemu)]}
    paths.update({k:verus.parent/k for k in ('verus','z3','rust_verify','vstd.vir')})
    paths['triton']=Path(triton.__file__).resolve()
    for p in paths['triton'].with_name('triton_library.libs').iterdir():
        if p.is_file():paths[p.name]=p
    tools={k:sha(p.read_bytes()) for k,p in paths.items()}
    if tools!=wnaf['tools_sha256']:raise ValueError('different replay toolchain')
    if int(shared['field_prime_hex'],16)!=P or (str(P)+'int') not in (HERE/'field.rs').read_text():
        raise ValueError('different field modulus')
    symbols=bindings(image,parents['client-p384-point-mul'])
    cmp=scalars.comparison(paths['z3'],scalars.routines(image))
    if cmp!=scalar['comparison_queries_unsat']:raise ValueError('incomplete comparator verification')
    n,neg=strict(verus,work)
    cuts=machine_checks(image)
    mutations=native_controls(image)
    fixture=work/'arm';fixture.mkdir()
    vectors=native_vectors(fixture,target,clang,lld,qemu,symbols)
    return {'schema':1,'source_revision':parents['client-p384-point-mul']['source_revision'],
            'client_sha256':CLIENT,'parents_sha256':PINS,'tools_sha256':tools,'field_prime_hex':hex(P),
            'linked_symbols':symbols,'point_call_sites':{k:[hex(pc) for pc in pcs] for k,(_,pcs) in CALLS.items()},
            'strict_verus_obligations':n,'replayed_comparator_queries':cmp,'dual_solver_conditions':cuts,'source_controls':neg,
            'native_controls':mutations,'public_vectors':vectors,
            'scope':{'canonical_nonnegative_field_inputs':True,'covers_in_place_either_input':True,
                     'requires_successful_preserving_expansion':True,'unsigned_add_leaf_used':False},
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):sha((HERE/k).read_bytes()) for k in ('README.md','check.py','subtract.py','field.rs','public.c')}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('client',type=Path)
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    for k in ('clang','lld','qemu'):p.add_argument('--'+k,required=True)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='client-p384-field-sub-') as w:
        r=run(Path(w),args.client.resolve(),args.verus.resolve(),args.clang,args.lld,args.qemu)
    text=json.dumps(r,sort_keys=True,indent=2)+'\n'
    if args.check:
        if text!=(HERE/'evidence.json').read_text():raise ValueError('different field-subtraction receipt')
        print('matched modular field subtraction receipt')
    else:print(text,end='')
