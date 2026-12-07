#!/usr/bin/env python3
"""Replay native P-384 odd-representative halving and its point-addition interface."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import half_native as native
import triton
import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE.parent/'client-p384-point-add'),str(HERE.parent/'client-p384')]
import check_add
import public_add
import algebra as point_algebra
from dispatch import CLIENT,REV
from half_native import P,R,B

PINS={
    'proof/client-p384-point-add/evidence.json':'4b568c77d9e6d40ef81f227e4187cad35572ddf5124f479c2cb8b6be7057909e',
    'proof/client-p384-field-sub/evidence.json':'6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc',
    'proof/client-p384-field-add/evidence.json':'af9ab7a55642882a393cfdfc10d737dec0f1ac6c9deb4f29e373cdfbd8044912',
}
GUEST=('BN_new','BN_bin2bn','BN_bn2binpad','BN_is_odd','BN_add','BN_rshift1','BN_free','read','write','__libc_start_main')
CALLS={'BN_mod_sub_quick':0x3d3cd8,'BN_is_odd':0x3d3ce4,'BN_add':0x3d3cf8,'BN_rshift1':0x3d3d08}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def native_checks(image):
    return {
        'continuous_caller':{f'{n}/{int(odd)}/{int(carry)}/{int(alias)}':native.joined(image,(n,odd,carry,a,b),alias)
                             for n,odd,carry,a,b in native.intervals() for alias in (False,True)},
        'odd_lift':{f'{n}/{int(fail)}':native.lifted(image,n,fail) for n in range(1,7) for fail in (False,True)},
        'right_shift':{f'{n}/{int(alias)}/{int(one)}/{int(fail)}':native.shifted(image,n,alias,one,fail)
                       for n in range(8) for alias in (False,True) for one in ((False,True) if n==1 else (False,))
                       for fail in ((False,True) if n and not alias else (False,))},
        'caller_allocation_interface':{f'{n}/{int(odd)}/{int(alias)}':native.point(image,n,odd,alias)
                                       for n in range(7) for odd in ((False,True) if n else (False,)) for alias in (False,True)},
        'failure_propagation':{x:native.point(image,3,True,False,x) for x in ('sub','add','shift')},
        'native_expansion_gate':{str(int(f)):native.expansion(image,f) for f in (False,True)},
    }


def semantic_controls(image):
    file=HERE/'half_native.py'
    src=file.read_text()
    trials=[
        ('drop seventh word','load(s,dest,7),z)','load(s,dest,7),z&s.bv(R-1,448))','lifted',(4,)),
        ('ignore high carry in physical top','s.bv(6,32)+s.a.extract(415,384,z)','s.bv(6,32)','lifted',(6,)),
        ('lose vector cross-word parity','lo,hi=a<<63,b<<63','lo,hi=a<<62,b<<62','shifted',(7,False)),
        ('misplace saved add carry','s.a.extract(31-j,31-j,v)','s.a.extract(30-j,30-j,v)','lifted',(6,)),
        ('wrong overlaid output','logical half of all input words\',load(s,dest,n),s.a.bvlshr','logical half of all input words\',load(s,dest,n),s.a.bvshl','shifted',(3,True)),
        ('skip odd lift at selected caller','expected=t+s.bv(P,448) if odd else t','expected=t','joined',((3,True,True,R-P,B**3-1),False)),
        ('report a failed shift as successful','registers(s,x21=int(not fail),sp=stack)','registers(s,x21=1,sp=stack)','point',(2,True,False,'shift')),
    ]
    controls={}
    for name,before,after,fn,args in trials:
        if src.count(before)!=1:raise ValueError(f'ambiguous control {name}')
        ns={'__file__':str(file),'__name__':'changed_field_half'}
        exec(compile(src.replace(before,after),str(file),'exec'),ns)
        try:ns[fn](image,*args)
        except native.Counterexample as e:
            msg=str(e)
            if 'witness mismatch' in msg:controls[name]='concrete counterexample'
            elif 'solver status' in msg:controls[name]='satisfiable symbolic counterexample'
            else:raise
        else:raise ValueError('accepted false native proposition '+name)
    return controls


def verus_checks(verus,work):
    src=(HERE/'field.rs').read_text()
    def run(text):
        (work/'field.rs').write_text(text)
        proc=subprocess.run([verus,'--no-cheating','--num-threads','1','--rlimit','45','--triggers-mode','silent',
                             '--crate-type','lib','field.rs'],cwd=work,text=True,capture_output=True,timeout=90)
        return proc.returncode,proc.stdout+proc.stderr
    rc,msg=run(src);ok=re.search(r'verification results:: (\d+) verified, 0 errors',msg)
    if rc or not ok:raise ValueError('strict integer proof '+msg)
    rejected={}
    for name,a,b in [('omit odd correction','else { t+prime() }','else { t }'),
                     ('strict carry threshold','t>=radix384()-prime()','t>radix384()-prime()'),
                     ('divide decoded coordinate twice','(2*coordinate(t)*factor)%prime()==','(coordinate(t)*factor)%prime()==')]:
        if src.count(a)!=1:raise ValueError('ambiguous integer control')
        rc,msg=run(src.replace(a,b))
        if not rc or not re.search(r'error: (postcondition not satisfied|assertion failed|precondition not satisfied)',msg) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',msg) or re.search(r'time.?out|rlimit|resource limit|error\[E',msg,re.I):
            raise ValueError('semantic Verus control had a different outcome: '+name+' '+msg)
        rejected[name]='rejected obligation'
    return int(ok[1]),rejected


def symbols(image,pts):
    elf=replay.old.proof.native.elf
    loc=elf._symbol_locations(image)
    named={}
    for k in sorted(set(GUEST)|set(CALLS)|{'ossl_ec_GFp_simple_add','bn_add_words','BN_is_zero','BN_zero_ex','bn_wexpand','bn_expand2'}):
        (entry,)=[r for r in loc if r['symbol']==k]
        pc=entry['address'];code=elf._linked_data(image,pc,entry['size'],5)
        named[k]={'symbol':k,'pc':hex(pc),'bytes':len(code),'sha256':sha(code)}
        if k in pts['routine_sha256'] and sha(code)!=pts['routine_sha256'][k]:raise ValueError('different parent routine '+k)
    for k,address in CALLS.items():
        word=int.from_bytes(elf._linked_data(image,address,4,5),'little')
        target=address+4*(((word&0x3ffffff)^0x2000000)-0x2000000)
        if word>>26!=0x25 or target!=int(named[k]['pc'],16):raise ValueError('different caller edge '+k)
    return named


def public_vectors(work,target,clang,lld,qemu,named):
    # Parent generic chord fixture, computed from public projective inputs.
    chord=[]
    for a,b,z,w in ((1,2,1,1),(1,2,1,17),(2,3,11,1),(2,5,3,11),(3,-5,P-1,27)):
        xa,ya,_=public_add.projective(a,z);xb,yb,_=public_add.projective(b,w)
        u=xa*w*w%P;v=xb*z*z%P;s=ya*w**3%P;t=yb*z**3%P
        h=(u-v)%P;d=(s-t)%P;n=(u+v)*h*h%P;xx=(d*d-n)%P
        chord.append((d*(n-2*xx)-(s+t)*h**3)*R%P)
    if set(k%2 for k in chord)!={0,1}:raise ValueError('generic chord parity coverage')
    vals={0,1,2,3,P-3,P-2,P-1,R-P,R-P-2,R-P+2,*chord}
    for k in range(1,7):
        for u in [B**k-3,B**k-2,B**k-1,B**k,B**k+1,B**k+2]:
            if 0<=u<P:vals.add(u)
    raw={0,1,2,3}
    for k in range(1,8):
        raw.update((B**(k-1),B**(k-1)+1,2*B**(k-1)-1,2*B**(k-1),B**k-2,B**k-1))
        raw.add(sum(((0x0101010101010101*i)^(B-1 if i%2 else 0))<<(64*i) for i in range(k)))
    rows=[(mode,t) for mode in range(4) for t in sorted(vals if mode<2 else raw)]
    def state(value):
        return bytes([(value.bit_length()+63)//64,0])+value.to_bytes(56,'big')
    data=bytearray();exp=bytearray()
    for mode,t in rows:
        data+=bytes([mode])+P.to_bytes(48,'big')+t.to_bytes(56,'big')
        num=t+P if mode<2 and t%2 else t
        exp+=state(num)+state(num//2)
    path=work/'field_half.s'
    subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-fno-stack-protector','-Os',
                    '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',path],check=True)
    init=(ROOT/'proof/client-p384/fixture.S').read_text().split('run_case:\n',1)[0]
    stubs={('libc_start' if k=='__libc_start_main' else k):named[k] for k in GUEST}
    runner=replay.old.build_linked_runner(target,work,clang,lld,stubs,init+path.read_text(),CLIENT)
    outputs={}
    for cpu in ('cortex-a53','max'):
        r=subprocess.run([qemu,'-cpu',cpu,runner],input=data,capture_output=True,timeout=90)
        if r.returncode or r.stderr or r.stdout!=exp:raise ValueError('original ARM64 public half replay '+cpu)
        outputs[cpu]=sha(r.stdout)
    return {'cases_per_cpu':len(rows),'exact_mode_input_sha256':sha(data),'numerator_and_Y_outputs_sha256':outputs,
            'raw_shift_widths':sorted({(t.bit_length()+63)//64 for t in raw}),
            'public_chord_numerators_be48':[t.to_bytes(48,'big').hex() for t in chord],
            'carry_boundary':{'input':hex(R-P),'numerator':hex(R),'Y':hex(R//2)}}


def evidence(work,target,verus,clang,lld,qemu):
    image=target.read_bytes()
    if sha(image)!=CLIENT:raise ValueError('different client ELF')
    parents={}
    for f,h in PINS.items():
        d=(ROOT/f).read_bytes()
        if sha(d)!=h:raise ValueError('different parent '+f)
        row=json.loads(d);parents[Path(f).parent.name]=row
        if row['client_sha256']!=CLIENT:raise ValueError('ELF disagreement')
        for p,dig in row.get('inputs_sha256',row.get('sources_sha256',{})).items():
            if sha((ROOT/p).read_bytes())!=dig:raise ValueError('source differs from parent '+p)
    add=parents['client-p384-point-add'];sub=parents['client-p384-field-sub']
    if add['source_revision']!=REV or sub['source_revision']!=REV or int(add['field_prime'],16)!=P or (str(P)+'int') not in (HERE/'field.rs').read_text():
        raise ValueError('different point or field selected')
    if hex(CALLS['BN_mod_sub_quick']) not in sub['point_call_sites']['ossl_ec_GFp_simple_add']:raise ValueError('different numerator producer')
    closed=add['field_theorems'];theorems={'P384_ODD_FIELD_HALF','LINKED_ADD_CODING_HALF'}
    tree=closed['native_chord_programs']
    if not theorems<=set(closed['closed_theorems']) or set(tree)!={'00','01','10','11'} or any(x['steps'][-1][0]!='half' for x in tree.values()):
        raise ValueError('incorrect HOL specialization')
    sym,rows=check_add.machine(target)
    traces,_,programs=point_algebra.trace_article(rows)
    body=(point_algebra.HERE/'group.ml').read_text()+'\n'+traces+'\nHol_lib.check_axioms ();; print_endline "P384_NATIVE_ADD_TRACES_CLOSED";;\n'
    if programs!=tree or sha(body.encode())!=closed['article_sha256']:raise ValueError('different generated parent HOL article')
    tools={k:Path(shutil.which(str(f))).resolve() for k,f in [('clang',clang),('lld',lld),('qemu',qemu)]}
    tools.update({k:verus.parent/k for k in ('verus','z3','rust_verify','vstd.vir')})
    tools['triton']=Path(triton.__file__).resolve()
    for f in tools['triton'].with_name('triton_library.libs').iterdir():
        if f.is_file():tools[f.name]=f
    tool_hashes={k:sha(f.read_bytes()) for k,f in tools.items()}
    if tool_hashes!=sub['tools_sha256']:raise ValueError('different replay toolchain')
    named=symbols(image,add)
    n,falsified=verus_checks(verus,work)
    cases=native_checks(image);controls=semantic_controls(image)
    arm=work/'arm';arm.mkdir()
    vectors=public_vectors(arm,target,clang,lld,qemu,named)
    full=public_add.run(target,sym,clang,lld,qemu,check_add.HARNESS)
    if full!=add['public_vectors']:raise ValueError('different unmodified end-to-end point output')
    files=['README.md','field.rs','half_native.py','check_half.py','public.c']
    return {'schema':1,'source_revision':REV,'client_sha256':CLIENT,'field_prime_hex':hex(P),
            'parents_sha256':PINS,'tools_sha256':tool_hashes,'linked_symbols':named,
            'selected_caller':{'basic_block_start':hex(native.CALLER),'cleanup_entry':hex(native.END),
                               'original_calls':{k:hex(v) for k,v in CALLS.items()}},
            'parent_HOL':{'article_sha256':closed['article_sha256'],'closed_theorems':sorted(theorems),
                          'chord_program_last_steps':{k:v['steps'][-1] for k,v in tree.items()}},
            'strict_verus_obligations':n,'dual_solver_conditions':cases,'source_controls':falsified,'native_controls':controls,
            'public_vectors':vectors,'pinned_full_point_replay':full,
            'scope':{'native_continuous_with_adequate_capacity':True,'nonnegative_normalized_input':True,
                     'field_input_widths_in_words':list(range(7)),'native_shift_widths_in_words':list(range(8)),
                     'separate_disjoint_or_exact_alias':True,'slow_expansion_requires_abi_preserving_live_words':True,
                     'no_extra_word_for_even_input':True,'linked_bn_add_words_executed':True},
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):sha((HERE/k).read_bytes()) for k in files}}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('client',type=Path)
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    for k in ('clang','lld','qemu'):p.add_argument('--'+k,required=True)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='p384-field-half-') as w:
        answer=evidence(Path(w),args.client.resolve(),args.verus.resolve(),args.clang,args.lld,args.qemu)
    text=json.dumps(answer,sort_keys=True,indent=2)+'\n'
    if args.check:
        if (HERE/'evidence.json').read_text()!=text:raise ValueError('different field half receipt')
        print('matched native P-384 field half receipt')
    else:print(text,end='')
