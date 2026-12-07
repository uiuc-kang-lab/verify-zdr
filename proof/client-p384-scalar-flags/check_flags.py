#!/usr/bin/env python3
"""Check the signed-digit recoder for either bit-count flag and every valid capacity."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import flagged as machine
import native_wnaf
import check_wnaf as parent
import replay
import triton

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PINS={
    'proof/client-p384-wnaf/evidence.json':'51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c',
    'proof/client-p384-point-mul/evidence.json':'70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e',
}
def sha(data):
    return hashlib.sha256(data).hexdigest()

def formal(work,verus):
    (work/'lib.rs').write_text('mod recoding; mod objects;\n')
    shutil.copyfile(ROOT/'proof/client-p384-wnaf/recoding.rs',work/'recoding.rs')
    obj=HERE/'objects.rs'
    src=obj.read_text()
    cases={
        'discard wrapping semantics for zero-top scans':('if top==0 { (64*i)%4294967296 }','if top==0 { 64*i }'),
        'feed the count of all spare limbs back to the caller':('else if top==0 { 0 }','else if top==0 { scan(top,h,capacity) }'),
        'drop high bit from mathematical bit length':('power((length(top,h)-1) as nat)<=s','power(length(top,h))<=s'),
        'claim a strictly shorter flagged digit array':('ensures x==y,nx==ny','ensures x==y,nx<ny'),
    }
    def check(text):
        (work/'objects.rs').write_text(text)
        return subprocess.run([verus,'--num-threads','1','--no-cheating','--rlimit','45','--triggers-mode','silent',
            '--crate-type','lib','lib.rs'],cwd=work,capture_output=True,text=True,timeout=120)
    run=check(src)
    verified=re.search(r'verification results:: (\d+) verified, 0 errors',run.stdout)
    if run.returncode or not verified:raise ValueError(run.stdout+run.stderr)
    rejections={}
    for label,(a,b) in cases.items():
        if src.count(a)!=1:raise ValueError('ambiguous source mutation '+label)
        r=check(src.replace(a,b))
        diag=r.stdout+r.stderr
        if not r.returncode or not re.search(r'error: (assertion failed|postcondition not satisfied|precondition not satisfied)',diag) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',diag) or re.search(r'time.?out|rlimit|resource limit|error\[E',diag,re.I):
            raise ValueError('incorrect source proof accepted or invalid rejection '+label+' '+diag)
        rejections[label]='semantic proof failure'
    return int(verified[1]),rejections

def native_controls(image):
    file=HERE/'flagged.py';src=file.read_text()
    cases={
        'count only active words in branch continuation':('s.a.equal(nxt,c.cap),s.bv(EDGE+4)','s.a.equal(nxt,c.top),s.bv(EDGE+4)','transition',('past_high',)),
        'count spare word after selecting high limb':('x12=c.acc(nxt),x13','x12=c.acc(nxt)+s.bv(64),x13','transition',('past_high',)),
        'move wrap one iteration later':("wrap',x12=0","wrap',x12=64",'transition',('zero',True)),
        'return the final spare-word sum for zero':('x0=0 if zero else','x0=c.acc(c.cap) if zero else','exit_case',(True,)),
        'lower selected top bit':('s.bv(bit+1),result','s.bv(bit),result','transition',('high',)),
    }
    out={}
    for label,(a,b,fn,args) in cases.items():
        if src.count(a)!=1:raise ValueError('ambiguous native mutation '+label)
        ns={'__file__':str(file),'__name__':'mutated_scalar_flags'}
        exec(compile(src.replace(a,b),str(file),'exec'),ns)
        try:ns[fn](image,*args)
        except machine.Counterexample as e:
            if 'witness mismatch' in str(e):out[label]='concrete counterexample'
            elif 'solver status' in str(e):out[label]='satisfiable symbolic negation'
            else:raise
        else:raise ValueError('invalid machine property accepted '+label)
    return out

def source_vectors(records):
    values={0,1,2,3}
    for top in range(1,7):
        for bit in range(64):
            n=64*(top-1)+bit+1
            values.add((1<<(n-1))|((1<<(n-1))-1)//3)
    product_scalars=[]
    for row in records['native']['public_history_cases']:
        product_scalars.extend(int(row[k],16) for k in ('u2','u1'))
    values.update(product_scalars)
    rows=[]
    mask=(1<<64)-1
    for s in sorted(values):
        top=(s.bit_length()+63)//64
        for cap in sorted({top,top+2,128}):
            limbs=[(s>>(64*i))&mask if i<top else (mask^(i*0x1d47ae33000211d5&mask)) for i in range(cap)]
            rows.append((s,top,cap,limbs))
    return rows,product_scalars

def archive(work,target,clang,lld,qemu,product):
    old=replay.old
    image=target.read_bytes()
    syms=old.proof.native.elf._symbol_locations(image)
    entries={'libc_start':old.entries(image)['libc_start']}
    for alias,name in [('count_bits','BN_num_bits'),('recode','bn_compute_wNAF'),('release_array','CRYPTO_free')]:
        (m,)=[v for v in syms if v['symbol']==name]
        addr,size=m['address'],m['size']
        entries[alias]={'symbol':name,'pc':hex(addr),'bytes':size,'sha256':sha(old.proof.native.elf._linked_data(image,addr,size,5))}
    pre=(old.HERE/'adapter_fixture.S').read_text().split('run_case:\n',1)[0]
    runner=old.build_linked_runner(target,work,clang,lld,entries,pre+(HERE/'fixture.S').read_text(),old.proof.CLIENT)
    rows,pub=source_vectors(product)
    inp=bytearray();expected=bytearray()
    for s,t,cap,words in rows:
        n=s.bit_length();w=parent.width(n)
        inp+=struct.pack('<III',t,cap,w)
        for word in words:inp+=struct.pack('<Q',word)
        digits=parent.reference(s,w)
        packet=struct.pack('<IQ',n,len(digits))+bytes(d%256 for d in digits)
        expected+=packet*2
    inp+=struct.pack('<III',0xffffffff,0,0)
    cpus={}
    for cpu in ('cortex-a53','max'):
        p=subprocess.run([qemu,'-cpu',cpu,runner],input=inp,capture_output=True,timeout=60)
        if p.returncode or p.stdout!=expected or p.stderr:
            raise ValueError(f'different flagged/public arrays on {cpu}: exit {p.returncode}, {len(p.stdout)} of {len(expected)} bytes, {p.stderr!r}')
        cpus[cpu]=sha(p.stdout)
    return {'rows_per_cpu':len(rows),'paired_flag_values':[0,4],'bit_length_and_recoder_calls_each_per_cpu':2*len(rows),
            'distinct_public_magnitudes':len(set(s for s,*_ in rows)),'archived_u2_u1_values':len(pub),
            'largest_executed_capacity_limbs':max(c for _,_,c,_ in rows),'input_sha256':sha(inp),'complete_public_output_sha256':cpus}

def run(work,target,verus,clang,lld,qemu):
    sources={}
    for rel,d in PINS.items():
        data=(ROOT/rel).read_bytes()
        if sha(data)!=d:raise ValueError('different parent '+rel)
        sources[rel]=json.loads(data)
    wnaf=sources['proof/client-p384-wnaf/evidence.json']
    point=sources['proof/client-p384-point-mul/evidence.json']
    for rel,d in wnaf['inputs_sha256'].items():
        if sha((ROOT/rel).read_bytes())!=d:raise ValueError('changed signed-digit proof input '+rel)
    older={}
    for rel,d in wnaf['parents_sha256'].items():
        data=(ROOT/rel).read_bytes()
        if sha(data)!=d:raise ValueError('different grandparent '+rel)
        older[rel]=json.loads(data)
    for rel,d in older['proof/client-cose-signature/evidence.json']['inputs_sha256'].items():
        if sha((ROOT/rel).read_bytes())!=d:raise ValueError('different transfer kernel or ELF binding '+rel)
    image=target.read_bytes()
    if sha(image)!=wnaf['client_sha256'] or sha(image)!=point['client_sha256']:raise ValueError('different client')
    symbols={}
    for name in ('BN_num_bits','bn_compute_wNAF','ossl_ec_wNAF_mul'):
        obj=wnaf['linked_symbols'][name]
        addr=int(obj['address'],16)
        if point['routine_sha256'][name]!=obj['sha256'] or sha(replay.old.proof.native.elf._linked_data(image,addr,obj['bytes'],5))!=obj['sha256']:
            raise ValueError('unmatched point/recoder symbol '+name)
        symbols[name]=obj
    rows=point['recoding_rows']
    if [(r['index'],r['scalar'],r['destination']) for r in rows]!=[(0,'u2','lengths[0]'),(1,'u1','lengths[1]')]:
        raise ValueError('different two public scalar slots')
    calls=[(int(r['bit_length_call'],16),'BN_num_bits') for r in rows]
    calls+=[(int(r['recoder_call'],16),'bn_compute_wNAF') for r in rows]
    calls.append((0x3b5888,'BN_num_bits'))
    for pc,name in calls:
        op=struct.unpack('<I',replay.old.proof.native.elf._linked_data(image,pc,4,5))[0]
        disp=((op&0x3ffffff)^0x2000000)-0x2000000
        if op>>26!=0x25 or pc+4*disp!=int(symbols[name]['address'],16):
            raise ValueError('different ARM call at '+hex(pc))
    tool_paths={k:Path(shutil.which(str(p))).resolve() for k,p in [('clang',clang),('lld',lld),('qemu',qemu)]}
    tool_paths.update({k:verus.parent/k for k in ('verus','z3','rust_verify','vstd.vir')})
    tool_paths['triton']=Path(triton.__file__).resolve()
    for so in tool_paths['triton'].with_name('triton_library.libs').iterdir():
        if so.is_file():tool_paths[so.name]=so
    tools={k:sha(p.read_bytes()) for k,p in tool_paths.items()}
    if tools!=wnaf['tools_sha256']:raise ValueError('different compilers, numeric solvers or emulator')
    count,bad=formal(work,verus)
    conditions={
        'entry':{k:machine.entry(image,k) for k in ('empty_capacity','ordinary_zero','flagged_nonempty_storage')},
        'capacity_step':{k:machine.transition(image,k) for k in machine.CASES},
        'first_discarded_u32_wrap':machine.transition(image,'zero',True),
        'flagged_exit':{str(t):machine.exit_case(image,t) for t in (False,True)},
        'leading_limb_intervals':machine.leading_word(image),
        'replayed_ordinary_positive':{str(t):native_wnaf.bit_length(image,t) for t in range(1,7)},
    }
    native_bad=native_controls(image)
    exe=work/'arm';exe.mkdir()
    history=archive(exe,target,clang,lld,qemu,older['proof/client-p384-products/evidence.json'])
    return {'schema':1,'parents_sha256':PINS,'client_sha256':sha(image),'linked_symbols':symbols,'tools_sha256':tools,'original_recoding_rows':rows,'internal_bit_length_call':'0x3b5888',
            'scope':{'top_limbs':[0,6],'capacity_limbs':[0,2147483647],'requires_top_le_capacity':True,
                     'flag_mask':4,'flag_clearance_required':False,'requires_readable_capacity_when_flagged':True,
                     'exports':['objects::native_recoder','objects::flags_agree'],'maximum_signed_digit_bytes':385},
            'strict_joined_verus_obligations':count,'source_controls':bad,'native_obligations_per_solver':conditions,
            'native_controls':native_bad,'public_vectors':history,
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):sha((HERE/k).read_bytes()) for k in ('README.md','flagged.py','objects.rs','check_flags.py','fixture.S')}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('client',type=Path)
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    p.add_argument('--check',action='store_true')
    for name in ('clang','lld','qemu'):p.add_argument('--'+name,required=True)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='client-scalar-flags-') as work:
        d=run(Path(work),a.client.resolve(),a.verus.resolve(),a.clang,a.lld,a.qemu)
    text=json.dumps(d,indent=2,sort_keys=True)+'\n'
    if a.check:
        if text!=(HERE/'evidence.json').read_text():raise ValueError('recorded scalar flags receipt differs')
        print('matched scalar bit-length flags receipt')
    else:print(text,end='')
