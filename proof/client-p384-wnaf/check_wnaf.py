#!/usr/bin/env python3
"""Verify the successful, nonnegative P-384 signed-digit recoding on the pinned client."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import native_wnaf as native
import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENTS={
    'proof/client-cose-signature/evidence.json':'9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
    'proof/client-p384-products/evidence.json':'00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
}
def sha(b): return hashlib.sha256(b).hexdigest()

def source(verus,work):
    article=(HERE/'recoding.rs').read_text()
    path=work/'recoding.rs'
    cmd=[verus,'--num-threads','1','--rlimit','45','--no-cheating','--triggers-mode','silent','--crate-type','lib',path]
    def check(txt):
        path.write_text(txt)
        return subprocess.run(cmd,cwd=work,text=True,capture_output=True,timeout=120)
    pos=check(article)
    match=re.search(r'verification results:: (\d+) verified, 0 errors',pos.stdout)
    if pos.returncode or not match:raise ValueError(pos.stdout+pos.stderr)
    cases={
        'wrong signed expansion radix':('a[0]+2*value(a.drop_first())','a[0]+3*value(a.drop_first())'),
        'one fewer allocated digit':('1<=reported<=n+1','1<=reported<=n'),
        'positive top-window digit lost':('else if near { v-b }','else if near { 0 }'),
        'wrong emitted count':('reported==i+bytes.len()','reported+1==i+bytes.len()'),
    }
    rejected={}
    for name,(old,new) in cases.items():
        if article.count(old)!=1:raise ValueError('ambiguity in '+name)
        r=check(article.replace(old,new))
        diag=r.stdout+r.stderr
        if not r.returncode or not re.search(r'error: (assertion failed|postcondition not satisfied|precondition not satisfied)',diag) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',diag) or re.search(r'rlimit|time.?out|resource limit|error\[E',diag,re.I):
            raise ValueError('expected semantic rejection '+name+' '+diag)
        rejected[name]='proof obligation rejected'
    return int(match[1]),rejected

def machine_controls(image):
    path=HERE/'native_wnaf.py'
    text=path.read_text()
    cases={
        'substitute previous bit ordinal':("x0=cut.bn,x1=nxt","x0=cut.bn,x1=nxt-s.bv(1)",'transition',(4,'odd_high_far')),
        'truncate signed digit to unsigned':("s.a.sx(56,cut.writes[0][2])","s.a.zx(56,cut.writes[0][2])",'transition',(4,'odd_high_far')),
        'narrow slice of possible windows':("x26=low&s.bv(K-1)","x26=low&s.bv(B-1)",'entry',(3,False)),
        'misreport completed digit count':("cell(s,cut.lenp,8),i)","cell(s,cut.lenp,8),i+s.bv(1))",'transition',(4,'zero_finish')),
        'wrong high limb bit':("index&s.bv(63)","index&s.bv(31)",'bit_helper',(2,True)),
    }
    out={}
    for name,(old,new,fn,args) in cases.items():
        if text.count(old)!=1:raise ValueError('ambiguous native mutation')
        ns={'__file__':str(path),'__name__':'altered_wnaf'}
        exec(compile(text.replace(old,new),str(path),'exec'),ns)
        try:ns[fn](image,*args)
        except native.Counterexample as e:
            if 'witness mismatch' in str(e):out[name]='concrete public witness'
            elif 'solver status' in str(e):out[name]='satisfiable symbolic negation'
            else:raise
        else:raise ValueError('invalid native claim accepted '+name)
    return out

def width(n):
    return 1 if n<20 else 2 if n<70 else 3 if n<300 else 4

def reference(s,w):
    if s==0:return [0]
    n=s.bit_length(); v=s%(2<<w); result=[]
    while v or len(result)+w+1<n:
        j=len(result); d=0
        if v&1:
            d=v
            if v>=1<<w:
                d-=1<<(w if j+w+1>=n else w+1)
        result.append(d)
        v=(v-d)//2+((s>>(j+w+1))&1)*(1<<w)
    if sum(d*(1<<i) for i,d in enumerate(result))!=s:raise ValueError('wrong integer expansion')
    return result

def vector_pairs(records):
    pairs={(s,w) for w in range(1,5) for s in range(65)}
    for k in (1,19,20,63,64,65,69,70,127,128,191,255,299,300,383,384):
        for s in ((1<<(k-1)),(1<<k)-1):
            pairs.add((s,width(s.bit_length())))
    history=[]
    for row in records['native']['public_history_cases']:
        for key in ('u2','u1'):
            s=int(row[key],16)
            pair=(s,width(s.bit_length()))
            pairs.add(pair)
            history.append(pair)
    return sorted(pairs),history

def archive(work,target,clang,lld,qemu,records):
    old=replay.old
    data=target.read_bytes()
    syms=old.proof.native.elf._symbol_locations(data)
    entries={'libc_start':old.entries(data)['libc_start']}
    for alias,name in [('scalar_import','BN_bin2bn'),('signed_digits','bn_compute_wNAF'),('release_array','CRYPTO_free'),('release_scalar','BN_free')]:
        (symbol,)=[r for r in syms if r['symbol']==name]
        pc,n=symbol['address'],symbol['size']
        entries[alias]={'symbol':name,'pc':hex(pc),'bytes':n,'sha256':sha(old.proof.native.elf._linked_data(data,pc,n,5))}
    prefix=(old.HERE/'adapter_fixture.S').read_text().split('run_case:\n',1)[0]
    runner=old.build_linked_runner(target,work,clang,lld,entries,prefix+(HERE/'archive.S').read_text(),old.proof.CLIENT)
    pairs,history=vector_pairs(records)
    payload=b''.join(struct.pack('<I',w)+s.to_bytes(48,'big') for s,w in pairs)+bytes(4)
    expected=b''
    for s,w in pairs:
        ds=reference(s,w)
        expected+=struct.pack('<Q',len(ds))+bytes(d%256 for d in ds)
    cpu_digests={}
    for cpu in ('cortex-a53','max'):
        r=subprocess.run([qemu,'-cpu',cpu,runner],input=payload,capture_output=True,timeout=40)
        if r.returncode or r.stderr or r.stdout!=expected:
            raise ValueError(f'{cpu} recoding vectors differ: exit={r.returncode}, output_length={len(r.stdout)}, expected={len(expected)}, {r.stderr!r}')
        cpu_digests[cpu]=sha(r.stdout)
    return {'elf_entries':entries,'cases_per_cpu':len(pairs),'public_scalar_pairs':len(history)//2,'input_sha256':sha(payload),
            'complete_count_and_signed_digit_arrays':cpu_digests,
            'public_scalar_lengths':[[len(reference(*p)) for p in history[j:j+2]] for j in range(0,len(history),2)]}

def run(work,target,v,clang,lld,qemu):
    import triton
    import shutil
    records={}
    for p,h in PARENTS.items():
        data=(ROOT/p).read_bytes()
        if sha(data)!=h:raise ValueError('different parent '+p)
        records[p]=json.loads(data)
    cose=records['proof/client-cose-signature/evidence.json']
    products=records['proof/client-p384-products/evidence.json']
    tools={}
    for k,p in [('triton',triton.__file__),('clang',clang),('lld',lld),('qemu',qemu),('verus',v),('z3',v.parent/'z3'),('rust_verify',v.parent/'rust_verify'),('vstd.vir',v.parent/'vstd.vir')]:
        tools[k]=sha(Path(shutil.which(str(p))).read_bytes()) if k!='vstd.vir' and k!='triton' else sha(Path(p).read_bytes())
    for p in Path(triton.__file__).resolve().with_name('triton_library.libs').iterdir():
        if p.is_file():tools[p.name]=sha(p.read_bytes())
    if any(cose['tools_sha256'][k]!=h for k,h in tools.items()):raise ValueError('different proof or execution toolchain')
    for rel,h in cose['inputs_sha256'].items():
        if sha((ROOT/rel).read_bytes())!=h:raise ValueError('parent kernel or replay input changed '+rel)
    image=target.read_bytes()
    if sha(image)!=replay.old.proof.CLIENT or sha(image)!=products['client_sha256']:raise ValueError('wrong client image')
    strict,neg=source(v,work)
    native_counts={
        'ordinary_caller_window':{str(w):native.caller_width(image,lo,hi,w) for lo,hi,w in native.WINDOWS},
        'entry':{f'{w}/{int(z)}':native.entry(image,w,z) for w in range(1,5) for z in (False,True)},
        'transition':{f'{w}/{c}':native.transition(image,w,c) for w in range(1,5) for c in native.CASES},
        'original_bit_access':{f'{j}/{int(live)}':native.bit_helper(image,j,live) for j in range(7) for live in (False,True) if not (j==6 and live)},
        'original_public_bit_length':{str(j):native.bit_length(image,j) for j in range(1,7)},
    }
    native_neg=machine_controls(image)
    exe=work/'arm';exe.mkdir()
    fixture=archive(exe,target,clang,lld,qemu,products)
    elf=replay.old.proof.native.elf
    linked={}
    syms=elf._symbol_locations(image)
    for name in ('bn_compute_wNAF','BN_num_bits','BN_is_bit_set','BN_is_zero','BN_is_negative','ossl_ec_wNAF_mul'):
        (sym,)=[r for r in syms if r['symbol']==name]
        pc,n=sym['address'],sym['size']
        linked[name]={'address':hex(pc),'bytes':n,'sha256':sha(elf._linked_data(image,pc,n,5))}
    return {'linked_symbols':linked,
            'ordinary_caller_windows':[{'minimum_bits':lo,'maximum_bits':hi,'width':w,'odd_table_entries':1<<(w-1)} for lo,hi,w in native.WINDOWS],
            'exported_theorem':{'name':'recoding::native_return','maximum_scalar_bits':384,'maximum_emitted_bytes':385,
                'ordinary_bit_length_object_premise':'BN_FLG_CONSTTIME clear on a normalized nonnegative BIGNUM',
                'primary_call':'0x3c9298','bit_length_return':'0x3c921c'},
            'schema':1,'parents_sha256':PARENTS,'client_sha256':sha(image),'strict_verus_obligations':strict,'source_controls':neg,
            'dual_solver_conditions':native_counts,'native_controls':native_neg,'public_vectors':fixture,'tools_sha256':tools,
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):sha((HERE/k).read_bytes()) for k in ('README.md','native_wnaf.py','recoding.rs','check_wnaf.py','archive.S')}}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client',type=Path)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    for name in ('clang','lld','qemu'):parser.add_argument('--'+name,required=True)
    a=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='client-p384-recoding-') as temp:
        result=run(Path(temp),a.client.resolve(),a.verus.resolve(),a.clang,a.lld,a.qemu)
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if a.check:
        if text!=(HERE/'evidence.json').read_text():raise ValueError('replayed receipt differs')
        print('matched public signed-digit receipt')
    else:print(text,end='')
