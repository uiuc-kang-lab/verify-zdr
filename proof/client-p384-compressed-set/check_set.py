#!/usr/bin/env python3
"""Replay the selected public P-384 compressed-coordinate setter."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import native_set as proof
import replay
import triton
from dispatch import CLIENT,REV
from native_set import HERE,P,B,E

ROOT=HERE.parents[1]
PINS={
 'client-p384-sec1-math':'fa040bc8684eb4604854bf2d90a33d8ac30fde22b801e1a13a99f801b688caa4',
 'client-p384-mont-context':'1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5',
 'client-p384-mont-decode':'5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57',
 'client-p384-field-add':'af9ab7a55642882a393cfdfc10d737dec0f1ac6c9deb4f29e373cdfbd8044912',
 'client-p384-field-sub':'6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc',
 'client-p384-field-shift':'e3e7ec654563077fa07f52b03c8e6d54017bef4750c7a6aa0682f2b73d0c19b3',
 'client-p384-field-half':'e4ae35106a9420a543b05c6f9da1b6939a78976c4fd047bf38079119373cffa8',
}
GUEST=('EC_GROUP_new_by_curve_name','EC_POINT_new','BN_CTX_new','BN_new','BN_bin2bn','BN_bn2binpad','BN_mod_sqrt',
       'EC_POINT_set_compressed_coordinates','EC_POINT_get_affine_coordinates','EC_POINT_is_on_curve','read','write','__libc_start_main')
SYMBOLS=dict(EC_POINT_set_compressed_coordinates='SET',ossl_ec_GFp_simple_set_compressed_coordinates='PRIME_SET',
             EC_POINT_set_affine_coordinates='AFFINE',BN_mod_sqrt='SQRT',BN_cmp='CMP',BN_nnmod='NNMOD',BN_mod_sqr='SQUARE',
             BN_mod_mul='MUL',BN_mod_lshift1_quick='DOUBLE',BN_mod_add_quick='ADD',BN_mod_sub_quick='SUB',
             ossl_ec_GFp_mont_field_decode='DECODE',BN_is_odd='ODD',BN_is_zero='ZERO',BN_is_one='ONE',BN_usub='USUB',
             BN_rshift='RSHIFT',BN_add_word='ADD_WORD',BN_mod_exp='EXP',BN_kronecker='KRON',BN_set_word='SET_WORD')

def sha(x):return hashlib.sha256(x).hexdigest()


def native_checks(im):
    sequence=['new','scratch','reduce','square','cube','double','triple','subtract','decode','constant','opposite','affine']
    cases={
        'dispatch':{str(curve):proof.wrap(im,curve) for curve in (False,True)},
        'normalized_comparison':{f'{i}/{j}/{k}/{rel}':proof.compare(im,i,j,k,rel)
                                 for i in range(7) for j in range(7)
                                 for k,rel in ([(-1,0)]+([(k,r) for k in range(i) for r in (-1,1)] if i==j else []))},
        'set_word':{str((g,f)):proof.set_word(im,g,f) for g,f in ((False,False),(True,False),(True,True))},
        'fixed_exponent_formation':{str(g):proof.exponent(im,g) for g in (False,True)},
        'candidate_paths':{f'{k}/{match}':proof.sqrt_path(im,k,match)
                           for k in ('zero','one','small','wide')
                           for match in ((True,) if k in ('zero','one') else (True,False))},
        'candidate_helper_failures':{f'{k}/{f}':proof.sqrt_path(im,k,True,f)
                                    for k in ('zero','one','small','wide')
                                    for f in (('set_word',) if k in ('zero','one') else ('scratch','reduce','right_shift','increment','exp','square'))},
        'setter_paths':{},'setter_helper_failures':{},
    }
    for local in (False,True):
        for bit in (0,1):
            for kind in ('zero','even','odd','nonresidue','sqrt_error'):
                errors=('symbol_error','symbol_one','symbol_other') if kind=='zero' and bit==1 else (None,)
                for err in errors:
                    cases['setter_paths'][f'{local}/{bit}/{kind}/{err}']=proof.setter(im,bit,kind,local,err)
        for failure in sequence:
            if failure=='new' and not local:continue
            cases['setter_helper_failures'][f'{local}/{failure}']=proof.setter(im,1,'even',local,failure)
    return cases


def native_controls(im):
    src=(HERE/'native_set.py').read_text()
    cases=[
        ('change cubic sign','add_poly(a[1],a[2],-1)','add_poly(a[1],a[2],1)','setter',(0,'even')),
        ('use encoded coefficient','pow(1<<384,-1,P)','1','setter',(1,'odd')),
        ('skip opposite parity correction','expected=s.a.ite((c&1)==bit,c,s.bv(P,384)-c)','expected=c','setter',(1,'even')),
        ('interchange affine coordinates','st.at(AFFINE,0x3d09b8,g,pt,saved,y,ctx)','st.at(AFFINE,0x3d09b8,g,pt,y,saved,ctx)','setter',(1,'odd')),
        ('truncate exponent carry','load(s,eb,6),E)','load(s,eb,6),P//4)','exponent',(False,)),
        ('use candidate instead of candidate squared','st.at(CMP,0x3ae2f8,square,base)','st.at(CMP,0x3ae2f8,out,base)','sqrt_path',('wide',False)),
        ('compare unequal leading limbs as equal','s.a.ite(a_val==b_val,s.bv(0),','s.a.ite(a_val!=b_val,s.bv(0),','compare',(6,6,5,1)),
        ('accept failed affine setter','return finish(ret(\'affine\'))','return finish(1)','setter',(0,'odd',True,'affine')),
    ]
    outcomes={}
    for name,a,b,fn,args in cases:
        if src.count(a)!=1:raise ValueError('ambiguous control '+name)
        ns={'__name__':'changed_setter','__file__':str(HERE/'native_set.py')}
        exec(compile(src.replace(a,b),str(HERE/'native_set.py'),'exec'),ns)
        try:ns[fn](im,*args)
        except proof.Counterexample as e:
            if not any(f in str(e) for f in ('witness mismatch','solver status','wrong native curve polynomial')):raise
            outcomes[name]='rejected native obligation'
        else:raise ValueError('false native claim passed '+name)
    return outcomes


def verus_checks(verus,work):
    src=(HERE/'relation.rs').read_text()
    def run(text):
        (work/'relation.rs').write_text(text)
        p=subprocess.run([verus,'--no-cheating','--num-threads','1','--rlimit','50','--triggers-mode','silent',
                          '--crate-type','lib','relation.rs'],cwd=work,text=True,capture_output=True,timeout=120)
        return p.returncode,p.stdout+p.stderr
    rc,log=run(src);ok=re.search(r'verification results:: (\d+) verified, 0 errors',log)
    if rc or not ok:raise ValueError(log)
    rejected={}
    for name,a,b in [('wrong sign of three X','x*x*x-3*x+b()','x*x*x+3*x+b()'),
                     ('lose requested parity','&& y%2==bit','&& y%2!=bit'),
                     ('remove zero-root guard','&& (c!=0 || bit==0)','&& (c!=0 || bit==1)')]:
        if src.count(a)!=1:raise ValueError('ambiguous source control '+name)
        rc,log=run(src.replace(a,b))
        if not rc or not re.search(r'error: (postcondition not satisfied|assertion failed|precondition not satisfied)',log) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) or re.search('timed out|resource limit|error\\[E',log,re.I):
            raise ValueError('unexpected Verus outcome '+name+' '+log)
        rejected[name]='rejected obligation'
    return int(ok[1]),rejected


def bindings(im,parents):
    elf=replay.old.proof.native.elf
    entries=elf._symbol_locations(im)
    results={}
    for name in sorted(set(GUEST)|set(SYMBOLS)|{'BN_abs_is_word','BN_is_bit_set','BN_CTX_start','BN_CTX_get','BN_CTX_end','bn_expand2','bn_correct_top'}):
        (r,)=[item for item in entries if item['symbol']==name]
        addr=r['address'];n=r['size']
        row={'symbol':name,'pc':hex(addr),'bytes':n,'sha256':sha(elf._linked_data(im,addr,n,5))}
        if name in SYMBOLS and addr!=getattr(proof,SYMBOLS[name]):raise ValueError('unexpected entry '+name)
        for parent in parents.values():
            earlier=parent.get('linked_symbols',{}).get(name)
            if isinstance(earlier,dict) and 'sha256' in earlier and row['sha256']!=earlier['sha256']:
                raise ValueError('cross-article mismatch '+name)
        results[name]=row
    return results


def public_vectors(work,target,clang,lld,qemu,entries):
    spec=importlib.util.spec_from_file_location('compressed_public_keys',HERE.parent/'client-p384/vectors.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    # All five historical signatures/issuers may include the same public key.
    keys={raw for raw,_,_ in module.historical_signatures()}
    historical=set()
    for raw in keys:
        x=int.from_bytes(raw[1:49],'big');y=int.from_bytes(raw[49:],'big')
        if (y*y-x*x*x+3*x-B)%P:raise ValueError('historical curve point')
        historical.add(x)
    ordinary={0,1,2,3,4,5,6,7,8,9,P-1,P-2,P-3,P-4,*historical}
    for k in range(1,6):ordinary.update(((1<<(64*k))-1,1<<(64*k),(1<<(64*k))+1))
    rows=[(0,bit,ctx,x) for x in sorted(ordinary) for bit in (0,1) for ctx in (0,1)]
    # The low-level setter reduces X. The SEC 1 parser is the separate
    # component that enforces canonical X at its byte boundary.
    rows += [(0,bit,1,x) for x in (P,P+1) for bit in (0,1)]
    residues={0,1,2,3,7,15,16,P-1,P-2,*(v*v%P for v in ordinary)}
    rows += [(1,0,1,x) for x in sorted(residues)]
    inp=bytearray();out=bytearray();stats={}
    be=lambda n:n.to_bytes(48,'big')
    for raw,bit,ctx,x in rows:
        inp+=bytes([raw,bit,ctx])+be(P)+be(x)
        xx=x%P
        a=xx if raw else (xx*xx*xx-3*xx+B)%P
        c=pow(a,E,P);valid=c*c%P==a and (raw or c or not bit)
        y=c if raw or c%2==bit else P-c
        if valid:
            record=bytes([1,int(not raw)])+be(0 if raw else xx)+be(y)
        else:record=bytes(98)
        outcome=('sqrt' if raw else 'setter')+('/yes' if valid else '/no')
        stats[outcome]=stats.get(outcome,0)+1
        out+=record
    asm=work/'harness.s'
    subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-fno-stack-protector','-Os','-fno-vectorize','-fno-slp-vectorize','-fno-asynchronous-unwind-tables',
                    '-S',HERE/'public.c','-o',asm],check=True)
    start=(ROOT/'proof/client-p384/fixture.S').read_text().split('run_case:\n',1)[0]
    symbols={('libc_start' if k=='__libc_start_main' else k):entries[k] for k in GUEST}
    runner=replay.old.build_linked_runner(target,work,clang,lld,symbols,start+asm.read_text(),CLIENT)
    outs={}
    for cpu in ('cortex-a53','max'):
        r=subprocess.run([qemu,'-cpu',cpu,runner],input=inp,capture_output=True,timeout=120)
        if r.returncode or r.stderr or r.stdout!=out:raise ValueError(f'{cpu} wrong setter/sqrt return: rc={r.returncode}, bytes={len(r.stdout)}')
        outs[cpu]=sha(r.stdout)
    return dict(rows_per_cpu=len(rows),result_counts=stats,historical_distinct_public_keys=len(keys),
                diagnostic_outside_canonical_domain=[hex(P),hex(P+1)],input_sha256=sha(inp),outputs_sha256=outs,
                historical_source_sha256=sha(module.FIXTURE.read_bytes()))


def evidence(work,target,verus,clang,lld,qemu):
    parents={};pins={}
    for name,h in PINS.items():
        path=HERE.parent/name/'evidence.json';data=path.read_bytes()
        if sha(data)!=h:raise ValueError('wrong predecessor '+name)
        j=json.loads(data)
        if j['client_sha256']!=CLIENT or j.get('source_revision',REV)!=REV:raise ValueError('incompatible client')
        for k,hh in j.get('inputs_sha256',j.get('sources_sha256',{})).items():
            if sha((ROOT/k).read_bytes())!=hh:raise ValueError('parent code input changed '+k)
        parents[name]=j;pins[str(path.relative_to(ROOT))]=h
    math=parents['client-p384-sec1-math']
    linked_hol=['SEC1_CURVE','SEC1_SQRT_GUARD','SEC1_NATIVE_SELECTED_Y','SEC1_EXPAND','SEC1_COMPRESSED_UNIQUE','SEC1_CURVE_HAS_NO_ZERO_Y']
    if not set(linked_hol)<=set(math['hol']['closed']) or (int(math['field_prime_hex'],16),int(math['curve_b_hex'],16),int(math['sqrt_exponent_hex'],16))!=(P,B,E):
        raise ValueError('SEC 1 mathematical interface differs')
    fields=parents['client-p384-mont-context']['group_fields']
    if (fields['a_is_minus3'],fields['a_is_minus3_offset'],fields['b_offset'],int(fields['b_montgomery_hex'],16))!=(1,112,104,B*(1<<384)%P):
        raise ValueError('incorrect named group properties')
    im=target.read_bytes()
    if sha(im)!=CLIENT or not all((str(k)+'int') in (HERE/'relation.rs').read_text() for k in (P,B)):raise ValueError('different client or curve')
    paths={k:Path(shutil.which(str(v))).resolve() for k,v in [('clang',clang),('lld',lld),('qemu',qemu)]}
    paths.update({k:verus.parent/k for k in ('verus','z3','rust_verify','vstd.vir')})
    paths['triton']=Path(triton.__file__).resolve()
    for p in paths['triton'].with_name('triton_library.libs').iterdir():
        if p.is_file():paths[p.name]=p
    tools={k:sha(v.read_bytes()) for k,v in paths.items()}
    if tools!=parents['client-p384-field-half']['tools_sha256']:raise ValueError('different pinned toolchain')
    syms=bindings(im,parents)
    n,verus_controls=verus_checks(verus,work)
    classes=native_checks(im)
    controls=native_controls(im)
    arm=work/'arm';arm.mkdir()
    public=public_vectors(arm,target,clang,lld,qemu,syms)
    own=('README.md','check_set.py','native_set.py','relation.rs','public.c')
    return {'schema':1,'source_revision':REV,'client_sha256':CLIENT,'parents_sha256':pins,'tools_sha256':tools,'linked_symbols':syms,
            'field_interface':{'prime':hex(P),'a_mod_p':hex(P-3),'b':hex(B),'rhs_coefficients_low_to_high':[hex(k) for k in proof.RHS],
                               'root_exponent':hex(E),'candidate':'(RHS^((p+1)/4)) mod p',
                               'numerical_admission':'candidate^2 mod p == RHS and (candidate != 0 or bit == 0)',
                               'returned_y':'candidate if candidate mod 2 == bit else p - candidate',
                               'affine_call':'0x3d09b4','rhs_sqrt_call':'0x3d0974','root_mod_exp_call':'0x3ae2cc',
                               'root_verification_square':'0x3ae2e4','root_verification_compare':'0x3ae2f4'},
            'matched_sec1_theorems':linked_hol,'sec1_hol_article_sha256':math['hol']['article_sha256'],
            'dual_solver_conditions':classes,'strict_verus_obligations':n,'native_controls':controls,'source_controls':verus_controls,
            'public_vectors':public,'scope':{'canonical_x':True,'parity_bits':[0,1],'caller_supplied_or_separately_allocated_context':True,
            'candidate_soundness_independent_of_exponent':True,'native_operand_square_check':True,'fixed_exponent_all_six_limbs':True,
            'ordinary_field_power_is_conditional':True,'ordinary_field_mul_square_and_remainder_are_conditional':True,
            'successful_affine_postcondition_is_separate':True,'proves_canonical_x_filter_at_setter':False},
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):sha((HERE/k).read_bytes()) for k in own}}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('client',type=Path);p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    for name in ('clang','lld','qemu'):p.add_argument('--'+name,required=True)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='p384-compressed-set-') as d:
        result=evidence(Path(d),args.client.resolve(),args.verus.resolve(),args.clang,args.lld,args.qemu)
    output=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check:
        if output!=(HERE/'evidence.json').read_text():raise ValueError('different compressed setter evidence')
        print('matched compressed setter evidence')
    else:print(output,end='')
