"""Prove unsigned 48-byte BN_bin2bn imports in the frozen AArch64 verifier."""
import argparse
import hashlib
import json
import os
import tomllib
from pathlib import Path
import struct
import subprocess
import sys

from machine import Machine, disassemble
from native import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PRIOR=HERE.parent/'client-p384'
sys.path.insert(0,str(PRIOR))
from dispatch import CLIENT, REV, integration, selected, static_bindings
from equation import equation
from scalars import routines


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def linked(data):
    records,_=integration.native.elf.machine.symbols(data)
    targets={}
    source={}
    for symbol in ['BN_bin2bn','bin2bn','CRYPTO_zalloc','bn_expand2','BN_CTX_get','BN_zero_ex','ECDSA_SIG_set0',
                   'ossl_ecdsa_simple_verify_sig','BigNum10from_slice','p384_signature10components','from_private_components']:
        rows=[r for r in records if r['symbol']==symbol] or [r for r in records if symbol in r['symbol']]
        if len(rows)!=1:raise ValueError("ambiguous symbol "+symbol)
        row=rows[0];start=row['address']
        source[symbol]=(start,integration.native.elf._linked_data(data,start,row['size'],5))
        targets[start]=symbol
    return source,targets


def cleared_returns(src):
    # Over-approximate every conditional branch and follow all direct branches.
    # A non-null return must carry the pointer cleared by the linked BN_zero_ex.
    code=disassemble(*src['BN_CTX_get'])
    start=src['BN_CTX_get'][0]
    pending=[(start,'unknown',False)]
    seen=set();returns=set()
    while pending:
        state=pending.pop()
        if state in seen:continue
        seen.add(state)
        pc,x0,clear19=state
        op,args=code[pc]
        if op=='ret':
            tag=('cleared' if clear19 else 'unknown') if x0=='x19' else x0
            if tag not in ('zero','cleared'):raise ValueError('unqualified context return')
            returns.add((pc,tag));continue
        if op=='bl':
            if pc+int(args[0][1:])==src['BN_zero_ex'][0]:
                if x0!='x19':raise ValueError('unexpected clearing target')
                clear19=True
            x0='unknown'
        elif op=='b' or op.startswith('b.') or op in ('tbz','tbnz','cbz','cbnz'):
            target=pc+int(args[-1][1:])
            pending.append((target,x0,clear19))
            if op=='b':continue
        elif op in ('str','stp','cmp'):
            if clear19 and op in ('str','stp') and pc not in (0x3a32b4,0x3a32b8):
                raise ValueError('unexpected post-clear memory write')
        else:
            if op not in ('ldr','ldp','add','and','mov','cmp','adrp','umaddl','csel'):
                raise ValueError('unsupported context instruction '+op)
            dest=[r.replace('w','x') for r in (args[:2] if op=='ldp' else args[:1])]
            if 'x19' in dest:
                if x0=='x19':x0='cleared' if clear19 else 'unknown'
                clear19=False
            if 'x0' in dest:
                x0=('zero' if args[1]=='xzr' else 'x19' if args[1]=='x19' else 'unknown') if op=='mov' else 'unknown'
        pending.append((pc+4,x0,clear19))
    if {tag for _,tag in returns}!={'cleared','zero'}:raise ValueError('missing context outcome')
    return sorted((hex(pc),tag) for pc,tag in returns)


def verify_calls(data,src,targets):
    # Link the actual two (pointer,length) inputs returned by components to
    # the scalar wrapper, and replay the frozen symbolic digest-caller proof.
    code={}
    for name in ('BN_CTX_get','BN_zero_ex','ECDSA_SIG_set0','p384_signature10components','BigNum10from_slice','from_private_components','ossl_ecdsa_simple_verify_sig'):
        code.update(disassemble(*src[name]))
    code.update(disassemble(0x38f3ec,integration.native.elf._linked_data(data,0x38f3ec,0x420,5)))
    def instr(addr,op,args):
        if code[addr]!=(op,args):raise ValueError(f"changed caller at {addr:#x}: {code[addr]}")
    def bl(addr,dest):
        instr(addr,'bl',['#'+str(src[dest][0]-addr)])
    bl(0x38f424,'p384_signature10components')
    for addr,op,args in [
        (0x38f40c,'mov',['x0','x4']),(0x38f414,'mov',['x8','sp']),(0x38f418,'mov',['x1','x5']),
        (0x3cb9cc,'mov',['x24','x0']),(0x3cbbe4,'mov',['x0','x28']),(0x3cbbe8,'mov',['w1','w27']),
        (0x3cbbec,'mov',['x2','x24']),(0x3a32b4,'str',['w8','[x19, #20]']),(0x3a32b8,'str',['w9','[x20, #48]']),
        (0x51f008,'cmp',['x1','#96']),(0x51f00c,'b.ne',['#28']),(0x51f010,'mov',['w9','#48']),
        (0x51f014,'add',['x10','x0','#48']),(0x51f018,'str',['x0','[x8]']),
        (0x51f01c,'stp',['x9','x10','[x8, #8]']),(0x51f020,'str',['x9','[x8, #24]']),
        (0x51f024,'ret',[]),(0x38f428,'ldr',['x26','[sp]']),
        (0x38f430,'ldp',['x27','x24','[sp, #8]']),(0x38f438,'ldr',['x25','[sp, #24]']),
        (0x38f69c,'mov',['x0','x26']),(0x38f6a0,'mov',['x1','x27']),
        (0x38f6dc,'mov',['x0','x24']),(0x38f6e0,'mov',['x1','x25']),
        (0x38f718,'mov',['x0','x26']),(0x38f71c,'mov',['x1','x24']),
        (0x3910bc,'mov',['x21','x1']),(0x3910c0,'mov',['x20','x0']),
        (0x3910cc,'lsr',['x8','x21','#31']),(0x3910d0,'cbnz',['x8','#212']),
        (0x3910d4,'mov',['x0','x20']),(0x3910d8,'mov',['w1','w21']),
        (0x3910dc,'mov',['x2','xzr']),
        (0x3a3298,'mov',['x0','x19']),(0x3a32a8,'mov',['x0','x19']),
        (0x3a76ec,'str',['wzr','[x0, #16]']),(0x3a76f0,'str',['wzr','[x0, #8]']),
        (0x3a76f4,'ret',[])]:
        instr(addr,op,args)
    bl(0x38f6a4,'BigNum10from_slice');bl(0x38f6e4,'BigNum10from_slice')
    bl(0x38f720,'from_private_components');bl(0x3910e0,'BN_bin2bn')
    bl(0x3cbbf0,'BN_bin2bn');bl(0x3a329c,'BN_zero_ex')
    bl(0x3cb9c8,'BN_CTX_get');bl(0x3912dc,'ECDSA_SIG_set0')
    for addr,op,args in [
        (0x3912bc,'mov',['x22','x1']),(0x3912c0,'mov',['x21','x0']),
        (0x3912d0,'mov',['x1','x21']),(0x3912d4,'mov',['x2','x22']),
        (0x3bee94,'mov',['x8','x0']),(0x3beeb0,'mov',['x19','x2']),
        (0x3beebc,'mov',['x20','x1']),(0x3beec0,'mov',['x21','x8']),
        (0x3beed4,'stp',['x20','x19','[x21]']),
        (0x38f6a8,'ldp',['x27','x26','[sp]']),(0x38f6e8,'ldp',['x25','x24','[sp]']),
        (0x3910e4,'cbz',['x0','#16']),(0x3910e8,'mov',['x20','x0']),
        (0x3910ec,'mov',['x22','#-1']),(0x3910f0,'b',['#48']),
        (0x391120,'stp',['x22','x20','[x19]'])]:
        instr(addr,op,args)
    # Follow the normal successful branches over all intervening helper calls.
    # Fail closed on an unknown writer of a saved slice operand.
    def preserves(start,stop,taken,protected):
        pc=start
        while pc<stop:
            op,operands=code[pc]
            if op.startswith('b.') or op in ('tbz','tbnz','cbz','cbnz'):
                pc+=int(operands[-1][1:]) if pc in taken else 4
                continue
            if op=='b':pc+=int(operands[0][1:]);continue
            if op not in ('bl','cmn','cmp','str','stp','stur'):
                if op not in ('ldur','ldr','ldrb','ldp','add','sub','adrp','mov'):raise ValueError(f'unrecognised caller writer {pc:#x} {op} {operands}')
                dest=operands[:2] if op=='ldp' else operands[:1]
                if any(reg.replace('w','x') in protected for reg in dest):raise ValueError('lost a scalar slice')
            pc+=4
        if pc!=stop:raise ValueError('missed scalar success path')
    preserves(0x38f43c,0x38f69c,{0x38f44c,0x38f490,0x38f4ec,0x38f540,0x38f570,0x38f630,0x38f668},
              {'x24','x25','x26','x27'})
    preserves(0x38f6ac,0x38f6dc,{0x38f6b0},{'x24','x25','x26'})
    preserves(0x38f6ec,0x38f718,{0x38f6f0},{'x24','x26'})
    return equation(routines(data))


def solve(z3,query,expected):
    run=subprocess.run([z3,'-in'],input="(set-logic QF_BV)\n"+query,text=True,capture_output=True,timeout=100,check=True)
    outcomes=run.stdout.strip().splitlines()
    if outcomes!=expected:raise ValueError(f"unexpected solver outcomes {outcomes[:5]}: {run.stderr}")


def partition(solver):
    declarations=[f"(declare-const b{i} (_ BitVec 8))" for i in range(48)]
    cases=[]
    for k in range(49):
        terms=[f"(= b{i} #x00)" for i in range(k)]
        if k<48:terms.append(f"(distinct b{k} #x00)")
        cases.append("(and "+" ".join(terms)+")")
    query="\n".join(declarations)+"\n(assert (not (or "+" ".join(cases)+")))\n(check-sat)"
    solve(solver,query,["unsat"])


def program(src):
    result={}
    for name in ("BN_bin2bn","bin2bn"):result.update(disassemble(*src[name]))
    return result


def universal(solver,src,targets):
    ops=program(src);partition(solver)
    counts={}
    visited=set()
    for mode in ('new','grow','reuse'):
        queries=[]
        for k in range(49):
            machine=Machine(ops,targets,k,mode)
            queries.append(machine.run())
            visited.update(machine.visited)
        solve(solver,"\n".join(queries),["sat","unsat"]*49)
        counts[mode]=len(queries)
    return counts,len(visited)


def controls(solver,src,targets):
    # These are mutations of the mathematical checker's input words only.
    # Check that the altered code admits an actual counterexample to a proof
    # obligation (or addresses the wrong region). Never run a modified image.
    cases=[
        ('low_and_high_input_bytes_interchanged',0x3a6ad0,0xb3701deb,0),
        ('most_significant_byte_shifted_by_48',0x3a6bf0,0xaa0dc16b,0),
        ('write_sign_from_limb_count',0x3a6a70,0xb9001274,3),
        ('write_too_large_normalized_top',0x3a6c2c,0xb9000a79,2),
        ('zero_case_keeps_prior_top',0x3a6c3c,0xd503201f,48),
    ]
    outcomes={}
    for name,pc,word,k in cases:
        base,binary=src['bin2bn'];altered=bytearray(binary)
        struct.pack_into('<I',altered,pc-base,word)
        copy={**src,'bin2bn':(base,bytes(altered))}
        q=Machine(program(copy),targets,k,'reuse').run()
        solve(solver,q,['sat','sat'])
        outcomes[name]='sat'
    return outcomes


def verify(args):
    if sha(PRIOR/'scalar-evidence.json')!='5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998':
        raise ValueError("changed scalar-callback receipt")
    data,_,dispatch=selected(args.elf)
    static_bindings(data,dispatch)
    src,targets=linked(data)
    callback=verify_calls(data,src,targets)
    groups,instructions=universal(args.solver,src,targets)
    failures=controls(args.solver,src,targets)
    returns=cleared_returns(src)
    native=replay(args.elf,data,src,args,ROOT,CLIENT)
    base=Path(os.environ.get('CARGO_HOME',ROOT/'.tools/cargo'))/'registry/src'
    lock=tomllib.loads((ROOT/'tee/Cargo.lock').read_text())['package']
    version,=[p['version'] for p in lock if p['name']=='openssl-src']
    ssl,=base.glob(f'*/openssl-src-{version}/openssl/crypto/bn')
    if 'return bin2bn(s, len, ret, BIG, UNSIGNED);' not in (ssl/'bn_lib.c').read_text() or 'BN_zero(ret);' not in (ssl/'bn_ctx.c').read_text():
        raise ValueError('changed packaged OpenSSL source')

    files=[Path(__file__),HERE/'machine.py',HERE/'native.py',HERE/'fixture.c',PRIOR/'fixture.S',
           ROOT/'experiments/static-sha256/check_integration.py',ROOT/'experiments/static-sha256/check_primitive_vectors.py',PRIOR/'scalar-evidence.json',PRIOR/'evidence.json',PRIOR/'scalars.py',
           PRIOR/'equation.py',PRIOR/'dispatch.py',ROOT/'experiments/arm64-client/profiles.json',
           ROOT/'tee/boundary/src/p384_signature.rs',ROOT/'tee/nitro/src/verify.rs',ROOT/'tee/Cargo.lock']
    return {'schema':1,'client_sha256':CLIENT,'source_revision':REV,'solver_sha256':sha(args.solver),
            'native_vectors':native,'context_return_sites_and_origins':returns,
            'openssl_src_crate':version,'openssl_source_sha256':{f:sha(ssl/f) for f in ['bn_lib.c','bn_ctx.c']},

            'native_functions':{name:{'address':hex(pc),'bytes':len(code),'sha256':hashlib.sha256(code).hexdigest()} for name,(pc,code) in src.items()},
            'digest_import_call':'0x3cbbf0','signature_import_calls':['0x38f6a4','0x38f6e4'],'rust_import_call':'0x3910e0',
            'callback_paths':callback,'leading_zero_partition_unsat':True,'satisfiable_domains_with_unsat_negated_conclusions':groups,
            'successful_import_instruction_addresses_visited':instructions,'semantic_controls':failures,
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files}}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    p.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld');p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(verify(p.parse_args()),indent=2,sort_keys=True))
