"""Check fixed frame widths and normal response-read control flow in the pinned ARM64 ELF pair."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, __version__ as capstone_version

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BUILD=HERE.parent/'padded-arm64'
SITES=HERE.parent/'native-client-record-sites'
sys.path.insert(0,str(SITES))
from sites import code

def sha(data):
    return hashlib.sha256(data).hexdigest()

def need(condition,msg):
    if not condition: raise ValueError(msg)

class Elf:
    def __init__(self,path,identity):
        self.data=path.read_bytes()
        need(sha(self.data)==identity['sha256'] and len(self.data)==identity['bytes'],str(path))
        need(self.data[:6]==b'\x7fELF\x02\x01' and int.from_bytes(self.data[18:20],'little')==183,'AArch64 ELF64')
        self.symbols={}
        for line in subprocess.check_output(['nm','-S','-C',path],text=True).splitlines():
            parts=line.split(maxsplit=3)
            if len(parts)==4 and parts[2].lower()=='t':
                self.symbols[int(parts[0],16)]=(parts[3],int(parts[1],16))
        self.dis=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)

    def function(self,name):
        starts=[k for k,(n,_) in self.symbols.items() if n==name]
        need(len(starts)==1,name)
        start=starts[0]
        size=self.symbols[start][1]
        ins={i.address:(i.mnemonic,i.op_str) for i in self.dis.disasm(code(self.data,start,size),start)}
        need(len(ins)*4==size,'incomplete function '+name)
        return start,ins

    def call(self,ins,pc,fragment):
        op,args=ins[pc]
        need(op=='bl','expected direct call at '+hex(pc))
        dst=int(args[1:],16)
        need(fragment in self.symbols[dst][0],'different call target at '+hex(pc))
        return dst

def seq(ins,start,expected):
    for i,text in enumerate(expected):
        op,args=ins[start+4*i]
        need((op+' '+args).strip()==text,f'instruction {start+4*i:#x}: {op} {args} vs {text}')

def number(ins,pc,pattern):
    op,args=ins[pc]
    m=re.fullmatch(pattern,op+' '+args)
    need(m is not None,f'unexpected instruction {pc:#x}: {op} {args}')
    return int(m[1],0)

def imm(n,bits):
    return f'(_ bv{n % (1<<bits)} {bits})'

def solve(solver,query):
    r=subprocess.run([solver,'-in','-smt2'],input=query+'\n(check-sat)\n',text=True,capture_output=True,timeout=30)
    need(r.returncode==0 and r.stdout.strip()=='unsat','semantic counterexample: '+r.stdout.strip())

def guards(elf,role,solver,mutation=None):
    name='confined_boundary::operations::send::<confined_tee::noise::Primitives>'
    base,ins=elf.function(name)
    # Both functions use these entry registers for cap, scratch and wire lengths.
    at=base+0x6c
    seq(ins,base+0x20,['ldr x20, [x29, #0x60]','mov x19, x7','mov x21, x6','mov x22, x5','mov x24, x4',
                        'mov x25, x3','mov w26, w2','mov x27, x1','mov x23, x0'])
    if mutation=='wire_width': ins[at+36]=('add','x9, x8, #0x13')
    bias=number(ins,at,r'mov w8, #(-?0x[0-9a-f]+)')
    seq(ins,at+4,['add w8, w26, w8'])
    cmn=number(ins,at+8,r'cmn w8, #(0x[0-9a-f]+), lsl #12')<<12
    reject=number(ins,at+12,r'b.lo #(0x[0-9a-f]+)')
    seq(ins,at+16,['ldrb w8, [x27]','cmp w8, #0'])
    fixed=number(ins,at+24,r'mov w8, #(0x[0-9a-f]+)')
    seq(ins,at+28,['cinc x8, x8, ne','add x8, x8, w26, uxtw'])
    overhead=number(ins,at+36,r'add x9, x8, #(0x[0-9a-f]+)')
    seq(ins,at+40,['cmp x20, x9','ccmp x21, x8, #0, eq',f'b.ne #{reject:#x}'])
    seq(ins,reject,['mov w0, wzr'])
    elf.call(ins,at+68,'confined_boundary::operations::accepts')
    elf.call(ins,at+100,'confined_boundary::operations::pack')
    # On ordinary valid channel state, the call receives scratch and writes
    # after the 4-byte wire prefix. The return length survives the scratch wipe.
    seal=at+172
    seq(ins,seal-44,['sub x8, x20, #4','add x0, x23, #0x80','add x3, x29, #0x1f','add x7, x19, #4',
                     'mov x1, x23','mov x2, xzr','mov x4, xzr','mov x5, x22','mov x6, x21'])
    tag=number(ins,seal-8,r'add x24, x21, #(0x[0-9a-f]+)')
    seq(ins,seal-4,['str x8, [sp]'])
    elf.call(ins,seal,'noise_nk::Primitives>::seal')
    seq(ins,seal+4,['mov x23, x0','mov x0, x22','mov w1, wzr','mov x2, x21'])
    elf.call(ins,seal+20,'memset')
    seq(ins,seal+24,['cmp x23, x24'])
    fail=number(ins,seal+28,r'b.ne #(0x[0-9a-f]+)')
    seq(ins,fail,['mov x0, x19','mov w1, wzr','mov x2, x20'])
    elf.call(ins,fail+12,'memset')
    need(fail+16==reject,'wrong-length return must reject')
    # Translate the actual bitvector operations. CMN sets C iff the unsigned
    # addition carries. CCMP supplies NZCV=0 (Z=0) if the wire length mismatches.
    prefix=f"""(set-logic QF_BV)
(declare-const cap (_ BitVec 32))(declare-const role (_ BitVec 8))
(declare-const scratch (_ BitVec 64))(declare-const wire (_ BitVec 64))
(define-fun response () Bool (distinct role #x00))
(define-fun p () (_ BitVec 64) (bvadd ((_ zero_extend 32) cap) (ite response {imm(fixed+1,64)} {imm(fixed,64)})))
(define-fun normal () Bool (and (bvuge (bvadd cap {imm(bias,32)}) {imm(-cmn,32)})
 (= scratch p) (= wire (bvadd p {imm(overhead,64)}))))
(define-fun spec () Bool (and (bvuge cap {imm(1,32)}) (bvule cap {imm(61440,32)})
 (= scratch (bvadd ((_ zero_extend 32) cap) (ite response {imm(14,64)} {imm(13,64)})))
 (= wire (bvadd scratch {imm(20,64)}))))
(define-fun n () (_ BitVec 64) (bvadd scratch {imm(tag,64)}))
"""
    solve(solver,prefix+'(assert (distinct normal spec))')
    regs={'x24':'n','xzr':imm(0,64)}
    stored={}
    pc=seal+32
    if mutation=='header_endianness': ins[pc]=('lsr','x8, x24, #7')
    while ins[pc][0]!='b':
        op,args=ins[pc]
        if op=='lsr':
            m=re.fullmatch(r'(x\d+), x24, #(0x[0-9a-f]+|\d+)',args);need(m,'unexpected shift')
            regs[m[1]]=f'(bvlshr n {imm(int(m[2],0),64)})'
        elif op in ('strb','strh'):
            m=re.fullmatch(r'w(zr|\d+), \[x19(?:, #(\d+))?\]',args);need(m,'unexpected header store')
            offset=int(m[2] or 0);value=regs['x'+m[1]]
            for j in range(1 if op=='strb' else 2):
                stored[offset+j]=f'((_ extract {8*j+7} {8*j}) {value})'
        else: need((op,args)==('mov','w0, #1'),'unexpected header block')
        pc+=4
    need(list(sorted(stored))==[0,1,2,3],'four header bytes required')
    packed='(concat '+' '.join(stored[i] for i in range(4))+')'
    solve(solver,prefix+f'(assert normal)(assert (or (distinct n (bvadd scratch {imm(16,64)})) (distinct {packed} ((_ extract 31 0) n))))')
    return {'send_entry':hex(base),'guard':hex(at),'argument_validator':hex(at+68),'encode':hex(at+100),'native_seal':hex(seal),
            'clear_scratch_after_seal':hex(seal+20),'header_start':hex(seal+32),'wire_size_reject':hex(reject)}

def reachable(ins,start):
    todo=[start];seen=set()
    while todo:
        pc=todo.pop()
        if pc in seen:continue
        need(pc in ins,'branch escaped caller '+hex(pc))
        seen.add(pc)
        op,args=ins[pc]
        if op in ('ret','brk','udf'):continue
        if op=='b':todo.append(int(args[1:],16));continue
        need(op not in ('br','braa','brab'),'unresolved indirect jump')
        if op.startswith('b.') or op in ('cbz','cbnz','tbnz','tbz'):
            todo.append(int(args.split('#')[-1],16))
        todo.append(pc+4)
    return seen

def client_read(elf,mutation=None):
    base,ins=elf.function('confined_nitro::protocol::request::<std::net::tcp::TcpStream>')
    seq(ins,base+0x44,['ldr w27, [sp, #0x450]','ldr w8, [sp, #0x454]','str x8, [sp, #0x38]'])
    seq(ins,0x388dc0,['add x0, x27, #9'])
    elf.call(ins,0x388dcc,'SecretBuffer>::new')
    seq(ins,0x388dd4,['add x0, x27, #0xd'])
    elf.call(ins,0x388dd8,'SecretBuffer>::new')
    seq(ins,0x388de4,['add x0, x27, #0x21','mov w1, #1'])
    elf.call(ins,0x388dec,'__rust_alloc_zeroed')
    elf.call(ins,0x388e84,'operations::send')
    seq(ins,0x3892a8,['ldr x24, [sp, #0x38]','mov w1, #1','add x0, x24, #0x22'])
    elf.call(ins,0x3892b4,'__rust_alloc_zeroed')
    seq(ins,0x3892bc,['mov x19, x0','add x8, sp, #0x1c0','add x0, x24, #0xe'])
    elf.call(ins,0x3892c8,'SecretBuffer>::new')
    seq(ins,0x3892cc,['add x8, sp, #0x1d8','add x0, x24, #0xa'])
    elf.call(ins,0x3892d4,'SecretBuffer>::new')
    for pc,ptr,size in [(0x3892f4,'x20','x28'),(0x38930c,'x26','x27')]:
        seq(ins,pc,[f'mov x0, {ptr}','mov w1, wzr',f'mov x2, {size}'])
        elf.call(ins,pc+12,'memset')
    seq(ins,0x38931c,['ldr w8, [sp, #0x320]','add x20, sp, #0x458','str x19, [sp, #0x18]','cmp w24, w8','b.ne #0x389544',
                      'add x0, sp, #0x1b8','add x2, x24, #0x22','mov x1, x19'])
    read=0x38933c; delivery=0x38938c
    elf.call(ins,read,'effects::Io>::read_exact')
    elf.call(ins,delivery,'receipt::deliver')
    if mutation=='reverse_eof_branch':ins[read+4]=('cbnz',ins[read+4][1])
    seq(ins,read+4,['cbz w0, #0x389544'])
    seq(ins,0x3892e8,['ldp x20, x28, [sp, #0x1c8]','ldp x26, x27, [sp, #0x1e0]','cbz x28, #0x389304'])
    seq(ins,0x389304,['str x20, [sp, #0x28]','cbz x27, #0x38931c'])
    if mutation=='skip_output_byte':
        ins[0x389580]=('add','x8, x8, #2')
    seq(ins,0x389570,['cbz x27, #0x389588','mov x8, x26','subs x27, x27, #1','strb wzr, [x8]',
                       'add x8, x8, #1','b.ne #0x389578'])
    seq(ins,0x3895c0,['ldr x21, [sp, #0x28]','cbz x28, #0x3895dc','mov x8, x21','subs x28, x28, #1',
                       'strb wzr, [x8]','add x8, x8, #1','b.ne #0x3895cc'])
    seq(ins,0x389594,['ldr x21, [sp, #0x28]'])
    stopped=reachable(ins,0x389544)
    need({0x38957c,0x3895d0}.issubset(stopped),'missing reachable cleanup loops')
    for pc in range(read+8,delivery,4):
        op,args=ins[pc]
        if op=='bl':
            elf.call(ins,pc,'memcpy')
        else:
            need(op in ('mov','add','ldr','stp'),'unexpected transfer before delivery at '+hex(pc))
    seq(ins,delivery-16,['add x5, x24, #0x22','mov x4, x19','mov x7, x28','stp x26, x27, [sp]'])
    sites={p for p in ins if ins[p]==ins[delivery]}
    need(sites=={delivery} and not (stopped & (sites|{read})),'delivery on a wrong control path')
    return {'entry':hex(base),'request_send_call':'0x388e84','response_capacity_check':'0x389328','response_read_call':hex(read),
            'short_read_or_capacity_mismatch_target':'0x389544','normally_reachable_instructions_on_stop':len(stopped),
            'cleanup_byte_stores':['0x38957c','0x3895d0'],'receipt_delivery_call':hex(delivery),'pre_read_clears':['0x389300','0x389318']}

def check(directory):
    receipt=BUILD/'evidence.json'
    build=json.loads(receipt.read_bytes())
    recorded=build['artifacts']
    for source in [BUILD/'request.in',BUILD/'service.in']:
        need(sha(source.read_bytes())==build['inputs_sha256'][str(source.relative_to(ROOT))],'build source changed')
    prior=HERE.parent/'response-header-choice/evidence.json'
    solver=Path(os.environ['ZDR_VERUS']).parent/'z3'
    need(sha(solver.read_bytes())==json.loads(prior.read_bytes())['tools_sha256']['z3'],'different solver')
    need(capstone_version=='5.0.7','different decoder')
    pairs={s:Elf(directory/('nitro-'+s),recorded['nitro-'+s]) for s in ('client','service')}
    send={s:guards(e,s,solver) for s,e in pairs.items()}
    read=client_read(pairs['client'])
    rejected=[]
    for label,fn in [('wire_width',lambda:guards(pairs['client'],'client',solver,'wire_width')),
                     ('header_endianness',lambda:guards(pairs['service'],'service',solver,'header_endianness')),
                     ('reverse_eof_branch',lambda:client_read(pairs['client'],'reverse_eof_branch')),
                     ('skip_output_byte',lambda:client_read(pairs['client'],'skip_output_byte'))]:
        try: fn()
        except ValueError as e:
            if label in ('wire_width','header_endianness'):need('semantic counterexample: sat' in str(e),'weak mutation: '+str(e))
            rejected.append(label)
        else: raise ValueError('accepted '+label)
    sources=[Path(__file__).resolve(),SITES/'sites.py',receipt,BUILD/'request.in',BUILD/'service.in',prior]
    return {'artifact_identities':recorded,'send_sites':send,'client_request':read,'rejected_changes':rejected,
            'checked_wire_ranges':{'request':[34,61473],'response':[35,61474]},'capstone':capstone_version,
            'z3_sha256':sha(solver.read_bytes()),'inputs_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sources}}
if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__);args.add_argument('elf_directory',type=Path)
    print(json.dumps(check(args.parse_args().elf_directory),indent=2,sort_keys=True))
