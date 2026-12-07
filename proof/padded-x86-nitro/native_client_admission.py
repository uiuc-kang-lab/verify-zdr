"""Verify native request admission, byte construction and the handoff to the TCP request routine."""
import argparse
import json
import re
from pathlib import Path
import struct
import subprocess

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext
from native_client_session import selected_client, sha
from native_request_cleanup import CALLER

ENTRY, BRANCH, REFUSE, ACCEPT = 0x1dadc0, 0x1dadee, 0x1dadf0, 0x1dadfd


# The memcpy slot is resolved by glibc at load time. Any distinct callable
# address represents its selected implementation under the memcpy contract.
CALLS = {
    0x5ee930: ("RELATIVE", 0x1d6365, "__rustc::__rust_no_alloc_shim_is_unstable_v2"),
    0x5ee9f8: ("RELATIVE", 0x1d6348, "__rustc::__rust_alloc"),
    0x5ee970: ("RELATIVE", 0x5708c1, "alloc::raw_vec::handle_error"),
    0x5efa60: ("IRELATIVE", 0x5040c0, "memcpy"),
}
COPY_TARGET = 0x580000


def verify(code, accept, nonempty=True, allocated=True):
    ctx = TritonContext(ARCH.X86_64)
    r = ctx.registers
    ast = ctx.getAstContext()
    stack, out, data, caller = 0x900008, 0x800000, 0x700000, 0x600000
    for reg, value in ((r.rsp,stack),(r.rdi,out),(r.rsi,data),(r.rdx,5 if nonempty else 0),(r.rcx,int(accept))):
        ctx.setConcreteRegisterValue(reg, value)
    ctx.setConcreteMemoryValue(MemoryAccess(stack, 8), caller)
    length = ast.variable(ctx.symbolizeRegister(r.rdx))
    tokens = ast.variable(ctx.symbolizeRegister(r.rcx))
    valid = ast.land([ast.bvule(length,ast.bv(16384,64)),ast.bvuge(tokens,ast.bv(1,64)),
                      ast.bvule(tokens,ast.bv(256,64))])

    def prove(fact, label):
        _,status,_ = ctx.getModel(ast.lnot(fact), status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(label)

    def step(pc):
        op = Instruction(pc, code[pc-ENTRY:pc-ENTRY+16])
        if ctx.processing(op) != EXCEPTION.NO_FAULT:
            raise ValueError("unsupported instruction")
        return ctx.getConcreteRegisterValue(r.rip)

    def execute(start, end):
        pc = start
        while pc < end:
            pc = step(pc)
        if pc != end:
            raise ValueError("unexpected block end")

    def word(value):
        return ast.bv(value,64)

    def mem(address, size):
        return ctx.getMemoryAst(MemoryAccess(address,size))

    def call(pc, target):
        sp = ctx.getConcreteRegisterValue(r.rsp)
        if sp % 16 or step(pc) != target:
            raise ValueError("different call target or stack alignment")
        prove(mem(sp-8,8)==word(pc+6), "call continuation")

    def returned():
        sp = ctx.getConcreteRegisterValue(r.rsp)
        ctx.setConcreteRegisterValue(r.rsp,sp+8)
        for reg in (r.rax,r.rcx,r.rdx,r.rdi,r.rsi,r.r8,r.r9,r.r10,r.r11):
            ctx.symbolizeRegister(reg)

    for slot,(kind,address,_) in CALLS.items():
        ctx.setConcreteMemoryValue(MemoryAccess(slot,8),COPY_TARGET if kind=="IRELATIVE" else address)
    pc = ENTRY
    while pc < BRANCH:
        pc = step(pc)
    if pc != BRANCH:
        raise ValueError("different encoder branch")
    pc = step(pc)
    prove(ctx.getRegisterAst(r.rip)==ast.ite(valid,ast.bv(ACCEPT,64),ast.bv(REFUSE,64)), "eligibility")
    if accept:
        if pc != ACCEPT:
            raise ValueError("different accepted target")
        while pc < 0x1dae07:
            pc = step(pc)
        prove(ast.land([ctx.getRegisterAst(r.r12)==length+8,ctx.getRegisterAst(r.r14)==length,
                        ctx.getRegisterAst(r.r13)==tokens]), "accepted operands")
        call(pc,0x1d6365)
        returned()
        execute(0x1dae0d,0x1dae15)
        prove(ast.land([ctx.getRegisterAst(r.rdi)==length+8,ctx.getRegisterAst(r.rsi)==word(1)]),
              "allocation layout")
        call(0x1dae15,0x1d6348)
        returned()
        area = 0xa00000
        ctx.setConcreteRegisterValue(r.rax,area if allocated else 0)
        allocation = ast.variable(ctx.symbolizeRegister(r.rax))
        step(0x1dae1b)
        pc = step(0x1dae1e)
        prove(ctx.getRegisterAst(r.rip)==ast.ite(allocation==word(0),word(0x1dae65),word(0x1dae20)),
              "allocation branch")
        if not allocated:
            execute(pc,0x1dae6d)
            prove(ast.land([ctx.getRegisterAst(r.rdi)==word(1),ctx.getRegisterAst(r.rsi)==length+8]),
                  "allocation error layout")
            call(0x1dae6d,0x5708c1)
            return
        ctx.setConcreteRegisterValue(r.rax,area)
        execute(pc,0x1dae33)
        prove(mem(area,4)==ast.bv(int.from_bytes(b"ZNR1","little"),32),"request magic")
        for i in range(4):
            prove(mem(area+4+i,1)==ast.extract(31-8*i,24-8*i,tokens),"token bytes")
        pc = step(0x1dae33)
        prove(ctx.getRegisterAst(r.rip)==ast.ite(length==word(0),word(0x1dae48),word(0x1dae35)),
              "empty copy branch")
        if nonempty:
            execute(pc,0x1dae42)
            prove(ast.land([ctx.getRegisterAst(r.rdi)==word(area+8),ctx.getRegisterAst(r.rsi)==word(data),
                            ctx.getRegisterAst(r.rdx)==length]),"prompt copy operands")
            call(0x1dae42,COPY_TARGET)
            returned()
        execute(0x1dae48,0x1dae64)
        step(0x1dae64)
        prove(ast.land([mem(out,8)==length+8,mem(out+8,8)==word(area),mem(out+16,8)==length+8,
                        ctx.getRegisterAst(r.rax)==word(out),ctx.getRegisterAst(r.rsp)==word(stack+8),
                        ctx.getRegisterAst(r.rip)==word(caller)]),"request vector return")
    else:
        for _ in range(20):
            if pc == caller:
                break
            pc = step(pc)
        prove(ast.land([ctx.getRegisterAst(r.rip)==ast.bv(caller,64),ctx.getRegisterAst(r.rsp)==ast.bv(stack+8,64),
                        ctx.getRegisterAst(r.rax)==ast.bv(out,64),
                        ctx.getMemoryAst(MemoryAccess(out,8))==ast.bv(2**64-1,64),
                        ctx.getMemoryAst(MemoryAccess(out+8,1))==ast.bv(0,8)]), "refusal")


def check_caller(code):
    from capstone import Cs, CS_ARCH_X86, CS_MODE_64
    from capstone.x86_const import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP

    start = 0x1cac90
    md = Cs(CS_ARCH_X86,CS_MODE_64)
    md.detail = True
    instructions = {op.address:op for op in md.disasm(code,start)}
    if sum(op.size for op in instructions.values()) != len(code):
        raise ValueError("incomplete main disassembly")

    def target(op):
        arg = op.operands[0]
        if arg.type == X86_OP_IMM:
            return arg.imm
        if arg.type == X86_OP_MEM and arg.mem.base==X86_REG_RIP and not arg.mem.index:
            return op.address+op.size+arg.mem.disp
        if op.mnemonic=="call" and op.address in (0x1cadaa,0x1caede,0x1caf9a,0x1cb09a):
            return None  # Ordinary returning indirect calls in the enclosing main CFG.
        raise ValueError("unresolved control transfer")

    stages = [(0x1cb6bb,0x1cfc70), (0x1cb7b8,0x1c98b0), (0x1cb7fe,0x5eea78),
              (0x1cb87d,0x5eea80), (0x1cb8f3,0x1d09b0)]
    # Check the statically resolved call sites to these symbols inside main. The indirect UTF-8
    # and encoder addresses are their verified relocation slots.
    stage_targets = {address for _,address in stages}
    stage_sites = {pc for pc,_ in stages}
    sites = [(pc,target(op)) for pc,op in instructions.items() if op.mnemonic=="call"
             and target(op) in stage_targets]
    if sites!=stages:
        raise ValueError("different main calls")
    rejected = {(0x1cb6d4,0x1cb6d6), (0x1cb7d1,0x1cb84e),
                (0x1cb81c,0x1cb81e), (0x1cb88c,0x1cb9a0)}
    guards = [(0x1cb6d0,"cmp","bpl, 2","jne"), (0x1cb7cd,"cmp","rax, -1","je"),
              (0x1cb814,"cmp","dword ptr [rsp + 0xb0], 1","jne"),(0x1cb888,"cmp","rax, -1","je")]
    for pc,name,args,branch in guards:
        op = instructions[pc]
        if (op.mnemonic,op.op_str,instructions[pc+op.size].mnemonic)!=(name,args,branch):
            raise ValueError("different main guard")
    for pc,after in rejected:
        branch = instructions[pc]
        if after not in (target(branch),pc+branch.size):
            raise ValueError("missing refusal edge")
    pending = [(start,0,False)]
    visited = set()
    while pending:
        pc,phase,refused = pending.pop()
        if (pc,phase,refused) in visited:
            continue
        visited.add((pc,phase,refused))
        op = instructions[pc]
        if pc in stage_sites:
            if refused or phase>=len(stages) or stages[phase][0]!=pc:
                raise ValueError("main reaches a request stage after refusal or out of order")
            phase += 1
        if op.mnemonic=="ret" or (op.mnemonic=="call" and target(op) in (0x5eea98,0x5eea68)):
            continue
        next_pcs = [] if op.mnemonic=="jmp" else [pc+op.size]
        if op.mnemonic.startswith("j"):
            next_pcs.append(target(op))
        for after in next_pcs:
            pending.append((after,phase,refused or (pc,after) in rejected))
    if (stages[-1][0],4,False) not in visited:
        raise ValueError("request unreachable")

    # Follow the successful vector return through the intervening prompt
    # destructor, using its SysV callee-save and disjoint-memory contracts.
    ctx = TritonContext(ARCH.X86_64)
    ast, r = ctx.getAstContext(),ctx.registers
    stack = CALLER
    ctx.setConcreteRegisterValue(r.rsp,stack)
    def memory_word(offset,value):
        mem = MemoryAccess(stack+offset,8)
        ctx.setConcreteMemoryValue(mem,value)
        return ast.variable(ctx.symbolizeMemory(mem))
    cap = memory_word(0x10,13)
    ptr = memory_word(0x18,0xa00000)
    length = memory_word(0x20,13)
    def step(pc):
        ins = Instruction(pc,bytes(instructions[pc].bytes))
        if ctx.processing(ins)!=EXCEPTION.NO_FAULT:
            raise ValueError("unsupported caller instruction")
        return ctx.getConcreteRegisterValue(r.rip)
    def prove(fact,label):
        _,status,_=ctx.getModel(ast.lnot(fact),status=True)
        if status!=SOLVER_STATE.UNSAT:
            raise ValueError(label)
    prompt_cap = memory_word(0xb0,5)
    prompt_ptr = memory_word(0xb8,0x700000)
    prompt_len = memory_word(0xc0,5)
    tokens = memory_word(0x80,1)
    pc=0x1cb7bd
    while pc!=0x1cb7fe:
        prev,pc=pc,step(pc)
        if prev==0x1cb7d1:
            prove(ctx.getRegisterAst(r.rip)==ast.ite(prompt_cap==ast.bv(2**64-1,64),
                  ast.bv(0x1cb84e,64),ast.bv(0x1cb7d3,64)),"prompt read discrimination")
    prove(ast.land([ctx.getRegisterAst(r.rsi)==prompt_ptr,ctx.getRegisterAst(r.rdx)==prompt_len,
                    ctx.getRegisterAst(r.rdi)==ast.bv(stack+0xb0,64)]),"UTF-8 input slice")
    # The validator returns a Result in the supplied slot. On success it
    # returns the original validated slice under its Rust library contract.
    tag_mem = MemoryAccess(stack+0xb0,4)
    ctx.setConcreteMemoryValue(tag_mem,0)
    tag = ast.variable(ctx.symbolizeMemory(tag_mem))
    for reg in (r.rax,r.rcx,r.rdx,r.rdi,r.rsi,r.r8,r.r9,r.r10,r.r11):
        ctx.symbolizeRegister(reg)
    pc=0x1cb804
    while pc!=0x1cb87d:
        prev,pc=pc,step(pc)
        if prev==0x1cb81c:
            prove(ctx.getRegisterAst(r.rip)==ast.ite(tag==ast.bv(1,32),ast.bv(0x1cb81e,64),
                  ast.bv(0x1cb86a,64)),"UTF-8 discrimination")
    prove(ast.land([ctx.getRegisterAst(r.rdi)==ast.bv(stack+0x10,64),ctx.getRegisterAst(r.rsi)==prompt_ptr,
                    ctx.getRegisterAst(r.rdx)==prompt_len,ctx.getRegisterAst(r.rcx)==tokens]),"encoder slice")
    for reg in (r.rax,r.rcx,r.rdx,r.rdi,r.rsi,r.r8,r.r9,r.r10,r.r11):
        ctx.symbolizeRegister(reg)
    pc=0x1cb883
    while pc!=0x1cb8d3:
        prev,pc=pc,step(pc)
        if prev==0x1cb88c:
            prove(ctx.getRegisterAst(r.rip)==ast.ite(cap==ast.bv(2**64-1,64),
                  ast.bv(0x1cb9a0,64),ast.bv(0x1cb892,64)),"encoder return discrimination")
    if step(pc)!=0x1c9ce0:
        raise ValueError("different prompt destructor")
    for reg in (r.rax,r.rcx,r.rdx,r.rdi,r.rsi,r.r8,r.r9,r.r10,r.r11):
        ctx.symbolizeRegister(reg)
    ctx.setConcreteRegisterValue(r.rsp,stack)
    pc=0x1cb8d8
    while pc!=0x1cb8f3:
        pc=step(pc)
    prove(ast.land([ctx.getRegisterAst(r.rcx)==ptr,ctx.getRegisterAst(r.r8)==length]),"request slice")
    def word_at(address):
        return ctx.getMemoryAst(MemoryAccess(address,8))
    prove(ast.land([ctx.getRegisterAst(r.rdi)==ast.bv(stack+0xb0,64),
                    ctx.getRegisterAst(r.rsi)==ast.bv(stack+4,64),
                    ctx.getRegisterAst(r.rdx)==ast.bv(stack+0x338,64),
                    word_at(stack+0x68)==cap,word_at(stack+0x70)==ptr,word_at(stack+0x78)==length]),
          "request caller slots")
    if step(pc)!=0x1d09b0:
        raise ValueError("different request target")
    prove(ast.land([word_at(stack-8)==ast.bv(0x1cb8f8,64),
                    ctx.getRegisterAst(r.rsp)==ast.bv(stack-8,64)]),"request caller continuation")
    return len(visited)


def evidence(client):
    digest = selected_client(client)
    raw = client.read_bytes()
    symbols = subprocess.check_output(["nm","-C",client], text=True).splitlines()
    if f"{ENTRY:016x} T confined_nitro::protocol::encode_request" not in symbols:
        raise ValueError("different encoder")
    phoff = struct.unpack_from("<Q",raw,32)[0]
    size,num = struct.unpack_from("<HH",raw,54)
    regions = [struct.unpack_from("<IIQQQQQQ",raw,phoff+i*size) for i in range(num)]
    start, = [offset+ENTRY-va for typ,flags,offset,va,_,length,_,_ in regions
              if typ==1 and flags&1 and va<=ENTRY<=va+length-0xb4]
    code = raw[start:start+0xb4]
    relocations = subprocess.check_output(["readelf","-rW",client],text=True)
    for slot,(kind,target,name) in CALLS.items():
        pattern = rf"^{slot:016x}\s+\w+\s+R_X86_64_{kind}\s+{target:x}\s*$"
        if len(re.findall(pattern,relocations,re.M)) != 1 or not any(
                row.startswith(f"{target:016x} ") and row[19:]==name for row in symbols):
            raise ValueError(f"unresolved call slot {slot:x}")
    main_entry, main_size = 0x1cac90, 0xe22
    main_offset, = [offset+main_entry-va for typ,flags,offset,va,_,length,_,_ in regions
                    if typ==1 and flags&1 and va<=main_entry<=va+length-main_size]
    caller = raw[main_offset:main_offset+main_size]
    for slot,target,name in [(0x5eea78,0x575500,"core::str::converts::from_utf8"),
                             (0x5eea80,ENTRY,"confined_nitro::protocol::encode_request"),
                             (0x5eea68,0x5708ae,"alloc::alloc::handle_alloc_error"),
                             (0x5eea98,0x49c5f0,"std::process::exit")]:
        if not re.search(rf"^{slot:016x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}\s*$",relocations,re.M) or not any(
                row.startswith(f"{target:016x} ") and row[19:]==name for row in symbols):
            raise ValueError("different main relocation")
    linked = check_caller(caller)
    altered = bytearray(caller)
    altered[0x1cb8ef-main_entry] = 0xe9  # pass rbp as the pointer instead of r12
    try:
        check_caller(bytes(altered))
    except ValueError as exc:
        if str(exc)!="request slice":
            raise
    else:
        raise ValueError("caller control survived")
    verify(code, True)
    verify(code, True, nonempty=False)
    verify(code, True, allocated=False)
    verify(code, False)
    controls = [(0x1dadd4,1,0,"eligibility"), (0x1dadf3,0,1,"refusal"),
                (0x1dae25,0x5a,0x5b,"request magic"), (0x1dae3b,8,7,"prompt copy operands"),
                (0x1dae52,16,24,"request vector return")]
    for pc,before,after,reason in controls:
        patched = bytearray(code)
        if patched[pc-ENTRY] != before:
            raise ValueError("control no longer matches")
        patched[pc-ENTRY] = after
        try:
            verify(bytes(patched), pc>=ACCEPT)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError("control survived")
    return dict(client_sha256=digest, symbol=hex(ENTRY), prompt_bytes_max=16384, token_range=[1,256],
                operands="two unsigned 64-bit words", accepted_prefix="ZNR1 + u32be(tokens)",
                caller_states=linked, caller_control="wrong request pointer", copy_destination_offset=8, verified_empty=True, verified_null_allocation=True, rejected_controls=[hex(c[0]) for c in controls],
                checker_sha256=sha(Path(__file__)))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    print(json.dumps(evidence(cli.parse_args().client),indent=2))
