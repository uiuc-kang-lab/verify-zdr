"""Check the measured success path from the saved binding digest to the NSM request."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext

HERE = Path(__file__).resolve().parent


def transfer(raw):
    ctx = TritonContext(ARCH.X86_64)
    ast, reg = ctx.getAstContext(), ctx.registers
    stack, provider, heap = 0x44000000, 0x52000000, 0x53000000

    def set_reg(register, value):
        ctx.setConcreteRegisterValue(register, value)

    def u64(addr):
        return ctx.getMemoryAst(MemoryAccess(addr, 8))

    def require(equalities, label):
        diff = [ast.distinct(x,y) for x,y in equalities]
        _, status, _ = ctx.getModel(ast.lor(diff) if len(diff)>1 else diff[0], status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(label)

    def step(pc):
        ins = Instruction(pc, raw[pc:pc+15])
        if ctx.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError("unsupported instruction")
        return ctx.getConcreteRegisterValue(reg.rip)

    def straight(first, end):
        pc = first
        while pc < end:
            nxt = step(pc)
            if not pc < nxt <= pc+15:
                raise ValueError("unexpected control transfer")
            pc = nxt
        if pc != end:
            raise ValueError("cut inside instruction")

    def external(pc, dest):
        # Execute the call and check its resolved target before applying the ABI summary.
        next_pc = step(pc)
        if next_pc != dest:
            raise ValueError("different external callee")
        sp = ctx.getConcreteRegisterValue(reg.rsp)
        ret = u64(sp).evaluate()
        set_reg(reg.rsp, sp+8)
        for name in ["rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11",
                     *(f"xmm{i}" for i in range(16))]:
            ctx.symbolizeRegister(getattr(reg, name))
        return ret

    def relocation(slot):
        # Decode the pinned ELF's RELATIVE records and model loading at bias zero.
        shoff = struct.unpack_from("<Q",raw,40)[0]
        size,n = struct.unpack_from("<HH",raw,58)
        entries = []
        for i in range(n):
            _,kind,_,_,off,length,_,_,_,stride = struct.unpack_from("<II4QII2Q",raw,shoff+i*size)
            if kind == 4 and stride == 24:
                entries.extend(addend for at,info,addend in struct.iter_unpack("<QQq",raw[off:off+length])
                               if at == slot and info == 8)
        [target] = entries
        ctx.setConcreteMemoryValue(MemoryAccess(slot,8),target)
        return target

    # Follow the length-32 successful read from the caller into start.
    caller_sp=stack+0x470  # return address, six pushes and the local start frame
    set_reg(reg.rsp,caller_sp)
    straight(0x14821,0x14841)
    challenge=caller_sp+0xd0
    deployment=caller_sp+0x1a0
    require([(ctx.getRegisterAst(reg.rdx),ast.bv(challenge,64)),
             (ctx.getRegisterAst(reg.rcx),ast.bv(32,64)),
             (ctx.getRegisterAst(reg.r8),ast.bv(32,64)),
             (ctx.getRegisterAst(reg.rdi),ast.bv(caller_sp+0x228,64))],"challenge read operands")
    ret=external(0x14841,0x1b3c0)
    ctx.setConcreteMemoryValue(caller_sp+0x228,0)
    ctx.setConcreteMemoryValue(MemoryAccess(caller_sp+0x230,8),32)
    straight(ret,0x1484e)
    if step(0x1484e)!=0x14879:
        raise ValueError("successful challenge read")
    straight(0x14879,0x14882)
    if step(0x14882)!=0x14888:
        raise ValueError("complete challenge rejected")
    straight(0x14888,0x148b1)
    if step(0x148b1)!=0x1afe0:
        raise ValueError("unexpected start")
    straight(0x1afe0,0x1b012)
    if step(0x1b012)!=0x1b018:
        raise ValueError("selected caps rejected")
    straight(0x1b018,0x1b039)
    provider_slot=caller_sp+0x58
    require([(ctx.getRegisterAst(reg.rsp),ast.bv(stack,64)),
             (ctx.getRegisterAst(reg.r12),ast.bv(challenge,64)),
             (ctx.getRegisterAst(reg.r14),ast.bv(deployment,64)),
             (ctx.getRegisterAst(reg.r15),ast.bv(provider_slot,64)),
             (ctx.getRegisterAst(reg.rsi),ast.bv(16392,64)),
             (ctx.getRegisterAst(reg.rdx),ast.bv(61440,64))],"start input correspondence")
    # The catalogued successful checks from this point to 0x1b096 preserve the
    # ABI's r12, r14 and r15. Validate that across the actual intervening code.
    relocation(0x9b1f38)
    ret=external(0x1b039,0x65c80)
    straight(ret,0x1b052)
    ret=external(0x1b052,0x1cd60)
    straight(ret,0x1b05e)
    ret=external(0x1b05e,0x1b9f0)
    set_reg(reg.rax,1)
    straight(ret,0x1b065)
    if step(0x1b065)!=0x1b06b:
        raise ValueError("failed configuration gate")
    ctx.setConcreteMemoryValue(MemoryAccess(provider_slot+8,8),1)
    ctx.setConcreteMemoryValue(MemoryAccess(provider_slot,8),provider)
    descriptor=ast.variable(ctx.symbolizeMemory(MemoryAccess(provider,4)))
    straight(0x1b06b,0x1b070)
    if step(0x1b070)!=0x1b076:
        raise ValueError("failed provider gate")
    straight(0x1b076,0x1b082)
    relocation(0x9b1e88)
    require([(ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x250,64))],"keypair result operand")
    ret=external(0x1b082,0x4f700)
    ctx.setConcreteMemoryValue(stack+0x250,1)
    straight(ret,0x1b090)
    if step(0x1b090)!=0x1b096:
        raise ValueError("successful keypair rejected")
    keypair=[ast.variable(ctx.symbolizeMemory(MemoryAccess(stack+0x251+i,1))) for i in range(64)]
    straight(0x1b096,0x1b0eb)
    require([(ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x250,64)),
             (ctx.getRegisterAst(reg.rsi),ast.bv(deployment,64))],"deployment operands")
    relocation(0x9b1660)
    ret=external(0x1b0eb,0x65bf0)
    straight(ret,0x1b104)
    require([(ctx.getRegisterAst(reg.rsi),ast.bv(stack+0x250,64)),
             (ctx.getRegisterAst(reg.rdx),ast.bv(159,64)),
             (ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x418,64))],"deployment hash operands")
    ret=external(0x1b104,0x1cd60)
    straight(ret,0x1b11f)
    require([(ctx.getRegisterAst(reg.rsi),ast.bv(challenge,64)),
             (ctx.getRegisterAst(reg.rdx),ast.bv(stack+0x50,64)),
             (ctx.getRegisterAst(reg.rcx),ast.bv(stack+0x418,64)),
             (ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x250,64))],"binding arguments")
    require([(ctx.getMemoryAst(MemoryAccess(stack+0x50+i,1)),keypair[i+32]) for i in range(32)],
            "different binding key")
    relocation(0x9b1ee8)
    external(0x1b11f,0x65d00)
    # The separately checked serializers write only their designated result
    # and red zone. Model the hash result with unconstrained bytes.
    straight(0x1b125,0x1b135)
    require([(ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x30,64)),
             (ctx.getRegisterAst(reg.rsi),ast.bv(stack+0x250,64)),
             (ctx.getRegisterAst(reg.rdx),ast.bv(161,64))],"binding hash operands")
    ret=external(0x1b135,0x1cd60)
    digest=[ast.variable(ctx.symbolizeMemory(MemoryAccess(stack+0x30+i,1))) for i in range(32)]
    straight(ret,0x1b155)
    require([(ctx.getRegisterAst(reg.r8),ast.bv(stack+0x30,64)),
             (ctx.getRegisterAst(reg.rdi),ast.bv(stack+0x250,64))],"responder binding argument")
    require([(ctx.getRegisterAst(reg.rdx),ast.bv(stack+0x90,64)),
             (ctx.getRegisterAst(reg.rcx),ast.bv(stack+0x50,64))],"responder key pointers")
    require([(ctx.getMemoryAst(MemoryAccess(stack+offset+i,1)),keypair[k+i])
             for offset,k in [(0x90,0),(0x50,32)] for i in range(32)],"different responder keypair")
    ret=external(0x1b155,0x1cfe0)
    # The caller tests the result tag, with tag 2 taking the failure return.
    ctx.setConcreteMemoryValue(stack+0x3e8,1)
    straight(ret,0x1b162)
    if step(0x1b162)!=0x1b180:
        raise ValueError("responder success edge")
    straight(0x1b180,0x1b195)
    require([(ctx.getRegisterAst(reg.rdi),ast.bv(stack+0xb0,64)),
             (ctx.getRegisterAst(reg.rsi),ast.bv(stack+0x250,64)),
             (ctx.getRegisterAst(reg.rdx),ast.bv(0x1a0,64))],"responder move")
    relocation(0x9b1ec8)
    external(0x1b195,0xa8023)
    # memcpy writes only its destination, which excludes the saved digest.
    # Its result bytes are dead within this slice. Havoc them explicitly.
    for i in range(0x1a0):
        ctx.symbolizeMemory(MemoryAccess(stack+0xb0+i,1))
    straight(0x1b19b,0x1b1c5)
    relocation(0x9b13c8)
    if step(0x1b1c5) != 0x219f0:
        raise ValueError("unexpected evidence callee")
    straight(0x219f0,0x21a06)
    if step(0x21a06) != 0x21a0c:
        raise ValueError("live provider rejected")
    straight(0x21a0c,0x21a14)
    relocation(0x9b1dc0)
    ret = external(0x21a14,0x1d165)
    straight(ret,0x21a24)
    require([(ctx.getRegisterAst(reg.rdi),ast.bv(32,64)),
             (ctx.getRegisterAst(reg.rsi),ast.bv(1,64))],"allocation layout")
    relocation(0x9b1360)
    ret = external(0x21a24,0x1d148)
    set_reg(reg.rax,heap)
    straight(ret,0x21a2d)
    if step(0x21a2d) != 0x21a33:
        raise ValueError("successful allocation rejected")
    straight(0x21a33,0x21a7f)
    request = ctx.getConcreteRegisterValue(reg.rsp)
    require([(ctx.getRegisterAst(reg.rdx),ast.bv(request,64)),
             (ctx.getRegisterAst(reg.rsi),ast.zx(32,descriptor)),
             (u64(request),ast.bv(32,64)),(u64(request+8),ast.bv(heap,64)),
             (u64(request+16),ast.bv(32,64)),
             (u64(request+24),ast.bv(2**64-1,64)),(u64(request+48),ast.bv(2**64-1,64))],
            "request layout or provider descriptor")
    require([(ctx.getMemoryAst(MemoryAccess(heap+i,1)),b) for i,b in enumerate(digest)],
            "different submitted binding")
    relocation(0x9b1db8)
    if step(0x21a7f) != 0x22390:
        raise ValueError("different NSM driver")


def check(path):
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured executable")
    transfer(raw)
    controls={}
    for label, at, old, new in [("reuse_low_half_before_evidence",0x1b1a3,"0f104c2440","0f104c2430"),
                                ("repeat_first_heap_half",0x21a46,"0f114810","0f114010")]:
        a,b=bytes.fromhex(old),bytes.fromhex(new)
        if raw[at:at+len(a)]!=a:
            raise ValueError("unexpected control origin")
        try:
            transfer(raw[:at]+b+raw[at+len(a):])
        except ValueError as exc:
            if str(exc)!="different submitted binding":
                raise
        else:
            raise ValueError("accepted "+label)
        controls[label]=hex(at)
    return {"service_sha256":digest,"challenge_read":"0x14841","keypair_result_bytes":64,
            "hash_input_bytes":161,"saved_binding_bytes":32,"driver_call":"0x21a7f","rejected_changes":controls}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
