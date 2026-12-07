"""Ordinary cleanup between the accepted record and the native caller return."""
from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext

STACK = 0xc00008
FRAME = STACK-48-0x6d8
CALLER = STACK+8
SLOT = CALLER+0xb0
SAVED = ("rbx","r12","r13","r14","r15","rbp")
FREE = 0x1d6350


def entry(q,r):
    """Live words read by cleanup, shared with the producing instruction proof."""
    words = {0x10:r+34,0x18:0x1900000,0x20:0x1100000,0x30:0x1800000,
             0x38:r+10,0x40:q+13,0x50:r+14,0x58:0x1000000,0x68:q+9,
             0x70:q+9,0x78:q+9,0x90:q+13,0x448:r+14,0x460:r+10}
    registers = {"rsp":FRAME,"r12":0xf00000,"r13":q+33,"r14":0x1a00000,"r15":SLOT}
    return words,registers


def verify(image, qseed, rseed):
    ctx=TritonContext(ARCH.X86_64)
    ast,regs=ctx.getAstContext(),ctx.registers
    def w(n):
        return ast.bv(n,64) if isinstance(n,int) else n
    def reg(name):
        return ctx.getRegisterAst(getattr(regs,name))
    def put(address,value):
        ctx.assignSymbolicExpressionToMemory(ctx.newSymbolicExpression(w(value)),MemoryAccess(address,8))
    def assign(name,value):
        ctx.assignSymbolicExpressionToRegister(ctx.newSymbolicExpression(w(value)),getattr(regs,name))
    def symbol(seed):
        v=ctx.newSymbolicVariable(64)
        value=ast.variable(v)
        ctx.setConcreteVariableValue(v,seed)
        return value
    q,r=symbol(qseed),symbol(rseed)
    # Only the two remainder-zero tests for each negotiated capacity split
    # the execution. The third class contains all other residues.
    def residue(n,seed,first,second):
        rem=n&w(7)
        if seed%8 in (first,second):
            return rem==w(seed%8)
        return ast.land([rem!=w(first),rem!=w(second)])
    domain=[ast.bvuge(q,w(1)),ast.bvule(q,w(61440)),ast.bvuge(r,w(1)),ast.bvule(r,w(61440)),
            residue(q,qseed,7,3),residue(r,rseed,6,2)]
    if not ctx.isSat(ast.land(domain)):
        raise ValueError("empty cleanup capacity class")
    words,registers=entry(q,r)
    for offset,value in words.items():
        put(FRAME+offset,value)
    for name,value in registers.items():
        assign(name,value)
    before={name:symbol(0) for name in SAVED}
    for i,name in enumerate(SAVED):
        put(STACK-48+8*i,before[name])
    put(STACK,0x1cb8f8)
    put(0x5ee968,FREE)
    pc=0x1d1a48
    loop_registers=None
    def check(fact,label):
        if ctx.getModel(ast.land(domain+[ast.lnot(fact)]),status=True)[1]!=SOLVER_STATE.UNSAT:
            raise ValueError(label)
    def step(storing=False):
        nonlocal pc
        op=Instruction(pc,image(pc,16))
        if ctx.processing(op)!=EXCEPTION.NO_FAULT:
            raise ValueError(f"unsupported cleanup instruction at {pc:x}")
        if loop_registers is not None:
            for register,_ in op.getWrittenRegisters():
                if register.getName() not in loop_registers:
                    raise ValueError("unexpected cleanup loop register")
        if op.getStoreAccess() and not storing:
            raise ValueError("unexpected cleanup store")
        pc=ctx.getConcreteRegisterValue(regs.rip)
        return op
    def reach(target):
        for _ in range(45):
            if pc==target:
                return
            op=step()
            if op.isControlFlow():
                check(reg("rip")==w(pc),"cleanup control flow")
        raise ValueError(f"missed cleanup address {target:x}")
    def loop(head,back,end,base,size,stride,induction):
        nonlocal pc,loop_registers
        reach(head)
        # Map the moving registers to their value at byte offset i.
        def values(i):
            return {name:initial+direction*i for name,(initial,direction) in induction.items()}
        for name,value in values(w(0)).items():
            check(reg(name)==value,"cleanup loop entry")
        check(ast.land([ast.bvuge(size,w(stride)),(size&w(stride-1))==w(0)]),"cleanup loop extent")
        i=ast.variable(ctx.newSymbolicVariable(64))
        domain.extend([ast.bvult(i,size),(i&w(stride-1))==w(0)])
        for name,value in values(i).items():
            assign(name,value)
        loop_registers=set(induction) | {"rip","af","cf","of","pf","sf","zf"}
        for j in range(stride):
            op=step(storing=True)
            (access,value),=op.getStoreAccess()
            check(ast.land([access.getLeaAst()==w(base)+i+j,value==ast.bv(0,8)]),"cleanup wipe byte")
        reach(back)
        step()
        check(reg("rip")==ast.ite(i+stride==size,w(end),w(head)),"cleanup loop progress")
        for name,value in values(i+stride).items():
            check(reg(name)==value,"cleanup loop advance")
        loop_registers=None
        del domain[-2:]
        for name,value in values(size).items():
            assign(name,value)
        pc=end
        assign("rip",end)
    def release(call,ret,base,size):
        nonlocal pc
        reach(call)
        op=step(storing=True)
        (access,_),=op.getStoreAccess()
        check(ast.land([reg("rip")==w(FREE),reg("rsp")==w(FRAME-8),
                        ctx.getMemoryAst(MemoryAccess(FRAME-8,8))==w(ret),
                        reg("rdi")==w(base),reg("rsi")==size,reg("rdx")==w(1)]),"cleanup deallocation")
        if access.getAddress()!=FRAME-8:
            raise ValueError("cleanup call frame")
        for name in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
            ctx.symbolizeRegister(getattr(regs,name))
        pc=ret
        assign("rsp",FRAME)
        assign("rip",ret)

    # Each secret buffer has an initialized-range wipe (remainder first)
    # and an allocation-capacity wipe (eight-byte groups first).
    def workspace(base,size,seed,prefix,bulk,group,tail,free):
        rest=size&w(7)
        blocks=size-rest
        if seed%8:
            loop(*prefix,base,rest,1,{"rax":(w(base),1),"rcx":(rest,-1)})
        loop(*bulk,w(base)+rest,blocks,8,{"rax":(w(base)+rest,1)})
        loop(*group,base,blocks,8,{"rcx":(w(0),1)})
        if seed%8:
            loop(*tail,w(base)+blocks,rest,1,{"rdx":(w(0),1)})
        release(*free,base,size)
    workspace(0x1a00000,r+10,rseed+10,(0x1d1a61,0x1d1a6a,0x1d1a6c),
              (0x1d1a6f,0x1d1a95,0x1d1a97),(0x1d1ac7,0x1d1afd,0x1d1aff),
              (0x1d1b09,0x1d1b13,0x1d1b15),(0x1d1b1d,0x1d1b23))
    workspace(0x1900000,r+14,rseed+14,(0x1d1b41,0x1d1b4a,0x1d1b4c),
              (0x1d1b55,0x1d1b7b,0x1d1b7d),(0x1d1ba3,0x1d1bd1,0x1d1bd3),
              (0x1d1bdd,0x1d1be7,0x1d1be9),(0x1d1bee,0x1d1bf4))
    release(0x1d1c0a,0x1d1c0d,0x1800000,r+34)
    release(0x1d1c18,0x1d1c1b,0x1100000,q+33)
    workspace(0x1000000,q+13,qseed+13,(0x1d1c3b,0x1d1c44,0x1d1c46),
              (0x1d1c54,0x1d1c7a,0x1d1c7c),(0x1d1ca2,0x1d1cd0,0x1d1cd2),
              (0x1d1cdc,0x1d1ce6,0x1d1ce8),(0x1d1ced,0x1d1cf3))
    workspace(0xf00000,q+9,qseed+9,(0x1d1d11,0x1d1d1a,0x1d1d1c),
              (0x1d1d1f,0x1d1d45,0x1d1d47),(0x1d1d7a,0x1d1db0,0x1d1db2),
              (0x1d1dc0,0x1d1dca,0x1d1dcc),(0x1d15a4,0x1d15aa))
    reach(0x1cb8f8)
    check(ast.land([reg("rsp")==w(CALLER),reg("rax")==w(SLOT)]+
                   [reg(name)==value for name,value in before.items()]),"cleanup caller return")
