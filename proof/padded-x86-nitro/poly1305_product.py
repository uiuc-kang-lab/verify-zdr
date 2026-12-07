"""Check the AVX2 multiplier's five coefficient sums in the measured service."""
from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import Machine, STATE, OUTPUT, STACK, equal, vector, words

ENTRY, END = 0x57a90, 0x5804f
RIGHT = STATE+0x1000
STOP = 0x60000000


def execute(m, start, stop, code, reads, writes, multiply=None):
    a=m.a
    def memory(op, size):
        addr = (m.get(op.getBaseRegister().getName())+op.getDisplacement().getValue()) % (1<<64)
        if (op.getSize()!=size or op.getIndexRegister().getName()!="unknown" or
                not any(lo<=addr<=hi-size for lo,hi in reads)):
            raise ValueError("unexpected SIMD helper operand")
        return [m.mem(addr+4*i,4) for i in range(size//4)]

    pc, steps, products = start, 0, 0
    while pc != stop and steps < 6000:
        if not any(lo<=pc<hi for lo,hi in code):
            raise ValueError(f"unexpected multiplier control at {pc:#x}")
        ins = Instruction(pc, m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        mnemonic = ins.getDisassembly().split()[0]
        args = ins.getOperands()
        nxt = pc+ins.getSize()
        if mnemonic == "vpermps":
            data = memory(args[2],32)
            result = [data[m.fixed(i)&7] for i in words(m,args[1].getName())]
        elif mnemonic == "vpermpd":
            data = memory(args[1],32)
            result = []
            for lane in range(4):
                index = 2*((args[2].getValue()>>(2*lane))&3)
                result.extend(data[index:index+2])
        elif mnemonic == "vbroadcastss":
            word = a.extract(31,0,m.cpu.getRegisterAst(args[1]))
            result = [word]*8
        elif mnemonic == "vblendps":
            first = words(m,args[1].getName())
            second = memory(args[2],32)
            result = [second[i] if args[3].getValue()&(1<<i) else first[i] for i in range(8)]
        elif mnemonic == "vshufps":
            if args[0].getSize()!=16 or args[1].getSize()!=16:
                raise ValueError("unexpected final shuffle width")
            src=m.cpu.getRegisterAst(args[1])
            lhs=[a.extract(32*i+31,32*i,src) for i in range(4)]
            rhs=memory(args[2],16)
            mask=args[3].getValue()
            result=[(lhs if i<2 else rhs)[(mask>>(2*i))&3] for i in range(4)]
            vector(m,args[0].getName().replace("xmm","ymm"),result+[a.bv(0,32)]*4)
            pc=nxt
            steps+=1
            continue
        elif mnemonic == "vpinsrd":
            if args[0].getSize()!=16 or args[1].getSize()!=16 or args[2].getSize()!=4:
                raise ValueError("unexpected insertion operand")
            original=m.cpu.getRegisterAst(args[1])
            out=[a.extract(32*i+31,32*i,original) for i in range(4)]
            op=args[2]
            if hasattr(op,"getName"):
                word=m.cpu.getRegisterAst(op)
            else:
                address=m.get(op.getBaseRegister().getName())+op.getDisplacement().getValue()
                if op.getIndexRegister().getName()!="unknown" or not any(lo<=address<=hi-4 for lo,hi in reads):
                    raise ValueError("unexpected insertion address")
                word=m.mem(address,4)
            out[args[3].getValue()&3]=word
            vector(m,args[0].getName().replace("xmm","ymm"),out+[a.bv(0,32)]*4)
            pc=nxt
            steps+=1
            continue
        elif mnemonic == "vandps":
            result=[x&y for x,y in zip(words(m,args[1].getName()),memory(args[2],32))]
        elif mnemonic == "vpaddq":
            result = []
            lhs = words(m,args[1].getName())
            rhs = memory(args[2],32)
            for i in range(0,8,2):
                total = a.concat([lhs[i+1],lhs[i]]) + a.concat([rhs[i+1],rhs[i]])
                result.extend([a.extract(31,0,total), a.extract(63,32,total)])
        elif mnemonic in ("vpsrlvq","vpsrlq","vpsllq"):
            result = []
            lhs = m.cpu.getRegisterAst(args[1])
            shifts = memory(args[2],32) if mnemonic=="vpsrlvq" else None
            for i in range(4):
                word = a.extract(64*i+63,64*i,lhs)
                shift = (a.concat([shifts[2*i+1],shifts[2*i]]) if shifts is not None
                         else a.bv(args[2].getValue(),64))
                shifted = a.bvshl(word,shift) if mnemonic=="vpsllq" else a.bvlshr(word,shift)
                result.extend([a.extract(31,0,shifted),a.extract(63,32,shifted)])
        elif mnemonic=="vpsrld":
            result=[a.bvlshr(v,a.bv(args[2].getValue(),32)) for v in words(m,args[1].getName())]
        elif mnemonic=="vpslld":
            result=[v<<args[2].getValue() for v in words(m,args[1].getName())]
        elif mnemonic=="vbroadcastf128":
            result=memory(args[1],16)*2
        elif mnemonic == "vpmuludq":
            if multiply is None:
                raise ValueError("unexpected multiplication")
            result = []
            factors = zip(words(m,args[1].getName())[::2], memory(args[2],32)[::2])
            for y, x in factors:
                term = multiply(x,y)
                result.extend([a.extract(31,0,term), a.extract(63,32,term)])
                products += 1
        elif mnemonic == "vzeroupper":
            for i in range(16):
                name = f"ymm{i}"
                vector(m,name,words(m,name)[:4]+[a.bv(0,32)]*4)
            pc = nxt
            steps += 1
            continue
        else:
            m.setreg("rip",pc)
            if mnemonic in ("push","pop","ret","call"):
                m.get("rsp")
            if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
                raise ValueError(f"unsupported {ins}")
            for accesses, spans in (
                (ins.getLoadAccess(), reads),
                (ins.getStoreAccess(), writes),
            ):
                for cell,_ in accesses:
                    address=cell.getLeaAst()
                    if address is None and mnemonic not in ("push","pop","ret","call"):
                        raise ValueError("missing effective address")
                    addr=m.fixed(address) if address is not None else cell.getAddress()
                    if not any(lo<=addr and addr+cell.getSize()<=hi for lo,hi in spans):
                        raise ValueError(f"unexpected memory access at {pc:#x}")
            pc=m.get("rip")
            steps += 1
            continue
        if args[0].getSize()!=32:
            raise ValueError("unexpected vector destination")
        vector(m,args[0].getName(),result)
        pc = nxt
        steps += 1
    if pc!=stop:
        raise ValueError("instruction bound exceeded")
    return steps, products


def product(raw, machine=None):
    if machine is None:
        m=Machine(raw)
        x_base,y_base,dest,sp,stop=STATE,RIGHT,OUTPUT,STACK,STOP
        for name,value in (("rdi",dest),("rsi",x_base),("rdx",y_base),("rsp",sp)):
            m.setreg(name,value)
        m.put(sp,8,stop)
    else:
        m=machine
        x_base,y_base,dest,sp=(m.get(name) for name in ("rsi","rdx","rdi","rsp"))
        stop=m.fixed(m.mem(sp,8))
    a=m.a
    saved = [getattr(m.r,name) for name in ("rbp","rbx","r12","r13","r14","r15")]
    before = [a.variable(m.cpu.symbolizeRegister(reg)) for reg in saved]
    for offset in range(-600,0,8):
        m.cpu.symbolizeMemory(MemoryAccess(sp+offset,8))
    for i in range(16):
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r,f"ymm{i}")))
    def symbol(n):
        variable = m.cpu.newSymbolicVariable(32)
        node = a.variable(variable)
        m.cpu.setConcreteVariableValue(variable, n)
        return node

    # Treat precomputed 5*r_i as independent inputs here. The key preparation
    # proof supplies their actual values before using the resulting identity.
    right = [symbol(i+101) for i in range(9)]
    packed=right[:5]+right[6:]+[right[5]]*8
    left=packed[:8] if x_base==y_base else [symbol(i+1) for i in range(8)]
    indices={word.evaluate():i for i,word in enumerate(left)}
    for base, values in ((x_base,left), (y_base,packed)):
        for i, word in enumerate(values):
            m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(word),MemoryAccess(base+4*i,4))
    # Each symbol represents the exact 32x32->64 product of its named factors.
    # All subsequent sums must hold even with these products independently chosen.
    terms = {}
    for i in range(8):
        for j in range(9):
            terms[i,j] = a.variable(m.cpu.newSymbolicVariable(64))

    def multiply(x, y):
        i, j = indices.get(x.evaluate(),-1), y.evaluate()-101
        if (i,j) not in terms:
            raise ValueError("unknown multiplication factor")
        equal(m,[x,y],[left[i],right[j]],"multiplication factor")
        return terms[i,j]

    steps, products = execute(m,ENTRY,stop,((ENTRY,END),(0x576d0,0x57850)),
                              ((x_base,x_base+32),(y_base,y_base+64),(sp-600,sp+8)),
                              ((dest,dest+64),(sp-600,sp)),multiply)
    if m.get("rsp")!=sp+8 or m.get("rax")!=dest:
        raise ValueError("incorrect return")
    equal(m,[m.cpu.getRegisterAst(reg) for reg in saved],before,"callee-saved register")
    expected=[]
    for k in range(5):
        total=a.bv(0,64)
        for i in range(5):
            j=(k-i)%5
            # Slots 5..8 are 5*r1 through 5*r4.
            slot=j if i+j<5 else 4+j
            total=total+terms[i,slot]
        expected.append(total)
    equal(m,[m.mem(dest+8*k,8) for k in range(5)],expected,"folded coefficient")
    return dict(instructions=steps, products=products, checked_coefficients=5)


def verify(raw):
    report=product(raw)
    base=1<<26
    prime=(1<<130)-5
    max_coefficients=[]
    for k in range(5):
        maximum=0
        for i in range(5):
            j=(k-i)%5
            weight=1 if i+j<5 else 5
            if (base**(i+j)-weight*base**k)%prime:
                raise ValueError("folding changed a monomial modulo the prime")
            maximum+=weight*((1<<32)-1)*((1<<27)-1)
        if maximum>=1<<64:
            raise ValueError("coefficient may overflow its lane")
        max_coefficients.append(maximum)
    rejected=[]
    for addr,old,new in ((0x57aef,4,3),(0x57745,0x42,0x43)):
        if raw[addr]!=old:
            raise ValueError("unexpected mutation site")
        changed=bytearray(raw)
        changed[addr]=new
        try:
            product(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith("folded coefficient"):
                raise
            rejected.append(hex(addr))
        else:
            raise ValueError("accepted altered limb product")
    report.update(max_coefficients=max_coefficients,rejected_mutations=rejected)
    return report
