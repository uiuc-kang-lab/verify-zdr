"""Prove the measured final tag from a five-limb Poly1305 accumulator."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction, MemoryAccess, EXCEPTION
from chacha_block import HERE, Machine, STATE, OUTPUT, STACK, equal, words, vector
from poly1305_product import execute

START, END = 0x566e5, 0x568bd
CARRY = 0x578d0
TABLE = (0x990080, 0x990120)
FRAME = STACK-8


def simd(m, op, args, nxt, reads):
    a = m.a
    def lanes(operand):
        if hasattr(operand,"getName"):
            val=m.cpu.getRegisterAst(operand)
        else:
            if operand.getBaseRegister() not in (m.r.rip,m.r.rsp) or operand.getIndexRegister().getName()!="unknown":
                raise ValueError("unexpected table operand")
            base=nxt if operand.getBaseRegister()==m.r.rip else m.get("rsp")
            addr=(base+operand.getDisplacement().getValue())%(1<<64)
            if not any(lo<=addr<=hi-32 for lo,hi in reads):
                raise ValueError("unexpected vector table")
            val=m.mem(addr,32)
        return [a.extract(i+31,i,val) for i in range(0,val.getBitvectorSize(),32)]
    src=lanes(args[1])
    if op=="vpblendd":
        rhs=lanes(args[2])
        result=[rhs[i] if args[3].getValue()&(1<<i) else src[i] for i in range(8)]
    elif op=="vpaddq":
        rhs=lanes(args[2])
        result=[]
        for i in range(0,8,2):
            v=a.concat([src[i+1],src[i]])+a.concat([rhs[i+1],rhs[i]])
            result.extend([a.extract(31,0,v),a.extract(63,32,v)])
    elif op=="vpermd":
        rhs=lanes(args[2])
        result=[rhs[m.fixed(x)&7] for x in src]
    elif op in ("vpsllvd","vpsrlvd"):
        shift=a.bvshl if op=="vpsllvd" else a.bvlshr
        result=[shift(x,n) for x,n in zip(src,lanes(args[2]))]
    elif op=="vpermq":
        mask=args[2].getValue()
        result=[src[2*((mask>>(2*(i//2)))&3)+i%2] for i in range(8)]
    elif op=="vextracti128":
        j=4*(args[2].getValue()&1)
        result=src[j:j+4]+[a.bv(0,32)]*4
    elif op=="vpbroadcastd":
        result=[src[0]]*8
    elif op=="vpsrld":
        result=[a.bvlshr(x,a.bv(args[2].getValue(),32)) for x in src]
    else:
        result=[]
        for i in range(0,8,2):
            v=a.bvlshr(a.concat([src[i+1],src[i]]),a.bv(args[2].getValue(),64))
            result.extend([a.extract(31,0,v),a.extract(63,32,v)])
    vector(m,args[0].getName().replace("xmm","ymm"),result)


def check(raw):
    m = Machine(raw)
    a = m.a

    def fresh(size):
        return a.variable(m.cpu.newSymbolicVariable(size))

    for offset in range(-512,160,8):
        m.cpu.symbolizeMemory(MemoryAccess(FRAME+offset,8))
    for i in range(16):
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r,f"ymm{i}")))
    for name in ("rax","rbp","rcx","rdx","rdi","r8","r9","r10","r11","r12","r13","r14","r15"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    widths = (27,)*5
    limbs = [fresh(width) for width in widths]
    vector(m, "ymm0", [a.zx(32-w,x) for w,x in zip(widths,limbs)]+[fresh(32) for _ in range(3)])
    pad = [fresh(32) for _ in range(4)]
    for i, word in enumerate(pad):
        cell = MemoryAccess(STATE+0x140+8*i, 8)
        m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(a.zx(32,word)), cell)
    for lo, hi in (TABLE, (0x4ab6f0,0x4ab6f4)):
        m.cpu.setConcreteMemoryAreaValue(lo, raw[lo:hi])
    m.setreg("rsp", FRAME)
    m.setreg("rsi", STATE)
    m.setreg("rbx", OUTPUT)
    reads = (TABLE,(0x4ab6f0,0x4ab6f4),(STATE+0x140,STATE+0x160),(FRAME-512, FRAME+160))
    writes = ((FRAME-512,FRAME+160),(OUTPUT,OUTPUT+16))
    pc, calls, count = START, 0, 0
    while pc < END:
        m.setreg("rip", pc)
        ins = Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op = ins.getDisassembly().split()[0]
        args = ins.getOperands()
        nxt = pc+ins.getSize()
        if op == "call":
            if m.step(pc)!=CARRY:
                raise ValueError("unexpected carry target")
            steps,_ = execute(m,CARRY,nxt,((CARRY,0x57a8d),(0x57690,0x57850)),reads,writes)
            calls += 1
            count += steps
        elif op=="vzeroupper":
            for i in range(16):
                name=f"ymm{i}"
                vector(m,name,words(m,name)[:4]+[a.bv(0,32)]*4)
        elif op in ("vpblendd","vpaddq","vpermd","vpsllvd","vpsrlvd","vpermq",
                    "vpsrld","vpsrlq","vpbroadcastd","vextracti128"):
            simd(m,op,args,nxt,reads)
        elif op == "vshufps":
            lhs, rhs = [m.cpu.getRegisterAst(reg) for reg in args[1:3]]
            mask = args[3].getValue()
            result = []
            for i in range(4):
                bit = 32*((mask>>(2*i))&3)
                result.append(a.extract(bit+31,bit,lhs if i<2 else rhs))
            vector(m,args[0].getName().replace("xmm","ymm"),result+[a.bv(0,32)]*4)
        else:
            if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
                raise ValueError(f"unsupported {ins}")
            if m.get("rip")!=nxt:
                raise ValueError("unexpected finalizer control flow")
            for accesses, spans in ((ins.getLoadAccess(), reads),(ins.getStoreAccess(),writes)):
                for cell,_ in accesses:
                    addr = m.fixed(cell.getLeaAst())
                    if not any(lo<=addr<=hi-cell.getSize() for lo,hi in spans):
                        raise ValueError("unexpected finalizer address")
        count += 1
        pc = nxt
    if pc!=END or calls!=9 or m.get("rsp")!=FRAME:
        raise ValueError("wrong finalizer path")
    # The uncarried integer fits in 132 bits. Replacing 2^130 by 5
    # leaves a value below 2*p, so one subtraction gives its least residue.
    total = sum((a.zx(132-widths[i],x) << (26*i) for i,x in enumerate(limbs)),a.bv(0,132))
    folded = a.zx(2,a.extract(129,0,total))+5*a.zx(130,a.extract(131,130,total))
    p = a.bv((1<<130)-5,132)
    residue = a.ite(a.bvuge(folded,p),folded-p,folded)
    tag = a.extract(127,0,residue)+a.concat(list(reversed(pad)))
    valid=a.bvult(total,p*2)
    for i in range(4):
        expected=a.extract(32*i+31,32*i,tag)
        actual=m.mem(OUTPUT+4*i,4)
        equal(m,[a.ite(valid,actual,expected)],[expected],"final tag")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw = parser.parse_args().service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    count = check(raw)
    inputs = {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
              ("poly1305_tag.py","poly1305_product.py","chacha_block.py","entropy.py")}
    changed = bytearray(raw)
    changed[0x4ab6f0] ^= 1
    try:
        check(bytes(changed))
    except ValueError as exc:
        if not str(exc).startswith("final tag word"):
            raise
    else:
        raise ValueError("accepted incorrect reduction constant")
    print(json.dumps(dict(service_sha256=digest,inputs_sha256=inputs,instructions=count,accumulator_limb_bits=[27]*5,integer_upper_bound_exclusive="2*p",
                          additive_key_bits=128,rejected_reduction_mutation="0x4ab6f0"),indent=2))
