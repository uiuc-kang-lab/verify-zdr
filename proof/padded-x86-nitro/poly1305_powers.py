"""Verify the first four-block transition and its prepared Poly1305 powers."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction, MemoryAccess

from chacha_block import HERE, OUTPUT, STACK, STATE, equal, vector, words
import poly1305_blocks as blocks
import poly1305_init as init
import poly1305_product as product
from poly1305_tag import simd

CONSTANTS = (0xb5340, 0xb5360)


def power_bounds():
    square = init.reduction_bounds()
    maxima = []
    for k in range(5):
        bound = sum(square[i]*square[(k-i)%5]*(1 if i<=k else 5) for i in range(5))
        if bound >= 1<<57:
            raise ValueError("fourth-power coefficient exceeds reduction precondition")
        maxima.append(bound)
    # Each square limb bound also dominates the corresponding clamped limb.
    if min(square)<init.B-1:
        raise ValueError("cube coefficient bound")
    return maxima


def vector_step(m,op,args,nxt):
    a=m.a
    lo,hi=CONSTANTS
    if op=="vpsrlvq":
        source = m.cpu.getRegisterAst(args[1])
        shifts = args[2]
        if hasattr(shifts,"getName"):
            mask = m.cpu.getRegisterAst(shifts)
        else:
            addr = (nxt+shifts.getDisplacement().getValue())%(1<<64)
            if shifts.getBaseRegister()!=m.r.rip or shifts.getIndexRegister().getName()!="unknown" or addr!=0x98fe60:
                raise ValueError("unexpected carry shift operand")
            mask = m.mem(addr,32)
        result=[]
        for bit in range(0,256,64):
            v=a.bvlshr(a.extract(bit+63,bit,source),a.extract(bit+63,bit,mask))
            result.extend([a.extract(31,0,v),a.extract(63,32,v)])
        vector(m,args[0].getName(),result)
    elif op=="vshufps":
        lhs,rhs = [words(m,r.getName()) for r in args[1:3]]
        imm=args[3].getValue()
        result=[(lhs if i%4<2 else rhs)[(i//4)*4+((imm>>(2*(i%4)))&3)] for i in range(8)]
        vector(m,args[0].getName(),result)
    elif op=="vpermpd":
        simd(m,"vpermq",args,nxt,())
    elif op=="vpshufd":
        src=words(m,args[1].getName())
        imm=args[2].getValue()
        vector(m,args[0].getName(),[src[4*(i//4)+((imm>>(2*(i%4)))&3)] for i in range(8)])
    elif op=="vpaddq" and args[0].getSize()==16:
        lhs,rhs=[m.cpu.getRegisterAst(r) for r in args[1:]]
        result=[]
        for bit in (0,64):
            v=a.extract(bit+63,bit,lhs)+a.extract(bit+63,bit,rhs)
            result.extend([a.extract(31,0,v),a.extract(63,32,v)])
        vector(m,args[0].getName().replace("xmm","ymm"),result+[a.bv(0,32)]*4)
    elif op=="vbroadcasti128":
        mem=args[1]
        addr=(nxt+mem.getDisplacement().getValue())%(1<<64)
        if mem.getBaseRegister()!=m.r.rip or mem.getIndexRegister().getName()!="unknown" or addr not in (lo,lo+16):
            raise ValueError("unexpected power shuffle table")
        vector(m,args[0].getName(),[m.mem(addr+4*i,4) for i in range(4)]*2)
    elif op in ("vpbroadcastq","vpbroadcastd"):
        src=m.cpu.getRegisterAst(args[1])
        n=2 if op=="vpbroadcastq" else 1
        vector(m,args[0].getName(),[a.extract(32*i+31,32*i,src) for i in range(n)]*(8//n))
    elif op=="vpslld":
        vector(m,args[0].getName(),[x<<args[2].getValue() for x in words(m,args[1].getName())])
    else:
        return False
    return True


def check(raw, parallel, call_proofs=None):
    m = blocks.setup(raw)
    a = m.a
    lo, hi = CONSTANTS
    m.cpu.setConcreteMemoryAreaValue(lo, raw[lo:hi])
    m.put(STATE,1,0)
    inputs = [m.mem(OUTPUT+i*16,16) for i in range(4)]
    if parallel:
        blocks.entry(m,OUTPUT)
        pc = 0x55a2d
        count = blocks.run(m,0x55790,pc)
    else:
        count = 0
        pc = 0x554db
        for i in range(4):
            blocks.entry(m,OUTPUT+16*i)
            count += blocks.run(m,0x551e0,blocks.RETURN if i<3 else pc,
                                ((STATE+0x1e0,STATE+0x228),))
    frame = m.get("rsp")
    original = [m.mem(STATE+0x160+4*i,4) for i in range(16)]
    squared = [m.mem(STATE+0x1a0+4*i,4) for i in range(5)]
    powers = []
    while pc != blocks.RETURN:
        if count>400 or not (0x554db<=pc<0x5575b or 0x55a2d<=pc<0x55cad):
            raise ValueError("unexpected first group path")
        ins = Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        args = ins.getOperands()
        op = ins.getDisassembly().split()[0]
        nxt = pc+ins.getSize()
        if op=="call":
            expected_right = STATE+(0x160 if not powers else 0x1a0)
            if (len(powers)>=2 or m.get("rsp")!=frame or
                    [m.get(reg) for reg in ("rdi","rsi","rdx")]!=[frame,STATE+0x1a0,expected_right] or
                    m.step(pc)!=product.ENTRY):
                raise ValueError("incorrect group multiplier call")
            if call_proofs is not None:
                # Instantiate the multiplier proof at the actual ABI addresses
                # in a separate context, preserving the caller's symbolic state.
                callee = product.Machine(raw)
                for reg in ("rdi","rsi","rdx","rsp"):
                    callee.setreg(reg,m.get(reg))
                callee.put(m.get("rsp"),8,nxt)
                call_proofs.append(product.product(raw,callee))
            # The product theorem supplies the five folded coefficients here.
            # Its destination contains eight words, of which three are spare.
            coeff = []
            for i in range(8):
                width = 57 if i<5 else 64
                value = a.variable(m.cpu.newSymbolicVariable(width))
                cell = MemoryAccess(frame+8*i,8)
                m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(a.zx(64-width,value)),cell)
                coeff.append(a.zx(128-width,value))
            reduced = init.reduce(coeff[:5],lambda x: (x & (init.B-1),a.bvlshr(x,a.bv(26,128))))
            powers.append([a.extract(31,0,x) for x in reduced])
            if m.ret()!=nxt:
                raise ValueError("unexpected group multiplier return")
            for i in range(16):
                m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r,f"ymm{i}")))
        elif vector_step(m,op,args,nxt):
            pass
        else:
            stop=blocks.RETURN if op=="ret" else nxt
            blocks.run(m,pc,stop,((STATE,STATE+0x140),))
            nxt=stop
        pc=nxt
        count+=1
    if len(powers)!=2 or m.get("rsp")!=STACK+8:
        raise ValueError("group initialization did not return")
    cube,fourth=powers
    slots=((0x20,original),(0x60,cube+[squared[i] for i in (1,3,4)]),
           (0x80,fourth+[squared[i] for i in (0,2,4)]),
           (0xa0,fourth+[5*x for x in fourth[2:]]+[5*fourth[1]]*8))
    for off, expected in slots:
        equal(m,[m.mem(STATE+off+4*i,4) for i in range(len(expected))],expected,f"group power {off:#x}")
    for i, block in enumerate(inputs):
        offsets=(0xe0,0x100,0xe4,0x104,0x120)
        equal(m,[m.mem(STATE+off+8*i,4) for off in offsets],blocks.limbs(m,block,True),"initial lane")
    equal(m,[m.mem(STATE),m.mem(STATE+0x220,8),m.mem(STATE+0x228)],
          [a.bv(1,8),a.bv(0,64),a.bv(0,8)],"group state flags")
    return count


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    calls = []
    result = dict(service_sha256=digest, coefficient_maxima=power_bounds(),
                  buffered_instructions=check(raw,False,calls), direct_instructions=check(raw,True,calls),
                  multiplier_calls=calls)
    changed = bytearray(raw)
    if changed[0x55b5d]!=2:
        raise ValueError("unexpected fourth-power carry shift")
    changed[0x55b5d]=1
    try:
        check(bytes(changed),True)
    except ValueError as exc:
        if not str(exc).startswith("group power"):
            raise
    else:
        raise ValueError("accepted incorrect fourth power")
    result["rejected_carry_mutation"]="0x55b5d"
    result["inputs_sha256"]={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
        ("poly1305_powers.py","poly1305_blocks.py","poly1305_init.py","poly1305_product.py",
         "poly1305_tag.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
