"""Check the measured Montgomery differential addition and doubling instructions."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction
from chacha_bulk import reg, set_reg
from chacha_block import HERE, STACK, equal
from decrypt_decision import RETURN, run, step
from noise_split import start
from sha256_digest import store, word
from snow_sha256 import returned
from x25519_adapter import DOUBLE
from x25519_affine import MUL, SQUARE, PRIME, field
from x25519_field_mul import RADIX


def differential(raw):
    m,saved = start(raw)
    a = m.a
    frame = STACK-0x358
    points = STACK+8+0x10
    base = STACK+8+0x150
    m.setreg("rdi",points)
    m.setreg("rsi",points+80)
    m.setreg("rdx",base)
    for lo,hi in ((0xb53a0,0xb53d0),(0x990770,0x990798)):
        m.cpu.setConcreteMemoryAreaValue(lo,raw[lo:hi])
    for addr in range(frame-8,STACK,8):
        word(m,addr,8)
    def fresh(address,base_coordinate=False):
        limbs = []
        for i in range(5):
            bits = 52 if i==1 and not base_coordinate else 51
            value = a.zx(64-bits,a.variable(m.cpu.newSymbolicVariable(bits)))
            store(m,address+8*i,value)
            limbs.append(value)
        return limbs
    x,z,y,w = [fresh(points+offset) for offset in (0,40,80,120)]
    u = fresh(base,True)
    pc = DOUBLE
    regions = ((DOUBLE,0x5af0b),)
    stores = ((frame-8,STACK),(points,points+160))
    def advance(target):
        nonlocal pc
        while pc!=target:
            if not DOUBLE<=pc<0x5af0b:
                raise ValueError("unexpected round control")
            if pc not in (0x5abef,0x5ae1a):
                following = step(m,pc,stores)
                if following<=pc and following!=target:
                    raise ValueError("unexpected round branch")
                pc = following
                continue
            # Triton lacks the floating-point shuffle opcodes used here as bit moves.
            ins = Instruction(pc,raw[pc:pc+15])
            m.cpu.disassembly(ins)
            dest,other,imm = ins.getOperands()
            opcode,width = ("shufps",32) if pc==0x5abef else ("shufpd",64)
            if ins.getDisassembly().split()[0]!=opcode or dest.getSize()!=16 or other.getSize()!=16:
                raise ValueError("round shuffle opcode")
            lhs = reg(m,dest.getName())
            if hasattr(other,"getName"):
                rhs = reg(m,other.getName())
            else:
                if other.getBaseRegister().getName()!="rsp" or other.getIndexRegister().getName()!="unknown":
                    raise ValueError("round shuffle operand")
                rhs = m.mem(m.get("rsp")+other.getDisplacement().getValue(),16)
            lanes = 128//width
            bits = 2 if lanes==4 else 1
            selected = []
            for n in range(lanes):
                index = (imm.getValue()>>(bits*n)) & (lanes-1)
                selected.append(a.extract(width*(index+1)-1,width*index,lhs if n<lanes//2 else rhs))
            parent = m.cpu.getParentRegister(dest)
            upper = a.extract(parent.getBitSize()-1,128,reg(m,parent.getName()))
            set_reg(m,parent.getName(),a.concat([upper,*reversed(selected)]))
            pc += ins.getSize()

    def call(target,left,right=None):
        nonlocal pc
        advance(target)
        dest = m.get("rdi")
        buffers = [dest,m.get("rsi")]
        operands = [left]
        if target==MUL:
            buffers.append(m.get("rdx"))
            operands.append(right)
        elif m.get("edx")!=1:
            raise ValueError("round squaring count")
        if not frame<=dest<=STACK-48-40:
            raise ValueError("round scratch result address")
        for address,operand in zip(buffers[1:],operands):
            equal(m,field(m,address),operand,"round field operands")
            equal(m,[a.extract(63,54,v) for v in operand],[a.bv(0,10)]*5,"round field bound")
        buffers.sort()
        if (any(x!=0x990770 and x<m.get("rsp")+8 for x in buffers)
                or any(y-x<40 for x,y in zip(buffers,buffers[1:]))):
            raise ValueError("overlapping round buffers")
        for addr in range(m.get("rsp")-(0x140 if target==MUL else 0x60),m.get("rsp"),8):
            word(m,addr,8)
        result = fresh(dest)
        pc = m.ret()
        return result

    def plus(left,right):
        return [x+y for x,y in zip(left,right)]

    def minus(left,right):
        # Add 16p limbwise before subtraction and carry the high parts once.
        bias = [16*(RADIX-19)]+[16*(RADIX-1)]*4
        if sum(v*RADIX**i for i,v in enumerate(bias))!=16*PRIME:
            raise ValueError("incorrect subtraction bias")
        values = [x+c-y for x,c,y in zip(left,bias,right)]
        high = [a.bvlshr(v,a.bv(51,64)) for v in values]
        return [(v & (RADIX-1))+(19*high[4] if i==0 else high[i-1]) for i,v in enumerate(values)]

    A,B = plus(x,z),minus(x,z)
    C,D = plus(y,w),minus(y,w)
    AA,BB = call(SQUARE,A),call(SQUARE,B)
    E = minus(AA,BB)
    DA,CB = call(MUL,A,D),call(MUL,B,C)
    sum_x = call(SQUARE,plus(DA,CB))
    difference_squared = call(SQUARE,minus(DA,CB))
    factor = [a.bv(v,64) for v in (121666,0,0,0,0)]
    scaled = call(MUL,factor,E)
    double_x = call(MUL,AA,BB)
    double_z = call(MUL,E,plus(BB,scaled))
    sum_z = call(MUL,u,difference_squared)
    run(m,pc,RETURN,regions,stores)
    for i,expected in enumerate((double_x,double_z,sum_x,sum_z)):
        equal(m,field(m,points+i*40),expected,"projective round output")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    parent=HERE/"x25519-field-square-evidence.json"
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    differential(raw)
    rejected=[]
    for addr,label in ((0x990770,"round field operands"),(0x5a987,"round field operands"),
                       (0x5ae87,"projective round output")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            differential(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered differential round")
        rejected.append(hex(addr))
    sources=("x25519_differential.py","x25519_field_square.py","x25519_field_mul.py",parent.name,
             "x25519_affine.py","x25519_adapter.py","chacha_block.py","chacha_bulk.py","noise_split.py",
             "entropy.py","sha256_digest.py","snow_sha256.py","decrypt_decision.py")
    print(json.dumps(dict(service_sha256=digest,field_calls=10,rejected_mutations=rejected,
                          inputs_sha256={s:hashlib.sha256((HERE/s).read_bytes()).hexdigest()
                                         for s in sources}),indent=2))
