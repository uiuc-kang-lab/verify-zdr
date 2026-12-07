"""Verify the measured repeated-squaring loop for positive 32-bit counts."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction, OPCODE
from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run, step, branch
from noise_split import KEY, start
from sha256_digest import word
from snow_sha256 import returned
from x25519_affine import SQUARE, affine
from x25519_field_mul import RADIX, bounds

LOOP, DEC, BRANCH, EXIT = 0x58280, 0x5844b, 0x5844d, 0x58453
FRAME = STACK-48
LIMBS = ("r11","r10","rdi","rcx","rsi")
REGION = ((SQUARE,0x58476),)
# Each cyclic coefficient has two cross terms counted twice and one diagonal.
CROSS = ((0x582c8,"r8","r9"),(0x58302,"rbx","r15"),(0x58342,"r14","r13"),
         (0x5838c,"r12","rbp"),(0x583c6,"rdx","rax"))
FINISH = (0x582d6,0x58312,0x58354,0x5839e,0x583d8)
SHIFT = ((0x583d8,"r8","r9"),(0x583e4,"rbx","r8"),(0x58400,"r14","rbx"),
         (0x58412,"r12","r14"),(0x5841e,"rdx","r12"))


def control(raw):
    m,saved = start(raw)
    a = m.a
    m.setreg("rsi",KEY)
    count = a.variable(m.cpu.symbolizeRegister(m.r.rdx))
    before = [word(m,KEY+i*8,8) for i in range(5)]
    run(m,SQUARE,LOOP,REGION,((FRAME-8,STACK),))
    equal(m,[reg(m,r) for r in LIMBS]+[reg(m,"rdx")],before+[count],"square entry")
    if m.get("rsp")!=FRAME or m.fixed(m.mem(FRAME-8,8))!=OUTPUT:
        raise ValueError("square stack frame")
    # At the end of any round the five output limbs are in the loop-input registers.
    after = [a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in LIMBS]
    if step(m,DEC,())!=BRANCH:
        raise ValueError("square loop branch address")
    n = a.extract(31,0,count)
    equal(m,[reg(m,"edx")],[n-1],"squaring count decrement")
    branch(m,BRANCH,n!=a.bv(1,32),LOOP,EXIT,(),"square loop continuation")
    run(m,EXIT,RETURN,REGION,((OUTPUT,OUTPUT+40),))
    equal(m,[m.mem(OUTPUT+i*8,8) for i in range(5)],after,"square output")
    if m.get("rax")!=OUTPUT:
        raise ValueError("square return pointer")
    returned(m,saved)


def round_body(raw):
    m,_ = start(raw)
    a = m.a
    m.setreg("rsp",FRAME)
    def fresh(bits):
        return a.variable(m.cpu.newSymbolicVariable(bits))
    def install(hi,lo,total):
        set_reg(m,hi,a.extract(127,64,total))
        set_reg(m,lo,a.extract(63,0,total))
    for name in ("rax","rbx","rbp","r8","r9","r12","r13","r14","r15","cf","of","zf","sf","af","pf"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    count = a.variable(m.cpu.symbolizeRegister(m.r.rdx))
    scratch = ((FRAME-0x30,FRAME-8),)
    for off in range(-0x30,-8,8):
        word(m,FRAME+off,8)
    limbs = []
    for i,name in enumerate(LIMBS):
        v = m.cpu.newSymbolicVariable(54)
        limb = a.zx(10,a.variable(v))
        m.cpu.setConcreteVariableValue(v,10+i)
        set_reg(m,name,limb)
        limbs.append(limb)
    terms = {}
    coefficients = []
    digits = []
    maxima = bounds()
    pc = LOOP
    while pc != DEC:
        if not LOOP<=pc<DEC:
            raise ValueError("unexpected square control")
        ins = Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        if ins.getType()==OPCODE.X86.MUL:
            [op] = ins.getOperands()
            if op.getSize()!=8 or not hasattr(op,"getName"):
                raise ValueError("unexpected square multiplication operand")
            factors = [reg(m,"rax"),reg(m,op.getName())]
            indices = []
            weight = 1
            for value in factors:
                scale = 19 if value.evaluate()>=190 else 1
                index = value.evaluate()//scale-10
                if not 0<=index<5:
                    raise ValueError("square factor index")
                equal(m,[value],[limbs[index]*scale],"square factor")
                indices.append(index)
                weight *= scale
            pair = tuple(sorted(indices))
            if weight!=(19 if sum(pair)>=5 else 1) or pair in terms:
                raise ValueError("square product weight")
            pc = step(m,pc,scratch)
            terms[pair] = fresh(128)
            install("rdx","rax",terms[pair])
            continue
        k = len(coefficients)
        if k<5:
            cross_pc,hi,lo = CROSS[k]
            if pc==cross_pc:
                cross_terms = [terms[i,j] for i in range(5) for j in range(i+1,5) if (i+j)%5==k]
                equal(m,[a.concat([reg(m,hi),reg(m,lo)])],[sum(cross_terms)],"square cross terms")
                cross = fresh(128)
                install(hi,lo,cross)
            if pc==FINISH[k]:
                diagonal = next(i for i in range(5) if (2*i)%5==k)
                equal(m,[a.concat([reg(m,hi),reg(m,lo)])],[cross*2+terms[diagonal,diagonal]],
                      "square coefficient")
                coeff = fresh(128)
                coefficients.append(coeff)
                install(hi,lo,coeff)
        k = len(digits)
        if k<5 and pc==SHIFT[k][0]:
            _,hi,lo = SHIFT[k]
            total = coefficients[k] if k==0 else coefficients[k]+a.zx(64,carry)
            equal(m,[a.concat([reg(m,hi),reg(m,lo)])],[total],"square carry addition")
            bits = maxima[k].bit_length()
            bounded = a.zx(128-bits,fresh(bits))
            install(hi,lo,bounded)
            digits.append(a.zx(13,a.extract(50,0,bounded)))
            carry = a.extract(114,51,bounded)
            pc = step(m,pc,scratch)
            equal(m,[reg(m,hi)],[carry],"square radix carry")
            continue
        pc = step(m,pc,scratch)
    if len(terms)!=15 or len(digits)!=5 or m.get("rsp")!=FRAME:
        raise ValueError("incomplete square round")
    fold = digits[0]+carry*19
    expected = [fold & (RADIX-1),digits[1]+a.bvlshr(fold,a.bv(51,64)),*digits[2:]]
    equal(m,[reg(m,r) for r in LIMBS],expected,"square final fold")
    equal(m,[reg(m,"edx")],[a.extract(31,0,count)],"square saved count")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    parent=HERE/"x25519-field-mul-evidence.json"
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    control(raw)
    round_body(raw)
    affine(raw,bounded=True)
    rejected=[]
    for addr,fn,label in ((0x582cc,round_body,"square coefficient"),(0x583dc,round_body,"square radix carry"),
                          (0x5844e,control,"square loop continuation")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            fn(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered field square")
        rejected.append(hex(addr))
    sources=("x25519_field_square.py","x25519_field_mul.py",parent.name,"x25519_affine.py","chacha_block.py",
             "chacha_bulk.py","noise_split.py","entropy.py","sha256_digest.py","snow_sha256.py","decrypt_decision.py")
    print(json.dumps(dict(service_sha256=digest,input_limb_bits=54,count_bits=32,minimum_count=1,bounded_affine=True,
                          rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
