"""Check the measured radix-2^51 field product and carry bounds."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction, OPCODE
from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, step
from noise_split import KEY, start
from sha256_digest import store, word
from snow_sha256 import returned
from x25519_affine import MUL, PRIME

RADIX = 1 << 51
MAX_LIMB = (1 << 54)-1
# Left limb indices in the order accumulated by the measured code.
ORDER = ((0,4,3,2,1),(4,0,3,2,1),(4,0,3,2,1),(4,0,3,2,1),(0,4,3,2,1))
CARRIES = {0x59f29:("r10","r14"),0x59f63:("rbx","rsi"),0x59fa4:("r12","r8"),
           0x59fde:("rbp","r11"),0x5a00a:("rdx","rax")}


# Each checkpoint follows an ADD/ADC pair. Forgetting the checked partial
# sum here keeps the next carry query independent of all earlier additions.
PARTIALS = {0x59d5b:("r11","rbx"),0x59d82:("r9","r14"),0x59d98:("r11","rbx")}
for addresses, pair in (
    ((0x59f38,0x59f42,0x59f4c,0x59f5c),("rbx","rsi")),
    ((0x59f7f,0x59f89,0x59f93,0x59f9d),("r12","r8")),
    ((0x59fb6,0x59fc0,0x59fca,0x59fd4),("rbp","r11")),
    ((0x59fed,0x59ff5,0x59ffd,0x5a003),("rdx","rax"))):
    PARTIALS.update(dict.fromkeys(addresses,pair))


def bounds():
    carry = 0
    maxima = []
    for k, order in enumerate(ORDER):
        if sorted(order) != list(range(5)):
            raise ValueError("incomplete convolution")
        maximum = carry
        for i in order:
            j = (k-i)%5
            weight = 19 if i+j>=5 else 1
            if (RADIX**(i+j)-weight*RADIX**k)%PRIME or weight*MAX_LIMB >= 1<<64:
                raise ValueError("invalid folded term")
            maximum += weight*MAX_LIMB**2
        carry = maximum//RADIX
        if maximum >= 1<<128 or carry >= 1<<64:
            raise ValueError("coefficient exceeds machine width")
        maxima.append(maximum)
    folded = RADIX-1 + 19*carry
    if folded >= 1<<64 or RADIX-1 + folded//RADIX >= 2*RADIX:
        raise ValueError("final fold exceeds output bound")
    return maxima


def product(raw):
    m,saved = start(raw)
    a = m.a
    for name in ("rax","r8","r9","r10","r11","rcx","cf","of","sf","zf","af","pf"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    for offset in range(0,40,8):
        word(m,OUTPUT+offset,8)
    right = KEY+0x100
    m.setreg("rsi",KEY)
    m.setreg("rdx",right)
    scratch = ((STACK-0x140,STACK),(OUTPUT,OUTPUT+40))
    for address in range(STACK-0x140,STACK,8):
        word(m,address,8)
    def fresh(bits):
        return a.variable(m.cpu.newSymbolicVariable(bits))
    xs,ys = [],[]
    for i in range(5):
        for base,limbs,tag in ((KEY,xs,10+i),(right,ys,100+i)):
            var = m.cpu.newSymbolicVariable(54)
            limb = a.zx(10,a.variable(var))
            m.cpu.setConcreteVariableValue(var,tag)
            store(m,base+8*i,limb)
            limbs.append(limb)
    products = {}
    digits = []
    maxima = bounds()
    partial = None
    count = 0
    pc = MUL
    while pc != RETURN:
        if not MUL <= pc < 0x5a055:
            raise ValueError("unexpected multiplication control flow")
        ins = Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        if ins.getType() == OPCODE.X86.MUL:
            [op] = ins.getOperands()
            if op.getSize()!=8:
                raise ValueError("unexpected product width")
            if hasattr(op,"getName"):
                rhs = reg(m,op.getName())
            else:
                if op.getIndexRegister().getName()!="unknown":
                    raise ValueError("indexed product operand")
                addr = (m.get(op.getBaseRegister().getName())+op.getDisplacement().getValue())%(1<<64)
                rhs = m.mem(addr,8)
            lhs = reg(m,"rax")
            if 10 <= rhs.evaluate() < 15:
                lhs,rhs = rhs,lhs
            # Tags suggest the factor indices. The solver checks both identities.
            i = lhs.evaluate()-10
            scaled = rhs.evaluate()>=1900
            j = rhs.evaluate()//(19 if scaled else 1)-100
            if not (0<=i<5 and 0<=j<5 and scaled==(i+j>=5)) or (i,j) in products:
                raise ValueError("invalid product factor")
            equal(m,[lhs,rhs],[xs[i],ys[j]*(19 if scaled else 1)],"product factor")
            pc = step(m,pc,scratch)
            # Generalize the exact MUL result to an independent 128-bit term.
            term = fresh(128)
            products[i,j] = term
            set_reg(m,"rax",a.extract(63,0,term))
            set_reg(m,"rdx",a.extract(127,64,term))
            continue
        if pc in PARTIALS or pc in CARRIES:
            k = len(digits)
            hi,lo = (PARTIALS if pc in PARTIALS else CARRIES)[pc]
            order = ORDER[k]
            if partial is None:
                i = order[0]
                partial = products[i,(k-i)%5]
                count = 1
            if count < 5:
                i = order[count]
                term = products[i,(k-i)%5]
            elif count==5 and k:
                term = a.zx(64,carry)
            else:
                raise ValueError("extra coefficient addition")
            count += 1
            equal(m,[a.concat([reg(m,hi),reg(m,lo)])],[partial+term],"folded coefficient")
            if pc in PARTIALS:
                partial = fresh(128)
                set_reg(m,lo,a.extract(63,0,partial))
                set_reg(m,hi,a.extract(127,64,partial))
                pc = step(m,pc,scratch)
                continue
            if count != 5+int(k!=0):
                raise ValueError("missing coefficient addition")
            partial = None
            # The nonnegative integer coefficient is bounded by maxima[k].
            bits = maxima[k].bit_length()
            total = a.zx(128-bits,fresh(bits))
            set_reg(m,lo,a.extract(63,0,total))
            set_reg(m,hi,a.extract(127,64,total))
            digits.append(a.zx(13,a.extract(50,0,total)))
            carry = a.extract(114,51,total)
            pc = step(m,pc,scratch)
            equal(m,[reg(m,hi)],[carry],"base-2^51 carry")
            continue
        pc = step(m,pc,scratch)
    if len(products)!=25 or len(digits)!=5:
        raise ValueError("incomplete field multiplication")
    fold = digits[0]+carry*19
    expected = [fold & (RADIX-1),digits[1]+a.bvlshr(fold,a.bv(51,64)),*digits[2:]]
    equal(m,[m.mem(OUTPUT+8*i,8) for i in range(5)],expected,"final field fold")
    if m.get("rax")!=OUTPUT:
        raise ValueError("incorrect field return pointer")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    parent=HERE/"x25519-affine-evidence.json"
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    product(raw)
    rejected=[]
    for addr,label in ((0x59d17,"invalid product factor"),(0x59f2d,"base-2^51 carry"),(0x5a039,"final field fold")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            product(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered field product")
        rejected.append(hex(addr))
    sources=("x25519_field_mul.py",parent.name,"x25519_affine.py","chacha_block.py","chacha_bulk.py",
             "noise_split.py","entropy.py","sha256_digest.py","snow_sha256.py","decrypt_decision.py")
    print(json.dumps(dict(service_sha256=digest,input_limb_bits=54,coefficient_maxima=bounds(),
                          rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
