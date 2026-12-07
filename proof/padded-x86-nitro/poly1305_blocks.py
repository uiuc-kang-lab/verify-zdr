"""Verify block buffering and radix conversion at the measured AVX2 entry points."""
import argparse
import hashlib
import json
from pathlib import Path
from collections import Counter

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, STATE, OUTPUT, STACK, equal, vector, words
from poly1305_tag import simd

RETURN = 0x60000000
TABLES = ((0x4ab6e8, 0x4ab6ec), (0xbaa58, 0xbaa60), (0xbaa60, 0xbaa68), (0x4ab6ec, 0x4ab6f0), (0x98fd20, 0x990000))
STACK_SPAN = (STACK-512, STACK+8)


def setup(raw):
    m = Machine(raw)
    for lo, hi in TABLES:
        m.cpu.setConcreteMemoryAreaValue(lo, raw[lo:hi])
    for addr, size in ((STATE, 0x240), (OUTPUT, 64), (STACK-512, 512)):
        for off in range(0, size, 8):
            m.cpu.symbolizeMemory(MemoryAccess(addr+off, 8))
    for i in range(16):
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r, f"ymm{i}")))
    m.put(STATE+0x220, 8, 0)
    m.put(STATE+0x228, 1, 0)
    return m


def entry(m, block, partial=False):
    m.put(STACK, 8, RETURN)
    m.setreg("rsp", STACK)
    m.setreg("rdi", STATE)
    m.setreg("rsi", block)
    m.setreg("edx", int(partial))


def run(m, start, stop, state_writes=(), multiply=None, add=None):
    reads = (*TABLES, STACK_SPAN, (OUTPUT, OUTPUT+64), (STATE, STATE+0x240))
    writes = (STACK_SPAN, *state_writes)
    pc = start
    for step in range(150):
        if pc == stop:
            return step
        if not (0x551e0 <= pc < 0x56936):
            raise ValueError("unexpected block path")
        m.setreg("rip", pc)
        ins = Instruction(pc, m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op = ins.getDisassembly().split()[0]
        args = ins.getOperands()
        nxt = pc+ins.getSize()
        if op == "vpaddq" and add is not None:
            lhs, rhs = [m.cpu.getRegisterAst(reg) for reg in args[1:3]]
            result = []
            for bit in range(0,256,64):
                total = add(m.a.extract(bit+63,bit,lhs),m.a.extract(bit+63,bit,rhs))
                result.extend([m.a.extract(31,0,total),m.a.extract(63,32,total)])
            vector(m,args[0].getName(),result)
        elif op in ("vpermq", "vpsrlq", "vpblendd", "vpsllvd", "vpsrlvd", "vpermd", "vpaddq"):
            simd(m, op, args, nxt, reads)
        elif op == "vpmuludq":
            if multiply is None:
                raise ValueError("unexpected widening multiply")
            lhs = words(m, args[1].getName())[::2]
            if hasattr(args[2], "getName"):
                rhs = words(m, args[2].getName())[::2]
            else:
                mem = args[2]
                if (mem.getBaseRegister()!=m.r.rdi or mem.getIndexRegister().getName()!="unknown"
                        or m.get("rdi")!=STATE or mem.getDisplacement().getValue()!=0xc0):
                    raise ValueError("unexpected memory multiplier")
                rhs = [m.mem(STATE+0xc0+8*i, 4) for i in range(4)]
            result = []
            for x,y in zip(lhs,rhs):
                term = multiply(x,y)
                result.extend([m.a.extract(31,0,term),m.a.extract(63,32,term)])
            vector(m, args[0].getName(), result)
        elif op == "vzeroupper":
            for i in range(16):
                name = f"ymm{i}"
                vector(m, name, words(m, name)[:4]+[m.a.bv(0, 32)]*4)
        elif op == "vpsllq":
            src = m.cpu.getRegisterAst(args[1])
            result = []
            for bit in range(0, 256, 64):
                shifted = m.a.extract(bit+63, bit, src) << args[2].getValue()
                result.extend([m.a.extract(31, 0, shifted), m.a.extract(63, 32, shifted)])
            vector(m, args[0].getName(), result)
        elif op in ("vpbroadcastq", "vpbroadcastd"):
            mem = args[1]
            size = 8 if op == "vpbroadcastq" else 4
            base = mem.getBaseRegister()
            if base not in (m.r.rip,m.r.rdi):
                raise ValueError("unexpected broadcast base")
            addr = ((nxt if base==m.r.rip else m.get("rdi"))+mem.getDisplacement().getValue()) % (1<<64)
            if (mem.getIndexRegister().getName()!="unknown"
                    or mem.getSize()!=size or not any(lo<=addr<=hi-size for lo,hi in (*TABLES,(STATE+0xa0,STATE+0xc0)))):
                raise ValueError("unexpected broadcast operand")
            data = [m.mem(addr+i, 4) for i in range(0, size, 4)]
            vector(m, args[0].getName(), data*(32//size))
        else:
            if m.cpu.processing(ins) != EXCEPTION.NO_FAULT:
                raise ValueError(f"unsupported {ins}")
            for access, spans in ((ins.getLoadAccess(), reads), (ins.getStoreAccess(), writes)):
                for cell, _ in access:
                    lea = cell.getLeaAst()
                    if lea is None and op not in ("push", "pop", "ret"):
                        raise ValueError("missing effective address")
                    addr = m.fixed(lea) if lea is not None else cell.getAddress()
                    if not any(lo<=addr<=hi-cell.getSize() for lo, hi in spans):
                        raise ValueError(f"unexpected memory access at {pc:#x}")
            nxt = m.get("rip")
        pc = nxt
    raise ValueError("block instruction bound exceeded")


def limbs(m, block, full):
    marked = m.a.concat([m.a.bv(int(full), 2), block])
    return [m.a.zx(6, m.a.extract(26*i+25, 26*i, marked)) for i in range(5)]


def group(raw, parallel):
    m = setup(raw)
    blocks = [m.mem(OUTPUT+16*i, 16) for i in range(4)]
    if parallel:
        entry(m, OUTPUT)
        count = run(m, 0x55790, 0x5583b)
    else:
        count = 0
        for i, block in enumerate(blocks):
            entry(m, OUTPUT+16*i)
            slot = STATE+0x1e0+16*i
            count += run(m, 0x551e0, RETURN if i<3 else 0x552e9,
                         ((slot, slot+16), (STATE+0x220, STATE+0x228)))
            equal(m, [m.mem(slot, 16), m.mem(STATE+0x220, 8)],
                  [block, m.a.bv((i+1)%4, 64)], "buffered block and count")
    sp = m.get("rsp")
    for i, block in enumerate(blocks):
        offsets = (0x60, 0x80, 0x64, 0x84, 0xa0)
        equal(m, [m.mem(sp+off+i*8, 4) for off in offsets], limbs(m, block, True),
              "four-block radix digits")
    branch = 0x5583b if parallel else 0x552e9
    for present, target in ((1,0x55844 if parallel else 0x552f2),
                            (0,0x55a2d if parallel else 0x554db)):
        m.put(STATE,1,present)
        count += run(m,branch,target)
    return count


def group_product(raw, parallel):
    m = setup(raw)
    m.setreg("rdi", STATE)
    a = m.a
    def symbol(n):
        var = m.cpu.newSymbolicVariable(32)
        node = a.variable(var)
        m.cpu.setConcreteVariableValue(var,n)
        return node
    def store(addr,word):
        m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(word),MemoryAccess(addr,4))
    left = [[symbol(1+i*5+j) for j in range(5)] for i in range(4)]
    right = [symbol(101+j) for j in range(9)]
    for i, lane in enumerate(left):
        for offset, digit in zip((0xe0,0x100,0xe4,0x104,0x120),lane):
            store(STATE+offset+8*i,digit)
    for i, word in enumerate(right[:5]+right[6:]+[right[5]]*8):
        store(STATE+0xa0+4*i,word)
    # Each token denotes the recorded formal sum modulo 2^64. Prove that
    # every decoded operand equals the token before using its expansion.
    tokens = {}
    def token(expansion):
        number = len(tokens)+1001
        var = m.cpu.newSymbolicVariable(64)
        node = a.variable(var)
        m.cpu.setConcreteVariableValue(var,number)
        tokens[number] = node,expansion
        return node
    def expansion(x):
        node,terms = tokens[x.evaluate()]
        equal(m,[x],[node],"group sum operand")
        return terms
    def add(x,y):
        return token(expansion(x)+expansion(y))
    def multiply(x,y):
        if y.evaluate()<101:
            x,y = y,x
        lane, digit = divmod(x.evaluate()-1,5)
        j = y.evaluate()-101
        if not (0<=lane<4 and 0<=j<9):
            raise ValueError("unexpected product factor")
        equal(m,[x,y],[left[lane][digit],right[j]],"group product operands")
        idx = lane,digit,j
        return token(Counter([idx]))
    start,end = (0x55844,0x55966) if parallel else (0x552f2,0x55414)
    count = run(m,start,end,multiply=multiply,add=add)
    for k,reg in enumerate(("ymm0","ymm7","ymm8","ymm3","ymm6")):
        packed = m.cpu.getRegisterAst(getattr(m.r,reg))
        for lane in range(4):
            expected = Counter()
            for i in range(5):
                j = (k-i)%5
                slot = j if i+j<5 else 4+j
                expected[lane,i,slot] += 1
            if expansion(a.extract(64*lane+63,64*lane,packed))!=expected:
                raise ValueError("incorrect folded group coefficient")
    return count


def carry_schedule(coeff, split):
    c0, c1, c2, c3, c4 = coeff
    d0, q0 = split(c0)
    d3, q3 = split(c3)
    d1, q1 = split(c1+q0)
    d2, q2 = split(c2+q1)
    d4, q4 = split(c4+q3)
    d0, wrap = split(d0+5*q4)
    d3, mid = split(d3+q2)
    return [d0, d1+wrap, d2, d3, d4+mid]


def repeated_group(raw, parallel):
    # Both functions use the same lane layout. The group proof supplies
    # the digits in their stack frames before this reduction starts.
    m = setup(raw)
    a = m.a
    frame = STACK-0x148
    m.setreg("rsp", frame)
    m.setreg("rdi", STATE)
    blocks = [m.mem(OUTPUT+16*i, 16) for i in range(4)]
    offsets = (0x60, 0x80, 0x64, 0x84, 0xa0)
    digits = [limbs(m, block, True) for block in blocks]
    for i, lane in enumerate(digits):
        for off, digit in zip(offsets, lane):
            m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(digit),
                                                   MemoryAccess(frame+off+i*8, 4))
    coeff = [[] for _ in blocks]
    for reg, width in zip(("ymm0","ymm7","ymm8","ymm3","ymm6"), (60,60,60,60,57)):
        packed = []
        for lane in coeff:
            v = a.variable(m.cpu.newSymbolicVariable(width))
            lane.append(a.zx(128-width, v))
            word = a.zx(64-width, v)
            packed.extend([a.extract(31,0,word), a.extract(63,32,word)])
        vector(m, reg, packed)
    start, stop = (0x55966,0x55a28) if parallel else (0x55414,0x554d6)
    count = run(m, start, stop, ((STATE+0xe0, STATE+0x140),))
    m.setreg("rbp", STACK-8)
    m.put(STACK,8,RETURN)
    count += run(m,stop,RETURN)
    if m.get("rsp")!=STACK+8:
        raise ValueError("incorrect group return")
    for i, lane in enumerate(coeff):
        reduced = carry_schedule(lane, lambda x: (x & ((1<<26)-1), a.bvlshr(x,a.bv(26,128))))
        expected = [v+a.zx(96,d) for v,d in zip(reduced,digits[i])]
        for j, (off, value) in enumerate(zip(offsets, expected)):
            stored = m.mem(STATE+0x80+off+i*8,4)
            equal(m, [a.zx(96,stored)], [value], f"group update limb {j}")
    return count


def carry_identity():
    base = 1<<26
    def weighted(limbs):
        return sum(d*base**i for i,d in enumerate(limbs))
    # Check the coefficients of the integer-linear identity with each
    # carry an independent variable. Only the top carry removes a prime.
    for i in range(12):
        basis = [int(i==j) for j in range(12)]
        qs = iter(basis[5:])
        def split(v):
            q = next(qs)
            return v-base*q,q
        reduced = carry_schedule(basis[:5], split)
        if list(qs) or weighted(basis[:5])-weighted(reduced)!=basis[9]*(base**5-5):
            raise ValueError("group carry identity failed")
    caps = carry_schedule([(1<<60)-1]*4+[(1<<57)-1], lambda x: (min(x,base-1),x//base))
    updated = [v+base-1 for v in caps]
    for k,width in enumerate((60,60,60,60,57)):
        bound = 0
        for i,cap in enumerate(updated):
            j = (k-i)%5
            weight = 1 if i+j<5 else 5
            if (base**(i+j)-weight*base**k)%(base**5-5):
                raise ValueError("group product residue")
            bound += cap*((1<<27)-1)*weight
        if bound >= 1<<width:
            raise ValueError("group coefficient exceeds carry precondition")
    return updated


def tail(raw, partial):
    m = setup(raw)
    m.put(STATE, 1, 0)
    entry(m, OUTPUT, partial)
    slot = STATE+(0x229 if partial else 0x1e0)
    count = run(m, 0x551e0, RETURN, ((slot, slot+16), (STATE+0x220, STATE+0x229)))
    expected = [m.mem(OUTPUT, 16), m.a.bv(int(partial), 8), m.a.bv(int(not partial), 64)]
    equal(m, [m.mem(slot, 16), m.mem(STATE+0x228), m.mem(STATE+0x220, 8)],
          expected, "single buffered block")
    m.setreg("rsp", STACK)
    m.setreg("rsi", STATE)
    m.setreg("rdi", OUTPUT+0x1000)
    count += run(m, 0x55cf0, 0x56554 if partial else 0x56366, ((STATE, STATE+1),))
    equal(m, words(m, "ymm1")[:5], limbs(m, expected[0], not partial), "tail radix digits")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    raw = parser.parse_args().service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    counts = dict(buffered_group=group(raw, False), direct_group=group(raw, True),
                  single_full=tail(raw, False), single_preformatted_partial=tail(raw, True))
    counts.update(buffered_carries=repeated_group(raw,False), direct_carries=repeated_group(raw,True))
    counts.update(buffered_products=group_product(raw,False), direct_products=group_product(raw,True))
    caps = carry_identity()
    changed = bytearray(raw)
    changed[0x4ab6eb] ^= 1
    try:
        group(bytes(changed), True)
    except ValueError as exc:
        if not str(exc).startswith("four-block radix digits word"):
            raise
    else:
        raise ValueError("accepted changed full-block marker")
    changed = bytearray(raw)
    if changed[0x559a5]!=2:
        raise ValueError("unexpected carry shift")
    changed[0x559a5] = 1
    try:
        repeated_group(bytes(changed), True)
    except ValueError as exc:
        if not str(exc).startswith("group update limb"):
            raise
    else:
        raise ValueError("accepted changed modular fold")
    changed = bytearray(raw)
    if changed[0x55949]!=0xe5:
        raise ValueError("unexpected coefficient addend")
    changed[0x55949] = 0xe6
    try:
        group_product(bytes(changed), True)
    except ValueError as exc:
        if str(exc)!="incorrect folded group coefficient":
            raise
    else:
        raise ValueError("accepted changed group coefficient")
    inputs = {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
              ("poly1305_blocks.py", "poly1305_tag.py", "chacha_block.py", "entropy.py")}
    print(json.dumps(dict(service_sha256=digest, instructions=counts, updated_limb_maxima=caps, inputs_sha256=inputs,
                          rejected_marker_mutation="0x4ab6eb", rejected_carry_mutation="0x559a5",
                          rejected_coefficient_mutation="0x55949"), indent=2))
