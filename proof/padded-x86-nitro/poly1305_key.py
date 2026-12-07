"""Verify the measured AVX2 Poly1305 key preparation and constructor call to the multiplier."""
from triton import Instruction, MemoryAccess
from chacha_block import Machine, STATE, OUTPUT, STACK, equal, straight, vector, words
from stream_route import reach

PREPARE, CLEANUP, RET = 0x57850, 0x578bf, 0x578c2
TABLE = (0x98fec0, 0x990180)
CLAMP = 0x0ffffffc0ffffffc0ffffffc0fffffff


def read_words(m, operand, pc, size):
    if hasattr(operand, "getName"):
        if operand.getSize() != size:
            raise ValueError("unexpected register width")
        value = m.cpu.getRegisterAst(operand)
        return [m.a.extract(i+31, i, value) for i in range(0, 8*size, 32)]
    if operand.getSize() != size or operand.getIndexRegister().getName() != "unknown":
        raise ValueError("unexpected memory operand")
    base = operand.getBaseRegister()
    if base == m.r.rip:
        addr = pc + operand.getDisplacement().getValue()
        lo, hi = TABLE
    elif base == m.r.rsi:
        addr = m.get("rsi") + operand.getDisplacement().getValue()
        lo, hi = m.get("rsi"), m.get("rsi")+32
    else:
        raise ValueError("unexpected memory base")
    if not lo <= addr <= hi-size:
        raise ValueError("read outside key or constant table")
    return [m.mem(addr+i, 4) for i in range(0, size, 4)]


def prepare(m):
    output, key = m.get("rdi"), m.get("rsi")
    if output % 32:
        raise ValueError("unaligned prepared state")
    a = m.a
    original = [m.mem(key+i, 4) for i in range(0, 32, 4)]
    m.cpu.setConcreteMemoryAreaValue(TABLE[0], m.raw[slice(*TABLE)])
    pc = PREPARE
    while pc < CLEANUP:
        ins = Instruction(pc, m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        nxt = pc + ins.getSize()
        name = ins.getDisassembly().split()[0]
        args = ins.getOperands()
        if name == "vpmovzxdq":
            result = [v for x in read_words(m, args[1], nxt, 16) for v in (x, a.bv(0, 32))]
        elif name in ("vpsllvd", "vpsrlvd"):
            shift = a.bvshl if name == "vpsllvd" else a.bvlshr
            result = [shift(x, n) for x, n in zip(words(m,args[1].getName()), read_words(m,args[2],nxt,32))]
        elif name == "vpermd":
            data = read_words(m, args[2], nxt, 32)
            result = [data[m.fixed(i)&7] for i in words(m,args[1].getName())]
        elif name == "vpblendd":
            left, right = (words(m, r.getName()) for r in args[1:3])
            result = [right[i] if args[3].getValue() & (1<<i) else left[i] for i in range(8)]
        elif name == "vpbroadcastq":
            result = read_words(m, args[1], nxt, 16)[:2]*4
        else:
            straight(m, pc, nxt, (TABLE,(key,key+32)), ((output,output+96),))
            pc = nxt
            continue
        if args[0].getSize() != 32:
            raise ValueError("unexpected destination width")
        vector(m, args[0].getName(), result)
        pc = nxt
    if pc != CLEANUP or m.raw[CLEANUP:RET+1] != bytes.fromhex("c5f877c3"):
        raise ValueError("unexpected preparation epilogue")
    # The final VZEROUPPER leaves memory, RSP and RAX intact.
    caller = m.step(RET)
    if m.get("rax") != output:
        raise ValueError("unexpected state return")
    r = a.concat(list(reversed(original[:4]))) & a.bv(CLAMP, 128)
    wide = a.zx(2, r)
    limbs = [a.zx(6, a.extract(i+25, i, wide)) for i in range(0, 130, 26)]
    s = [v for x in original[4:] for v in (x, a.bv(0,32))]
    packed = limbs + [x*5 for x in limbs[2:]]
    expected = s + packed + [limbs[1]*5]*8
    equal(m, [m.mem(output+4*i,4) for i in range(24)], expected, "prepared Poly1305 key")
    return caller


def check(raw):
    m = Machine(raw)
    m.setreg("rsp", STACK)
    m.setreg("rdi", OUTPUT)
    m.setreg("rsi", STATE)
    m.put(STACK, 8, 0x60000000)
    m.put(0x9b2029, 1, 1)
    for offset in range(0, 32, 4):
        m.cpu.symbolizeMemory(MemoryAccess(STATE+offset,4))
    # Poison prior scratch so omitted stores cannot pass by defaulting to zero.
    for offset in range(0,0x240,8):
        m.cpu.symbolizeMemory(MemoryAccess(OUTPUT+offset,8))
    for offset in range(-1200, 0, 4):
        m.cpu.symbolizeMemory(MemoryAccess(STACK+offset,4))
    reach(m, 0x56ee0, PREPARE)
    if m.get("rsi") != STATE or m.get("rdi") != m.get("rsp")+8+0xe0:
        raise ValueError("constructor changed the supplied key or prepared-state destination")
    prepared = m.get("rdi")
    if prepare(m) != 0x56fce:
        raise ValueError("prepared state returned to a different caller")
    m.put(0x9b1940, 8, 0x57a90)
    reach(m, 0x56fce, 0x57a90)
    if m.get("rsi") != prepared+32 or m.get("rdx") != prepared+32 or m.get("rdi") != prepared+128:
        raise ValueError("constructor did not square its prepared multiplier")
    return m, prepared


def verify(raw):
    check(raw)
    rejected = []
    for addr, expected, change in ((0x990140+4, 0xfc, 0xff), (0x98fec0, 1, 0), (0x57854+5, 16, 12)):
        if raw[addr] != expected:
            raise ValueError("different mutation site")
        altered = bytearray(raw)
        altered[addr] = change
        try:
            check(bytes(altered))
        except ValueError as exc:
            if not str(exc).startswith("prepared Poly1305 key word"):
                raise
            rejected.append(hex(addr))
        else:
            raise ValueError("accepted incorrect key preparation")
    return dict(constructor="0x56ee0", entry=hex(PREPARE), output_words=24,
                symbolic_key_bits=256, rejected_mutations=rejected)
