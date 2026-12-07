"""Native window shift and prefix equality for the enrolled added-token vocabulary."""
import re
import struct

from check_wipe import block


# A byte denotes a GF(2) linear combination of independent input bytes, with
# ONE denoting the constant FF. Every bit in a byte obeys the same expression.
ONE = 1 << 262
SYMBOLS = tuple(1 << i for i in range(262))
REG = {"al": "a", "eax": "a", "cl": "c", "ecx": "c", "dl": "d", "edx": "d",
       "sil": "s", "esi": "s", "dil": "i", "edi": "i"}


def conjunction(a, b):
    if a == 0 or b == 0:
        return 0
    if a == ONE or a == b:
        return b
    if b == ONE:
        return a
    raise ValueError("nonlinear native byte operation")


def vector_stage(body, start, end, shift, selected):
    """Lift the unrolled first and last stages with arbitrary symbolic backing."""
    mem = {"rbx": list(SYMBOLS), "rsp": [None] * 40}
    regs = {}
    mask = ONE if selected else 0
    regs["c" if shift == 1 else "a"] = [mask, 0, 0, 0]

    def access(arg, width, value=None):
        loc = re.fullmatch(r"(0x[0-9a-f]+)?\(%(rbx|rsp)\)", arg)
        if loc:
            pos = int(loc[1] or "0", 16)
            region = mem[loc[2]]
            assert pos + width <= len(region)
            if value is None:
                result = region[pos:pos+width]
                assert None not in result
                return result
            region[pos:pos+width] = value
        else:
            key = REG.get(arg[1:], arg[1:])
            assert arg.startswith("%") and (key in REG.values() or re.fullmatch(r"xmm\d+", key))
            if value is None:
                result = regs[key][:width]
                assert len(result) == width and None not in result
                return result
            regs[key] = value + regs.get(key, [None]*16)[width:]

    pc = min(body) + start
    while pc < min(body) + end:
        pc, asm = body[pc]
        op, operands = asm.split(" ", 1)
        args = operands.split(",")
        target = args[-1]
        if op == "not":
            access(target, 1, [access(target, 1)[0] ^ ONE])
            continue
        source = args[-2]
        if op in ("mov", "movzbl", "movd", "movdqa", "movdqu"):
            width = {"movzbl": 1, "movd": 4, "movdqa": 16, "movdqu": 16}.get(op)
            if width is None:
                width = 4 if source in ("%eax", "%ecx", "%edx", "%esi", "%edi") else 1
            value = access(source, width)
            if op == "movzbl":
                value += [0]*3
            if op == "movd" and target.startswith("%xmm"):
                value += [0]*12
        elif op in ("pslldq", "psrldq"):
            count = int(source[1:], 16)
            assert 0 < count < 16
            old = access(target, 16)
            value = ([0]*count + old[:16-count] if op == "pslldq"
                     else old[count:] + [0]*count)
        elif op == "punpcklbw":
            old, other = access(target, 16), access(source, 16)
            value = [x for pair in zip(old[:8], other[:8]) for x in pair]
        elif op in ("pshuflw", "pshufd"):
            width = 2 if op == "pshuflw" else 4
            control = int(args[0][1:], 16)
            old = access(source, 16)
            value = []
            for lane in range(4):
                pos = width * ((control >> (2*lane)) & 3)
                value.extend(old[pos:pos+width])
            value.extend(old[4*width:])
        elif op in ("and", "xor", "pand", "pandn", "por"):
            width = 1 if op in ("and", "xor") else 16
            value = []
            for a, b in zip(access(target, width), access(source, width)):
                if op == "xor":
                    value.append(a ^ b)
                elif op == "por":
                    value.append(a ^ b ^ conjunction(a, b))
                else:
                    value.append(conjunction(a ^ ONE if op == "pandn" else a, b))
        else:
            raise ValueError("unmodeled unrolled shift instruction " + asm)
        access(target, len(value), value)
    expected = list(SYMBOLS[shift:]) + [0]*shift if selected else list(SYMBOLS)
    assert pc == min(body) + end and mem["rbx"] == expected, "wrong native shift lanes"


def window_values(body):
    w = min(body)
    assert block(body, w, f"""push %r14
push %rbx
sub $0x28,%rsp
cmp $0x105,%rsi
jne {w+0x8d3:x}
mov %rcx,%rbx
mov %rdx,%r14
mov %rdi,%rax
mov $0x105,%edx
mov %rcx,%rdi
mov %rax,%rsi""") == w+0x28
    # The enclosing native profile resolves this indirect call to memcpy.
    assert body[w+0x28][1].startswith("call *") and body[w+0x28][0] == w+0x2e
    assert block(body, w+0x2e, """movb $0x0,0x105(%rbx)
mov %r14d,%eax
and $0x1,%al
neg %al
mov %al,0xf(%rsp)
lea 0xf(%rsp),%rax
movzbl 0xf(%rsp),%ecx""") == w + 0x4a
    for selected in (False, True):
        vector_stage(body, 0x4a, 0x426, 1, selected)
    # At each pair-loop entry RAX is even and 0..260. Therefore for even
    # step the same unsigned comparison decides if *both* shifted bytes exist.
    starts = (0x426, 0x490, 0x500, 0x570, 0x5e0, 0x650, 0x6c0, 0x736)
    for bit, (start, end) in enumerate(zip(starts, starts[1:]), 1):
        step = 1 << bit
        if bit == 1:
            mask = """mov %r14,%rcx
shl $0x3e,%rcx
sar $0x3f,%rcx
mov %cl,0xf(%rsp)"""
        elif bit == 7:
            mask = """movsbl %r14b,%eax
shr $0x7,%eax
mov %al,0xf(%rsp)
lea 0xf(%rsp),%rax"""
        else:
            mask = f"""mov %r14,%rax
shl ${64-1-bit:#x},%rax
sar $0x3f,%rax
mov %al,0xf(%rsp)
lea 0xf(%rsp),%rax"""
        # The low byte of the sign-derived word is FF iff this offset bit is set.
        pc = block(body, w+start, mask + "\nxor %eax,%eax\nmovzbl 0xf(%rsp),%ecx")
        loop = w + (0x440 if bit == 1 else start+0x20)
        head = loop + 0x17
        block(body, pc, f"jmp {head:x}")
        assert block(body, loop, f"""and %cl,%sil
xor %dl,%sil
mov %sil,0x1(%rbx,%rax,1)
add $0x2,%rax
cmp $0x106,%rax
je {w+end:x}""") == head
        # When no shifted byte exists, ESI keeps the old byte, yielding
        # old ^ (old & mask), the masked selection of zero.
        pc = block(body, head, f"""movzbl (%rbx,%rax,1),%edx
mov %edx,%esi
cmp ${261-step:#x},%rax""")
        skip = body[pc][1]
        pc = block(body, body[pc][0], f"""movzbl {step:#x}(%rbx,%rax,1),%esi
xor %dl,%sil""")
        assert skip == f"ja {pc:x}"
        block(body, pc, f"""and %cl,%sil
xor %dl,%sil
mov %sil,(%rbx,%rax,1)
movzbl 0x1(%rbx,%rax,1),%edx
mov %edx,%esi
cmp ${261-step:#x},%rax
ja {loop:x}
movzbl {step+1:#x}(%rbx,%rax,1),%esi
xor %dl,%sil
jmp {loop:x}""")
        for index in range(0, 262, 2):
            for lane in (0, 1):
                pos = index + lane
                old = SYMBOLS[pos]
                shifted = SYMBOLS[pos+step] if pos+step < 262 else 0
                delta = old ^ SYMBOLS[pos+step] if index <= 261-step else old
                for mask_value in (0, ONE):
                    assert old ^ conjunction(delta, mask_value) == (shifted if mask_value else old)
    # For 0 <= off <= 261, off >= 256 is precisely bit 8. ADC computes
    # FF + CF modulo 256, with CF set on the smaller offsets.
    assert block(body, w+0x736, """xor %eax,%eax
cmp $0x100,%r14
adc $0xff,%al
mov %al,0xf(%rsp)
lea 0xf(%rsp),%rax
movzbl 0xf(%rsp),%eax""") == w+0x74f
    for selected in (False, True):
        vector_stage(body, 0x74f, 0x8cb, 256, selected)
    for offset in range(262):
        # Evaluate the emitted scalar mask producers at the whole allowed
        # domain, including the sign-extension form for bit seven.
        masks = [-(offset & 1) & 255]
        for bit in range(1, 7):
            shifted = (offset << (63-bit)) % 2**64
            signed = shifted if shifted < 2**63 else shifted - 2**64
            masks.append((signed >> 63) & 255)
        signed_byte = (offset & 127) - (offset & 128)
        masks.extend((((signed_byte % 2**32) >> 7) & 255, (255 + (offset < 256)) & 255))
        assert all(mask == (255 if offset & (1 << bit) else 0)
                   for bit, mask in enumerate(masks))
        assert sum(1 << bit for bit, mask in enumerate(masks) if mask) == offset
    block(body, w+0x8cb, "add $0x28,%rsp\npop %rbx\npop %r14\nret")


def matches_values(image, body, lengths):
    m = min(body)
    assert len(lengths) == 26 and all(4 <= n < 32 for n in lengths)
    # Every pinned literal takes this entry into the 4-byte SIMD loop.
    block(body, m, f"""lea -0x106(%rcx),%rax
cmp $0xfffffffffffffefb,%rax
jae {m+0x12:x}
xor %eax,%eax
ret
cmp $0x4,%rcx
jae {m+0x22:x}""")
    block(body, m+0x22, f"""cmp $0x20,%rcx
jae {m+0x32:x}
mov $0x1,%r8b
xor %eax,%eax
jmp {m+0x1f7:x}""")
    pc = block(body, m+0x1f7, """mov %rax,%r9
mov %ecx,%eax
and $0x1fc,%eax
movzbl %r8b,%r8d
movd %r8d,%xmm1""")
    nxt, ins = body[pc]
    const = re.fullmatch(r"movaps (-?0x[0-9a-f]+)\(%rip\),%xmm0", ins)
    assert const and image.data(".rodata", nxt+int(const[1],16), 16) == bytes(4)+b"\xff"*12
    pc = block(body, nxt, "movss %xmm1,%xmm0")
    assert body[pc][0] == m+0x220 and body[pc][1] == "data16 cs nopw 0x0(%rax,%rax,1)"
    # Low bits of all four dwords begin at one. Each unpack doubles
    # the byte/word lanes: dword k becomes all ones iff input[k]==literal[k].
    # AND across iterations followed by shift+movmsk requires every lane.
    block(body, m+0x220, f"""movd (%rdi,%r9,1),%xmm1
movd (%rdx,%r9,1),%xmm2
pcmpeqb %xmm1,%xmm2
punpcklbw %xmm2,%xmm2
punpcklwd %xmm2,%xmm2
andps %xmm2,%xmm0
add $0x4,%r9
cmp %r9,%rax
jne {m+0x220:x}
pslld $0x1f,%xmm0
movmskps %xmm0,%r8d
xor $0xf,%r8d
sete %r8b
jmp {m+0x26a:x}
movzbl (%rdi,%rax,1),%r9d
cmp (%rdx,%rax,1),%r9b
sete %r9b
and %r9b,%r8b
inc %rax
cmp %rax,%rcx
jne {m+0x257:x}
cmp %rsi,%rcx
setbe %al
sete %dl
cmpb $0xc0,(%rdi,%rcx,1)
setge %cl
or %dl,%cl
and %r8b,%al
and %cl,%al
ret""")
    # Signed byte >= -64 selects 00..7f and c0..ff. No validity assumption
    # is needed for this byte predicate; on valid UTF-8 it is a boundary.
    for n in lengths:
        rounded = n & 0x1fc
        lanes = [{i+k for i in range(0, rounded, 4)} for k in range(4)]
        scalar = set(range(rounded, n))
        assert set.union(*lanes, scalar) == set(range(n))
        assert rounded == 4*(n//4)
        assert ((n-262) % 2**64) >= 2**64-261


def check(image, window, matches, offsets):
    limits = struct.unpack("<27I", offsets)
    lengths = [end-start for start,end in zip(limits, limits[1:])]
    window_values(window)
    matches_values(image, matches, lengths)
    corruption_controls(image, window, matches, lengths)


def corruption_controls(image, window, matches, lengths):
    # Change a legal source register, loaded lane, scalar tail condition,
    # UTF-8 condition, or permitted backing width while retaining the old CFG.
    cases = ((window, 0x68, "movdqu 0x2(%rbx),%xmm5"),
             (window, 0x46d, "and %dl,%sil"),
             (window, 0x753, "movd 0xff(%rbx),%xmm1"),
             (window, 0x1d, "mov $0x104,%edx"),
             (matches, 0x22c, "pcmpeqb %xmm2,%xmm2"),
             (matches, 0x264, "or %r9b,%r8b"),
             (matches, 0x27c, "setg %cl"))
    for body, offset, mutation in cases:
        changed = body.copy()
        pc = min(body) + offset
        changed[pc] = changed[pc][0], mutation
        try:
            if body is window:
                window_values(changed)
            else:
                matches_values(image, changed, lengths)
        except (AssertionError, ValueError):
            continue
        raise ValueError("accepted corrupted recognizer instruction " + mutation)
