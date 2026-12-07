"""Symbolic A64 control flow for the two positive-length OS fill loops."""

import struct


def bv(value, width=64):
    return f"(_ bv{value % (1 << width)} {width})"


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) else value


def word(image, pc):
    offset = pc - image[0]
    if offset < 0 or offset % 4 or offset + 4 > len(image[1]):
        raise ValueError(f"instruction outside the bound symbol at {pc:#x}")
    return struct.unpack_from("<I", image[1], offset)[0]


def branch(pc, ins, bits, shift):
    return pc + 4 * signed((ins >> shift) & ((1 << bits) - 1), bits)


def successors(pc, ins, regs, condition):
    """Only register arithmetic and branches in these linked loop cutpoints."""
    dst, lhs, rhs = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
    width = 64 if ins >> 31 else 32

    def read(r):
        val = regs.get(r, f"x{r}") if r != 31 else bv(0)
        return val if width == 64 else f"((_ extract 31 0) {val})"

    def write(r, val):
        if r != 31:
            regs[r] = val if width == 64 else f"((_ zero_extend 32) {val})"

    # CMP and CMN immediate, ADDS/SUBS (shift zero), ADD shifted register.
    cls = ins & 0x7f200000
    if cls in (0x71000000, 0x31000000, 0x6b000000, 0x0b000000):
        immediate = cls in (0x71000000, 0x31000000)
        if (immediate and ins & (1 << 22)) or (not immediate and ins & 0x00c0fc00):
            raise ValueError("unsupported shifted arithmetic")
        a, b = read(lhs), bv((ins >> 10) & 4095, width) if immediate else read(rhs)
        sub = cls in (0x71000000, 0x6b000000)
        op = "bvsub" if sub else "bvadd"
        v = f"({op} {a} {b})"
        if cls != 0x0b000000:
            # CMP x,0 signed LE; SUBS supplies unsigned borrow; CMN supplies Z.
            condition = {"eq": f"(= {v} {bv(0,width)})"}
            if sub:
                condition.update(lo=f"(bvult {a} {b})", le=f"(bvsle {a} {b})")
        write(dst, v)
    elif ins & 0xff000010 == 0x54000000:
        code = ins & 15
        test = condition[{0: "eq", 1: "eq", 3: "lo", 13: "le"}[code]]
        if code == 1:
            test = f"(not {test})"
        return [(branch(pc, ins, 19, 5), test, regs, condition),
                (pc + 4, f"(not {test})", regs, condition)]
    elif ins & 0x7e000000 == 0x34000000:
        test = f"(= {read(dst)} {bv(0,width)})"
        if ins & (1 << 24):
            test = f"(not {test})"
        return [(branch(pc, ins, 19, 5), test, regs, condition),
                (pc + 4, f"(not {test})", regs, condition)]
    elif ins >> 26 == 0x05:
        return [(branch(pc, ins, 26, 0), "true", regs, condition)]
    else:
        raise ValueError(f"unsupported instruction {ins:08x} at {pc:#x}")
    return [(pc + 4, "true", regs, condition)]


OS_PROGRESS = "(and (bvsgt ret (_ bv0 64)) (bvule ret need))"
OS_INTERRUPTED = "(and (= ret #xffffffffffffffff) (= errno #x00000004))"


def loop_vcs(image, file_backend, positive=OS_PROGRESS, interrupted=OS_INTERRUPTED):
    # Begin after returning from the external read. Stop at the next read setup
    # or the first instruction producing the success/error return.
    if file_backend:
        start, retry, done, fail, errno_call = 0x517744, 0x517734, 0x517790, (0x5177a4, 0x517780), 0x517768
    else:
        start, retry, done, fail, errno_call = 0x513f4c, 0x513f3c, 0x513fb4, (0x513fa0,), 0x513f70
    entry = {0: "ret", 19: "need", 20: "ptr"}
    conditions = []
    pending = [(start, entry, {}, [], 0)]
    while pending:
        pc, regs, flags, path, steps = pending.pop()
        if steps > 23:
            raise ValueError("unexpected cycle in native cutpoint")
        if pc in (retry, done, *fail):
            more = f"(or (and {positive} (bvult ret need)) {interrupted})"
            full = f"(and {positive} (= ret need))"
            if pc == retry:
                claim = (f"(and {more} (= {regs[20]} (ite {interrupted} ptr (bvadd ptr ret)))"
                         f" (= {regs[19]} (ite {interrupted} need (bvsub need ret))))")
            elif pc == done:
                claim = f"(and {full} (= {regs[20]} (bvadd ptr need)) (= {regs[19]} (_ bv0 64)))"
            else:
                claim = f"(not (or {more} {full}))"
            conditions.append(f"(=> (and true {' '.join(path)}) {claim})")
            continue
        if pc == errno_call:
            # Validate the concrete BL, errno load/encoding separately in bindings().
            # Both loops compare encoded errno with -EINTR. Other caller-saved
            # registers are dead at this cut, X19 and X20 are ABI-preserved.
            r = dict(regs)
            r[0] = "((_ zero_extend 32) (ite (bvsgt errno #x00000000) (bvneg errno) #x00010001))"
            pending.append((0x517778 if file_backend else pc + 4, r, {}, path, steps+1))
            continue
        for nxt, guard, r, f in successors(pc, word(image, pc), dict(regs), flags):
            pending.append((nxt, r, f, [*path, guard], steps+1))
    return "(and " + " ".join(conditions) + ")"
