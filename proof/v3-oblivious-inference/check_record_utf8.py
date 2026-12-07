"""Refine the compiled record validator's reverse scan to fixed_utf8::valid."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_token import Lift, bv, resize
from check_wipe import block


def lift_body(m, body, pc, end):
    flags = {}
    while pc < end:
        pc, asm = body[pc]
        op, args = asm.split(maxsplit=1)
        operands = re.split(r",(?![^()]*\))",args)
        src, dst = operands[0], operands[-1]
        if op in ("cmpb","movzbl") or op.startswith("set"):
            n = 8
        else:
            n = 8*width(next(reg for reg in reversed(operands) if reg.startswith("%")))
        if op.startswith("set"):
            m.write(dst,f"(ite {flags[op]} #x01 #x00)",8)
            continue
        a, b = m.read(src,n), m.read(dst,n)
        if op in ("cmp","cmpb","test","sub"):
            if op == "test":
                flags = {"setns":f"(bvsge (bvand {a} {b}) {bv(0,n)})"}
            else:
                flags = {name:f"({relation} {b} {a})" for name,relation in (
                    ("sete","="),("setne","distinct"),("setl","bvslt"),
                    ("setae","bvuge"),("setb","bvult"))}
            if op == "sub":
                m.write(dst,f"(bvsub {b} {a})",n)
        elif op == "mov":
            m.write(dst,a,n)
        elif op == "movzbl":
            m.write(dst,resize(a,8,32),32)
        elif op == "lea":
            disp, reg = re.fullmatch(r"(0x[0-9a-f]+)\((%\w+)\)",src).groups()
            m.write(dst,f"(bvadd {bv(int(disp,16),n)} {m.read(reg,n)})",n)
        elif op == "neg":
            m.write(dst,f"(bvneg {b})",n)
            flags = {}
        elif op in ("and","or"):
            m.write(dst,f"(bv{op} {a} {b})",n)
            flags = {}
        else:
            raise ValueError(f"unmodeled UTF-8 instruction {asm}")

    assert pc == end


def scan_step(body, formatter):
    base = min(body)
    m = Lift()
    pos, length = m.var("pos"), m.var("len")
    if formatter:
        index, buffer, length_slot = "%rcx", "%rsi", "0x10(%rsp)"
        states = ("%r10b","%dil","%r15b","%r9b")
        begin, end = 0x40, 0x11b
    else:
        index, buffer, length_slot = "%rax", "%rdi", "-0x10(%rsp)"
        states = ("%dl","%cl","%sil","%r9b")
        begin, end = 0x30, 0x11a
    m.write(index,pos,64)
    m.write(length_slot,length,64)
    for i, reg in enumerate(states,1):
        m.write(reg,resize(m.var(f"s{i}",1),1,8),8)
    for i, name in enumerate("abcd",17):
        m.write(f"{i:#x}({buffer},{index},1)",m.var(name,8),8)

    # The native scan checks pin the source base, index and stack slots.
    # This pass derives each next-state value from the listing.
    lift_body(m,body,base+begin,base+end)
    # Independent source recurrence. State k means the suffix beginning
    # k bytes after this position is valid and fits inside the live string.
    m.lines += [
        "(define-fun cont ((x (_ BitVec 8))) Bool (and (bvuge x #x80) (bvult x #xc0)))",
        "(define-fun one () Bool (bvult a #x80))",
        "(define-fun two () Bool (and (bvuge a #xc2) (bvule a #xdf) (cont b)))",
        "(define-fun three () Bool (and (bvuge a #xe0) (bvule a #xef) (cont b) (cont c)"
        " (or (distinct a #xe0) (bvuge b #xa0)) (or (distinct a #xed) (bvult b #xa0))))",
        "(define-fun four () Bool (and (bvuge a #xf0) (bvule a #xf4) (cont b) (cont c) (cont d)"
        " (or (distinct a #xf0) (bvuge b #x90)) (or (distinct a #xf4) (bvult b #x90))))",
        "(define-fun next () Bool (or (= pos len) (and one (= s1 #b1)) (and two (= s2 #b1))"
        " (and three (= s3 #b1)) (and four (= s4 #b1))))",
    ]
    expected = ("(ite next #x01 #x00)", *(resize(f"s{i}",1,8) for i in range(1,4)))
    checks = [f"(= {m.read(reg,8)} {want})" for reg,want in zip(states,expected)]
    return "\n".join(m.lines + ["(check-sat)",f"(assert (not (and {' '.join(checks)})))","(check-sat)"])


def retained_byte(body):
    m = Lift()
    pos, length, byte = m.var("pos"), m.var("len"), m.var("byte",8)
    m.lines += [f"(assert (bvult pos {bv(136,64)}))", f"(assert (bvule len {bv(64,64)}))"]
    base = min(body)
    block(body,base,"add $0x11,%rsi")
    m.write("%rsi",f"(bvadd len {bv(17,64)})",64)
    m.write("%rax",pos,64)
    dest = "(%rdi,%rax,1)"
    m.write(dest,byte,8)
    lift_body(m,body,base+0x10,base+0x31)
    keep = f"(and (bvule {bv(17,64)} pos) (bvult pos (bvadd {bv(17,64)} len)))"
    expected = f"(ite {keep} byte #x00)"
    return "\n".join(m.lines + ["(check-sat)",f"(assert (distinct {m.read(dest,8)} {expected}))","(check-sat)"])


def check_retain(body):
    solve(solver_path(),retained_byte(body),["sat","unsat"])
    pc = min(body)+0x10
    block(body,pc,"cmp $0x11,%rax")
    changed = body.copy()
    changed[pc] = body[pc][0],"cmp $0x12,%rax"
    solve(solver_path(),retained_byte(changed),["sat","sat"])


def check(body, *, formatter=False):
    solver = solver_path()
    solve(solver,scan_step(body,formatter),["sat","unsat"])
    # Same control flow and addresses, but admits the surrogate range.
    offset, reg = (0xa7,"%r12b") if formatter else (0x9d,"%r15b")
    pc = min(body)+offset
    block(body,pc,f"cmp $0xed,{reg}")
    changed = body.copy()
    changed[pc] = body[pc][0],f"cmp $0xee,{reg}"
    solve(solver,scan_step(changed,formatter),["sat","sat"])


def suffix_step(body):
    from check_fixed_suffix import SUFFIX
    m = Lift()
    pos, length = m.var("pos"), m.var("len")
    # The kernel check binds the four materialized vectors to these ELF
    # bytes. The 32-bit MOVD zeroes the other 96 bits.
    regs, memory, old = {}, {}, {}
    for i, offset in enumerate(range(0,52,16)):
        literal = SUFFIX[offset:offset+16]
        bits = 8*len(literal)
        regs[f"%xmm{i}"] = bv(int.from_bytes(literal,"little"),128)
        addr = f"{17+offset:#x}(%rdi,%rax,1)"
        old[addr] = memory[addr] = m.var(f"word{i}",bits)
    loop, = (pc for pc,(_,op) in body.items() if op == "cmp %rax,%rsi")
    pc = block(body,loop,"""cmp %rax,%rsi
sete %dl
neg %dl
mov %dl,-0x1(%rsp)
movzbl -0x1(%rsp),%edx
movd %edx,%xmm4
punpcklbw %xmm4,%xmm4
pshuflw $0x0,%xmm4,%xmm4
pshufd $0x44,%xmm4,%xmm5""")
    regs["%xmm4"] = f"(ite (= {pos} {length}) {bv((1<<64)-1,128)} {bv(0,128)})"
    regs["%xmm5"] = f"(ite (= {pos} {length}) {bv(-1,128)} {bv(0,128)})"
    while body[pc][1] != "inc %rax":
        pc, asm = body[pc]
        op, args = asm.split()
        src, dst = re.split(r",(?![^()]*\))",args)
        if op in ("movdqa","movdqu","movd"):
            n = 32 if op == "movd" else 128
            if dst in memory:
                memory[dst] = resize(regs[src],128,n)
            else:
                regs[dst] = resize(memory[src],n,128) if src in memory else regs[src]
        elif op in ("pand","pandn","por"):
            arg = f"(bvnot {regs[dst]})" if op == "pandn" else regs[dst]
            regs[dst] = f"({'bvor' if op == 'por' else 'bvand'} {arg} {regs[src]})"
        else:
            raise ValueError(f"unmodeled suffix instruction {asm}")
    for addr, offset in zip(old,range(0,52,16)):
        literal = SUFFIX[offset:offset+16]
        expected = bv(int.from_bytes(literal,"little"),8*len(literal))
        m.checks.append(f"(= {memory[addr]} (ite (= pos len) {expected} {old[addr]}))")
    return "\n".join(m.lines + ["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])


def check_suffix(body):
    solve(solver_path(),suffix_step(body),["sat","unsat"])
    pc, = (pc for pc,(_,op) in body.items() if op == "pandn %xmm6,%xmm9")
    changed = body.copy()
    changed[pc] = body[pc][0], "pand %xmm6,%xmm9"
    solve(solver_path(),suffix_step(changed),["sat","sat"])
