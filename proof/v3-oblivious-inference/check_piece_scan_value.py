"""Refine the four native fixed_piece::scan modes to their source loop transitions."""
import re
import struct

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift, bv, resize
from check_wipe import block


def transition(body, kind, first):
    b = min(body)
    m = Lift()
    def bind(reg, name, bits=64):
        m.write(reg, m.var(name, bits), bits)
    def equal(reg, expected):
        return f"(= {m.read(reg,64)} {expected})"

    # The caller supplies valid Row fields. Non-boundary byte positions may
    # contain arbitrary scalar/width values, and all three flags are booleans.
    fields = [("", "cp", 32), ("0x4","width",8), ("0x5","letter",8),
              ("0x6","number",8), ("0x7","space",8)]
    index = "r12" if first else "r14"
    for disp, name, bits in fields:
        m.var(name,bits)
        m.write(f"{disp}(%r8,%{index},8)",name,bits)
    # The number flag is fetched after the mode dispatch, always through R14.
    m.write("0x6(%r8,%r14,8)","number",8)
    for name in ("letter","number","space"):
        m.lines.append(f"(assert (bvule {name} #x01))")

    if first:
        bind("%rdx","start")
        bind("0x8(%rsi)","length")
        bind("0x20(%rsi)","rows")
        bind("0x28(%rsi)","offset")
        bind("%rdi","output")
        m.write("%cl",bv(kind,8),8)
        lift(m,body,0xa,0x57)
        lift(m,body,0x65,0x71)
        for name in ("j","count","used","previous","last"):
            m.lines.append(f"(define-fun {name} () (_ BitVec 64) {bv(0,64)})")
    else:
        for reg,name in (("%r14","j"),("%r11","count"),("%r13","used"),
                         ("%r10","previous"),("%r12","last"),("%r8","rows"),
                         ("-0x8(%rsp)","start"),("-0x18(%rsp)","offset"),
                         ("-0x10(%rsp)","length"),("-0x20(%rsp)","output")):
            bind(reg,name)
        m.write("%edx",bv(kind,32),32)
        lift(m,body,0x11b,0x136)
        block(body,b+0x136,"lea (%rcx,%r13,1),%rsi")
        m.write("%rsi",f"(bvadd {m.read('%rcx',64)} {m.read('%r13',64)})",64)
        lift(m,body,0x13a,0x14d)
    bind("%r9","jump_table")
    if kind == 1:
        lift(m,body,0x156,0x167)
    elif kind == 2:
        lift(m,body,0x16c,0x17a)
    elif kind == 3:
        lift(m,body,0x165,0x167)
    # These statements depend on the branch targets checked below.
    lift(m,body,0x80,0x8e)
    block(body,b+0x8e,"setae %r12b")
    m.write("%r12b",f"(ite {m.flags[1]} #x00 #x01)",8)
    lift(m,body,0x92,0x119)
    newline = "(or (= cp #x0000000a) (= cp #x0000000d))"
    accept = ("(= letter #x01)", "(and (= letter #x00) (= number #x00) (= space #x00))",
              newline, "(= space #x01)")[kind]
    m.lines += ["(define-fun after () Bool (bvuge count start))",
                "(define-fun ready () Bool (and (= j (bvadd offset used)) (bvult used length)))",
                f"(define-fun advance () Bool (and ready (or (not after) {accept})))",
                f"(define-fun next_used () (_ BitVec 64) (bvadd used (ite advance {resize('width',8,64)} {bv(0,64)})))"]
    checks = [equal("%r11",f"(bvadd count (ite advance {bv(1,64)} {bv(0,64)}))"),
              equal("%r13","next_used"),equal("%r10","(ite (and advance after) used previous)"),
              equal("%r12",f"(ite (and advance after {newline}) next_used last)"),
              equal("%r14",f"(bvadd j {bv(1,64)})"),equal("%r8","rows"),equal("%rdx",bv(kind,64)),
              equal("%r9","jump_table"),
              equal("-0x10(%rsp)","length"),equal("-0x18(%rsp)","offset"),
              equal("-0x8(%rsp)","start"),equal("-0x20(%rsp)","output"),
              f"(= {m.flags[0]} (= j {bv(260,64)}))"]
    return query(m,checks)


def check(image, body):
    b = min(body)
    end, asm = body[b+0x57]
    disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%r9",asm).groups()
    table = end+int(disp,16)
    targets = struct.unpack("<4i",image.data(".rodata",table,16))
    assert tuple(table+x-b for x in targets) == (0x80,0x156,0x16c,0x165)
    block(body,b+0x167,f"jmp {b+0x80:x}")
    block(body,b+0x17a,f"jmp {b+0x80:x}")
    block(body,b+0x119,f"je {b+0x17f:x}")
    block(body,b+0x17f,"mov -0x20(%rsp),%rax\nmov %r11,(%rax)\nmov %r13,0x8(%rax)\nmov %r10,0x10(%rax)\nmov %r12,0x18(%rax)")
    solver = solver_path()
    for kind in range(4):
        for first in (True,False):
            solve(solver,transition(body,kind,first),["sat","unsat"])
    for offset, before, after, kind in (
            (0x15e, "xor $0x1,%dil", "xor $0x0,%dil", 1),
            (0xe0, "cmp $0xd,%ebx", "cmp $0xc,%ebx", 3),
            (0x14a, "and %sil,%bpl", "or %sil,%bpl", 0)):
        changed = body.copy()
        pc = b+offset
        block(body,pc,before)
        changed[pc] = body[pc][0],after
        solve(solver,transition(changed,kind,False),["sat","sat"])
