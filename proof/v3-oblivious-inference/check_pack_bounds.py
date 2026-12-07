"""Lift one arbitrary iteration of the enrolled fixed-position packer."""
import os
from pathlib import Path
import re
import shutil

from check_client_reply import solve
from check_rounds import width
from check_token import Lift, bv, resize
from check_wipe import block


def iteration(pack, kernels):
    base = min(pack)
    zero, one, capacity = (bv(i,64) for i in (0,1,261))
    m = Lift()
    pos, size, piece, segment, literal_end, used, groups, group = (
        m.var(name) for name in ("pos","len","piece","segment","literal_end","used","groups","grp"))
    raw, categories, stack = (m.var(name) for name in ("raw","categories","stack"))
    row_id, row_size, row_end = (m.var(name,n) for name,n in (("id",32),("count",16),("rowend",16)))
    count, end = resize(row_size,16,64), resize(row_end,16,64)
    row = f"(concat {row_end} (concat {row_size} {row_id}))"
    def define(name, expression, sort="(_ BitVec 64)"):
        m.lines.append(f"(define-fun {name} () {sort} {expression})")
        return name

    start = define("start", f"(and (bvult {pos} {size}) (= {pos} {piece}))", "Bool")
    fresh = define("fresh", f"(and {start} (= {pos} {segment}))", "Bool")
    literal = define("literal", f"(and {fresh} (distinct {count} {zero}))", "Bool")
    plain = define("plain", f"(and {start} (not {literal}))", "Bool")
    next_segment = define("new_segment", f"(ite {fresh} (ite {literal} (bvadd {pos} {count}) {end}) {segment})")
    begin = define("begin", f"(ite {plain} {pos} {zero})")
    window = define("window", f"(bvsub (ite {plain} {next_segment} {zero}) {begin})")
    scan = m.var("scan_width")
    next_piece = define("new_piece", f"(ite {start} (bvadd {pos} (ite {literal} {count} {scan})) {piece})")
    emit = define("emit", f"(and (bvult {pos} {size}) (bvuge {pos} {literal_end}))", "Bool")
    # Verus loop invariants and the schedule entry contract at a fresh
    # boundary. Rows at padding and continuation positions are unrestricted.
    for pre in (f"(bvult {pos} {capacity})", f"(bvule {size} {capacity})",
                f"(bvule {piece} {segment})", f"(bvule {segment} {size})",
                f"(bvule {used} {pos})", f"(bvule {group} {groups})", f"(bvule {groups} {pos})",
                f"(bvule {literal_end} {piece})", f"(or (bvule {literal_end} {pos}) (= {literal_end} {piece}))",
                f"(or (bvule {pos} {piece}) (= {piece} {size}))",
                f"(=> {fresh} (and (bvult {pos} {end}) (bvule {end} {size}) (bvule {count} (bvsub {size} {pos}))))"):
        m.lines.append(f"(assert {pre})")

    ids = {name:addr for addr,name in kernels.items()}
    block(pack,base+0x40,"""mov (%rdx),%rax
mov %rax,0x60(%rsp)
mov 0x8(%rdx),%rsi
mov 0x28(%rdx),%rax
mov 0x20(%rdx),%rcx
mov %rcx,0x58(%rsp)
mov %rax,0x88(%rsp)
mov %rsi,0x90(%rsp)
add %rsi,%rax
mov %rax,0x80(%rsp)
xor %r12d,%r12d
xor %eax,%eax
xor %ecx,%ecx
xor %edx,%edx
xor %ebx,%ebx
xor %r15d,%r15d
xor %r14d,%r14d""")
    for reg,value in zip(("r12","rax","rcx","rdx","rbx","r15","r14","rsp"),
                         (pos,groups,used,group,literal_end,piece,segment,stack)):
        m.write("%"+reg,value,64)
    frame_constants = ((0x60, raw), (0x58, categories), (0x88, zero), (0x90, size), (0x80, size))
    for offset, value in frame_constants:
        m.write(f"{offset:#x}(%rsp)",value,64)

    # Lift operates on named spills. Verify that distinct memory names in
    # this fixed-frame region really denote disjoint byte ranges.
    slots = {}
    def memory(arg,n):
        match = re.fullmatch(r"(0x[0-9a-f]+)\(%rsp\)",arg)
        assert match, arg
        offset = int(match[1],16)
        for i in range(offset,offset+n):
            assert slots.setdefault(i,arg) == arg
        assert (n == 1 and offset == 7) or n == 8

    def expect(actual,expected):
        m.checks.append(f"(= {actual} {expected})")

    pc = base+0x90
    guards = 0
    while pc < base+0x2d5:
        nxt, asm = pack[pc]
        op,args = asm.split(" ",1)
        operands = re.split(r",(?![^()]*\))",args)
        src,dst = operands[0],operands[-1]
        if op == "call":
            assert int(args,16) == ids[{0xb5:"read",0x21c:"length"}[pc-base]]
            if pc == base+0xb5:
                expect(m.read("%rsi",64),pos)
            if pc == base+0x21c:
                expect(m.read("%rdi",64), f"(bvadd {stack} {bv(0x28,64)})")
                expect(m.read("%rsi",64), f"(bvadd {stack} {bv(0xb8,64)})")
                for offset,value in ((0x28,f"(bvadd {raw} {begin})"),(0x30,window),
                        (0x38,f"(bvadd {categories} (bvmul {begin} {bv(8,64)}))"),
                        (0x40,window),(0x48,categories),(0x50,begin)):
                    expect(m.read(f"{offset:#x}(%rsp)",64),value)
                # If the verified length routine receives a nonempty window
                # it returns a positive width bounded by that actual window.
                actual = m.read("0x30(%rsp)",64)
                m.lines.append(f"(assert (=> (distinct {actual} {zero}) (and (bvugt {scan} {zero}) (bvule {scan} {actual}))))")
            for reg in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
                m.state.pop(reg,None)
            m.flags = None
            m.write("%rax",row if pc == base+0xb5 else scan,64)
        elif op == "lea":
            match = re.fullmatch(r"(0x[0-9a-f]+)\(%rsp\)",src)
            if match:
                expr = f"(bvadd {stack} {bv(int(match[1],16),64)})"
            else:
                a,b,k = re.fullmatch(r"\((%\w+),(%\w+),([18])\)",src).groups()
                expr = f"(bvadd {m.read(a,64)} (bvmul {m.read(b,64)} {bv(int(k),64)}))"
            m.write(dst,expr,64)
        elif op in ("ja","jae","jb"):
            assert int(args,16) >= base+0x346
            eq,cf = m.flags
            m.checks.append({"ja":f"(or {cf} {eq})","jae":cf,"jb":f"(not {cf})"}[op])
            guards += 1
        else:
            n = 8 if op=="setb" and "(" in dst else next(8*width(arg) for arg in reversed(operands) if arg.startswith("%"))
            for arg in operands:
                if "(" in arg:
                    memory(arg,n//8)
            if op in ("add","sub","shr"):
                if op == "shr":
                    assert src.startswith("$") and 0 < int(src[1:], 0) < n
                a,b = m.read(src,n),m.read(dst,n)
                operation = {"add":"bvadd","sub":"bvsub","shr":"bvlshr"}[op]
                m.write(dst,f"({operation} {b} {a})",n)
                m.flags = (f"(= {b} {a})",f"(bvult {b} {a})") if op=="sub" else None
            elif op in ("setae","setb") and (op=="setae" or "(" in dst):
                cf = m.flags[1]
                m.write(dst,f"(ite {cf} #x01 #x00)" if op=="setb" else f"(ite {cf} #x00 #x01)",8)
            else:
                m.block(pack,pc,nxt)
        pc = nxt
    assert guards == 9 and pc == base+0x2d5
    for arg,value in (("%r12",pos), ("%rbp",f"(ite {literal} (bvneg {one}) {zero})"),
            ("%r14",next_segment),("%r15",next_piece),("%rbx",f"(ite {literal} {next_piece} {literal_end})"),
            ("%r13",f"(ite {start} {groups} {group})"),("%rax",f"(ite {emit} {used} {capacity})"),
            ("0xa0(%rsp)",row),("0x10(%rsp)",f"(ite {emit} {one} {zero})"),
            ("0x18(%rsp)",f"(bvadd {groups} (ite {start} {one} {zero}))"),("0x20(%rsp)",used)):
        expect(m.read(arg,64),value)
    # Explicitly check inductive safety of the native endpoints for the next
    # iteration. The counter increment and its terminal comparison follow store.
    for offset, value in frame_constants:
        expect(m.read(f"{offset:#x}(%rsp)", 64), value)
    seg = m.read("%r14", 64)
    piece_after = m.read("%r15", 64)
    literal_after = m.read("%rbx", 64)
    groups_after = m.read("0x18(%rsp)", 64)
    used_after = f"(bvadd {m.read('0x20(%rsp)',64)} {m.read('0x10(%rsp)',64)})"
    pos_after = f"(bvadd {pos} {one})"
    m.checks.extend((
        f"(bvule {piece_after} {seg})",
        f"(bvule {seg} {size})",
        f"(or (bvule {pos_after} {piece_after}) (= {piece_after} {size}))",
        f"(bvule {literal_after} {piece_after})",
        f"(or (bvule {literal_after} {pos_after}) (= {literal_after} {piece_after}))",
        f"(bvule {m.read('%r13',64)} {groups_after})",
        f"(bvule {groups_after} {pos_after})",
        f"(bvule {used_after} {pos_after})",
        f"(bvule {m.read('%rax',64)} {capacity})",
    ))
    block(pack,pc,f"""sub $0x8,%rsp
and $0x1,%ebp
mov 0x70(%rsp),%rdi
mov 0x78(%rsp),%rsi
mov %r12,%rdx
mov 0xa8(%rsp),%rcx
mov %ebp,%r8d
mov 0x80(%rsp),%r9
lea 0xc8(%rsp),%r10
push %r10
push %r13
push %rax
call {ids['store']:x}
add $0x20,%rsp
mov 0x20(%rsp),%rcx
add 0x10(%rsp),%rcx
inc %r12
cmp $0x105,%r12
mov 0x18(%rsp),%rax
mov %r13,%rdx
jne {base+0x90:x}""")
    return "\n".join(m.lines + [
        "(check-sat)", f"(assert (not (and {' '.join(m.checks)})))", "(check-sat)"
    ])


def schedule_iteration(build):
    # RDI points to row[j].size. The scheduler checks bind its initial
    # address and reverse stride. The output slot is exactly eight bytes.
    m = Lift()
    pos, previous, length = (m.var(name) for name in ("pos","previous","length"))
    ident = m.var("ident",32)
    m.write("%rax",pos,64)
    m.write("%rsi",previous,64)
    m.write("-0x8(%rdi)",ident,32)
    m.write("(%rdi)",length,64)
    b = min(build)
    m.block(build,b+0x20,b+0x36)
    block(build,b+0x36,"neg %r9")
    m.block(build,b+0x36,b+0x39)
    # NEG sets carry precisely for a nonzero source, including the high bit.
    m.flags = (f"(= {length} {bv(0,64)})",f"(distinct {length} {bv(0,64)})")
    m.block(build,b+0x39,b+0x55)
    next_end = f"(ite (distinct {length} {bv(0,64)}) {pos} {previous})"
    for src, bits, expected in (("(%rdx,%rax,8)",32,ident),
                                ("0x4(%rdx,%rax,8)",16,resize(length,64,16)),
                                ("0x6(%rdx,%rax,8)",16,resize(previous,64,16)),
                                ("%rsi",64,next_end)):
        m.checks.append(f"(= {m.read(src,bits)} {expected})")
    return "\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])


def solver_path():
    return (os.environ.get("VERUS_Z3_PATH") or shutil.which("z3")
            or Path(__file__).resolve().parents[2] / ".tools/verus/verus-x86-linux/z3")


def check_schedule_rows(build):
    solve(solver_path(),schedule_iteration(build),["sat","unsat"])
    pc = min(build)+0x47
    block(build,pc,"mov %rax,%r8")
    changed = build.copy()
    changed[pc] = build[pc][0], "mov %rsi,%r8"
    solve(solver_path(),schedule_iteration(changed),["sat","sat"])


def check(pack, kernels):
    solver = solver_path()
    solve(solver, iteration(pack, kernels), ["sat", "unsat"])
    # A private-length equality case reaches a reversed bounds branch. A
    # shifted window start also breaks refinement with all guards intact.
    base = min(pack)
    for offset, before, after in (
        (0x175, f"jb {base+0x358:x}", f"jae {base+0x358:x}"),
        (0x14a, "and %r12,%rsi", "and %r14,%rsi"),
    ):
        pc = base + offset
        block(pack, pc, before)
        changed = pack.copy()
        changed[pc] = pack[pc][0], after
        solve(solver, iteration(changed, kernels), ["sat", "sat"])
