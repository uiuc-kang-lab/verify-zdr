"""Value refinement for stable canonical insertion and the 532-part batch fold."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift, bv, resize
from check_tokenizer_memory_calls import resolver_slots, slot
from check_wipe import block


def equal(m, cell, expected, width=64):
    m.checks.append(f"(= {m.read(cell,width)} {expected})")


def steps(m, body, start, stop):
    base = min(body)
    pc = base + start
    while pc < base+stop:
        end, asm = body[pc]
        op, args = asm.split(maxsplit=1)
        if op in ("setbe", "setae", "seta"):
            zf, cf = m.flags
            cond = {"setbe": f"(or {zf} {cf})", "setae": f"(not {cf})",
                    "seta": f"(not (or {zf} {cf}))"}[op]
            m.write(args, f"(ite {cond} #x01 #x00)", 8)
        elif op == "cmpl":
            src, dest = args.split(",",1)
            a, b = m.read(src,32), m.read(dest,32)
            m.flags = f"(= {a} {b})", f"(bvult {b} {a})"
        else:
            lift(m,body,pc-base,end-base)
        pc = end
    assert pc == base+stop


def insertion(body):
    b = min(body)
    m = Lift()
    for reg,name in (("%rdi","rows"),("%rsi","used"),("%rdx","record"),("%rsp","frame")):
        m.write(reg,m.var(name),64)
    m.var("active",1)
    m.write("%cl",resize("active",1,8),8)
    m.lines.append(f"(assert (bvule used {bv(165,64)}))")
    block(body,b,"push %rbp\npush %r14\npush %rbx")
    steps(m,body,4,0x15)
    block(body,b+0x15,"data16 cs nopw 0x0(%rax,%rax,1)")
    equal(m,"%rax",bv(0,64))
    equal(m,"%r10",bv(0,64))
    equal(m,"%r8","(bvlshr record (_ bv32 64))")
    m.write("%rax",m.var("at"),64)
    m.write("%r10",m.var("i"),64)
    m.lines.append(f"(assert (bvult i {bv(165,64)}))")
    klass = m.var("rowClass",32)
    m.write("0x4(%rdi,%r10,8)",klass,32)
    # Any arbitrary prefix of the 165 rows: the last eligible boundary wins.
    equal(m,"%rdi","rows")
    block(body,b+0x27,"cmp %r8d,0x4(%rdi,%r10,8)")
    steps(m,body,0x20,0x60)
    cc = "((_ extract 63 32) record)"
    cond = f"(and (bvult i used) (or (= {cc} #x00000000) (bvule rowClass {cc})))"
    equal(m,"%rax",f"(ite {cond} (bvadd i (_ bv1 64)) at)")
    equal(m,"%r10","(bvadd i (_ bv1 64))")
    equal(m,"%r8","(bvlshr record (_ bv32 64))")
    m.checks.append(f"(= {m.flags[0]} (= i (_ bv164 64)))")
    block(body,b+0x60,f"jne {b+0x20:x}")
    steps(m,body,0x62,0x6d)
    equal(m,"%r9",bv(0,64))
    equal(m,"%r10",bv(0,64))
    block(body,b+0x6d,"nopl (%rax)")
    # The prefix now has its final at. R10 carries the predecessor before
    # overwriting this index, including for an insertion at the beginning.
    m.write("%rax","at",64)
    m.write("%r9","i",64)
    m.write("%r10",m.var("previous"),64)
    m.write("(%rdi,%r9,8)",m.var("old"),64)
    equal(m,"%rdi","rows")
    block(body,b+0x70,"mov (%rdi,%r9,8),%r11")
    block(body,b+0xbf,"mov %rbx,(%rdi,%r9,8)")
    steps(m,body,0x70,0xd0)
    equal(m,"(%rdi,%r9,8)","(ite (and (= active #b1) (= at i)) record "
          "(ite (and (= active #b1) (bvult at i) (bvule i used)) previous old))")
    equal(m,"%r10","old")
    equal(m,"%r9","(bvadd i (_ bv1 64))")
    equal(m,"%rax","at")
    m.checks.append(f"(= {m.flags[0]} (= i (_ bv164 64)))")
    for reg,name in (("%rdi","rows"),("%rsi","used"),("%rdx","record"),("%rsp","frame")):
        equal(m,reg,name)
    equal(m,"%cl",resize("active",1,8),8)
    block(body,b+0xd0,f"jne {b+0x70:x}\npop %rbx\npop %r14\npop %rbp\nret")
    # Lift's symbolic memory cells name disjoint locations. Bind every access
    # to those cells and the public row indices; stack scratch never aliases rows.
    for pc, (_,asm) in body.items():
        if not b+0x20 <= pc < b+0xd0 or "(" not in asm or asm.startswith(("nop","lea")):
            continue
        addr, = re.findall(r"(?:-?0x[0-9a-f]+)?\([^)]*\)",asm)
        assert addr == {0x27:"0x4(%rdi,%r10,8)", 0x70:"(%rdi,%r9,8)",
                        0xbf:"(%rdi,%r9,8)"}.get(pc-b,"-0x8(%rsp)")
    return query(m,m.checks)


def fold(body, lookup, insert, admitted):
    """One complete 24-byte batch row, with independent lookup result per part."""
    m = Lift()
    base = min(body)
    reg = "%r12" if admitted else "%rax"
    used_reg = "%r13" if admitted else "%rbp"
    row_base = 0x540 if admitted else 0x560
    ordered = row_base - 1320
    m.var("frame")
    m.write("%rsp","frame",64)
    m.var("row")
    m.write(reg,"row",64)
    m.write(used_reg,m.var("used"),64)
    m.lines.append("(assert (bvule used (_ bv165 64)))")
    m.var("priorOverflow",1)
    if not admitted:
        m.write("%r12b",resize("priorOverflow",1,8),8)
    m.var("scalar",32)
    m.var("length",32)
    fields = ["scalar","length"] + [m.var(f"part{i}",32) for i in range(4)]
    for i, field in enumerate(fields):
        # Loop induction: row register starts at 20, advances 24 each round.
        addr = f"{row_base - 20 + 4*i:#x}(%rsp,{reg},1)"
        m.write(addr,field,32)
    expect_used = "used"
    expect_overflow = "(= priorOverflow #b1)"
    lookup_count = insert_count = 0
    stop = 0x1dc if admitted else 0x220
    pc = base+0x80
    while pc < base+stop:
        end, asm = body[pc]
        if asm.startswith("call "):
            target = int(asm.split()[1],16)
            if lookup_count == insert_count:
                i = lookup_count
                assert target == lookup and i < 4
                equal(m,"%edi",fields[2+i],32)
                equal(m,"%rsi",bv(0,64))
                equal(m,"%rdx",bv(810,64))
                lookup_count += 1
            else:
                i = insert_count
                assert target == insert
                present = f"(and (distinct scalar #xffffffff) (bvugt length {bv(i,32)}))"
                active = f"(and {present} (bvult {expect_used} (_ bv165 64)))"
                equal(m,"%rdi",f"(bvadd frame {bv(ordered,64)})")
                equal(m,"%rsi",expect_used)
                equal(m,"%rdx",f"(concat class{i} part{i})")
                equal(m,"%cl",f"(ite {active} #x01 #x00)",8)
                expect_overflow = f"(or {expect_overflow} (and {present} (= {expect_used} (_ bv165 64))))"
                m.lines.append(f"(define-fun used{i} () (_ BitVec 64) "
                               f"(bvadd {expect_used} (ite {active} (_ bv1 64) (_ bv0 64))))")
                expect_used = f"used{i}"
                insert_count += 1
            for r in ("rax","rdi","rsi","rdx","rcx","r8","r9","r10","r11"):
                m.write("%"+r,m.var(f"clobber_{pc-base}_{r}"),64)
            m.flags = None
            if target == lookup:
                m.write("%eax",m.var(f"class{i}",32),32)
        else:
            if "(" in asm:
                addr, = re.findall(r"(?:0x[0-9a-f]+)?\([^)]*\)",asm)
                batch_cells = [f"{row_base-20+4*j:#x}(%rsp,{reg},1)" for j in range(6)]
                if addr in batch_cells:
                    equal(m,reg,"row")
                    assert asm.startswith(("mov "+addr+",", "cmpl $0xffffffff,"+addr))
                elif asm.startswith("lea "):
                    assert addr == f"{ordered:#x}(%rsp)"
                else:
                    assert not admitted and addr in ("0xb(%rsp)","0xc(%rsp)","0x10(%rsp)")
                    # These disjoint scratch cells have widths 1, 4 and 8.
                    assert any(asm.startswith(prefix) for prefix in
                               ("mov %cl,0xb(", "and 0xb(", "mov %edx,0xc(", "cmpl $",
                                "mov %rax,0x10(", "mov 0x10("))
            steps(m,body,pc-base,end-base)
        pc = end
    assert lookup_count == insert_count == 4
    equal(m,"%rsp","frame")
    equal(m,used_reg,expect_used)
    equal(m,reg,"(bvadd row (_ bv24 64))")
    m.checks.append(f"(= {m.flags[0]} (= row {bv(0xc8c-24,64)}))")
    block(body,pc,f"jne {base+0x80:x}")
    if admitted:
        equal(m,"%r15",f"(bvadd frame {bv(ordered,64)})")
    else:
        equal(m,"%r12b",f"(ite {expect_overflow} #x01 #x00)",8)
    return query(m,m.checks)


def output_word(body, admitted):
    m = Lift()
    base = min(body)
    start, end = (0x210,0x236) if admitted else (0x260,0x288)
    used_reg = "%r13" if admitted else "%rbp"
    addr = ("0x18" if admitted else "0x38") + "(%rsp,%rcx,8)"
    dest = "(%r8,%rcx,4)"
    for reg,name in (("%rsp","frame"),("%rcx","i"),("%rax","limit"),("%r8","chars"),(used_reg,"used")):
        m.write(reg,m.var(name),64)
    block(body,base+start,f"mov {addr},%esi")
    m.write(addr,m.var("scalar",32),32)
    m.write(dest,m.var("old",32),32)
    steps(m,body,start,end)
    equal(m,dest,"(ite (bvult i used) scalar old)",32)
    equal(m,"%rcx","(bvadd i (_ bv1 64))")
    for reg,name in (("%rsp","frame"),("%rax","limit"),("%r8","chars"),(used_reg,"used")):
        equal(m,reg,name)
    m.checks.append(f"(= {m.flags[0]} (= (bvadd i (_ bv1 64)) limit))")
    block(body,base+end,f"jne {base+start:x}")
    return query(m,m.checks)


def boundaries(image, body, pack, scan, admitted):
    """Connect cleared allocations, initial accumulators, copy span and result ABI."""
    b = min(body)
    slots = resolver_slots(image)
    if admitted:
        assert block(body,b+0x20,"""mov %rcx,0x8(%rsp)
mov %rdx,0x10(%rsp)
mov %rsi,%r15
mov %rdi,%rbp
lea 0x540(%rsp),%rbx
xor %r13d,%r13d""") == b+0x3b
        slot(body,0x3b,r"mov (-?0x[0-9a-f]+)\(%rip\),%r14",slots,"memset_ifunc")
        block(body,b+0x42,f"""mov $0xc78,%edx
mov %rbx,%rdi
xor %esi,%esi
call *%r14
mov %rbp,%rdi
mov %r15,%rsi
mov %rbx,%rdx
call {pack:x}
mov %rbx,%rdi
call {scan:x}
lea 0x18(%rsp),%rdi
mov $0x528,%edx
xor %esi,%esi
call *%r14
mov $0x14,%r12d
nopw 0x0(%rax,%rax,1)""")
        block(body,b+0x1e2,f"""mov 0x8(%rsp),%rcx
cmp $0xa5,%rcx
mov $0xa5,%eax
cmovb %rcx,%rax
test %rcx,%rcx
mov 0x10(%rsp),%r8
je {b+0x238:x}
xor %ecx,%ecx
mov %rsp,%rdx
cs nopw 0x0(%rax,%rax,1)""")
        slot(body,0x242,r"mov (-?0x[0-9a-f]+)\(%rip\),%r14",slots,"memset_ifunc")
        block(body,b+0x238,"mov $0x528,%edx\nmov %r15,%rdi\nxor %esi,%esi")
        block(body,b+0x249,"""call *%r14
mov %r15,(%rsp)
mov %rsp,%rax
mov $0xc78,%edx
lea 0x540(%rsp),%rbx
mov %rbx,%rdi
xor %esi,%esi
call *%r14
mov %rbx,0x18(%rsp)
lea 0x18(%rsp),%rax
mov %r13,%rax""")
    else:
        block(body,b+0x20,"""mov %r8,0x28(%rsp)
mov %rcx,0x20(%rsp)
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,0x30(%rsp)
lea 0x560(%rsp),%r12
xor %ebp,%ebp""")
        slot(body,0x3f,r"mov (-?0x[0-9a-f]+)\(%rip\),%r15",slots,"memset_ifunc")
        block(body,b+0x46,f"""mov $0xc78,%edx
mov %r12,%rdi
xor %esi,%esi
call *%r15
mov %r14,%rdi
mov %rbx,%rsi
mov %r12,%rdx
call {pack:x}
mov %r12,%rdi
call {scan:x}
lea 0x38(%rsp),%rdi
mov $0x528,%edx
xor %esi,%esi
call *%r15
mov $0x14,%eax
xor %r12d,%r12d""")
        block(body,b+0x226,f"""lea 0x38(%rsp),%r14
mov 0x28(%rsp),%rbx
cmp $0xa5,%rbx
mov $0xa5,%eax
cmovb %rbx,%rax
test %rbx,%rbx
mov 0x20(%rsp),%r8
je {b+0x28a:x}
xor %ecx,%ecx
lea 0x18(%rsp),%rdx
data16 data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)""")
        block(body,b+0x28a,"mov $0x528,%edx\nmov %r14,%rdi\nxor %esi,%esi")
        slot(body,0x294,r"call \*(-?0x[0-9a-f]+)\(%rip\)",slots,"memset_ifunc")
        block(body,b+0x29a,f"""mov %r14,0x18(%rsp)
lea 0x18(%rsp),%rax
cmp %rbx,%rbp
seta %al
or %al,%r12b
test $0x1,%r12b
mov 0x30(%rsp),%rbx
je {b+0x2c0:x}
movb $0x0,0x1(%rbx)
mov $0x1,%al
jmp {b+0x2c6:x}
mov %rbp,0x8(%rbx)
xor %eax,%eax
mov %al,(%rbx)
mov $0xc78,%edx
lea 0x560(%rsp),%r14
mov %r14,%rdi
xor %esi,%esi""")
        slot(body,0x2da,r"call \*(-?0x[0-9a-f]+)\(%rip\)",slots,"memset_ifunc")
        block(body,b+0x2e0,"mov %r14,0x38(%rsp)\nlea 0x38(%rsp),%rax\nmov %rbx,%rax")
    frame_size = 0x11b8 if admitted else 0x11d8
    block(body,b,f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub ${frame_size-0x1000:#x},%rsp""")
    block(body,b+(0x275 if admitted else 0x2ed),f"""add ${frame_size:#x},%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def check(image, code):
    insert = code("11fixed_order6insert")
    lookup = code("14combining_scan6lookup")
    pack = code("19decomposition_batch4pack")
    scan = code("19decomposition_batch8scan_all")
    def verify(body, proof, changes):
        solve(solver_path(),proof(body),["sat","unsat"])
        for offset,mutation in changes:
            changed = body.copy()
            pc = min(body)+offset
            changed[pc] = changed[pc][0],mutation
            solve(solver_path(),proof(changed),["sat","sat"])
    verify(insert, insertion, [(0x2c,"setb %bl"), (0xa6,"not %rbx")])
    for admitted, name in ((True,"8admitted"), (False,"9formatted")):
        caller = code("13ordered_batch"+name)
        boundaries(image,caller,min(pack),min(scan),admitted)
        def fold_row(body):
            return fold(body,min(lookup),min(insert),admitted)
        verify(caller,fold_row,[(0x13d,"setb %bpl")] if admitted else [(0x210,"or %r13b,%r12b")])
        verify(caller,lambda body: output_word(body,admitted),
               [(0x227 if admitted else 0x278,"xor (%rsp),%esi" if admitted else "xor 0x18(%rsp),%esi")])
