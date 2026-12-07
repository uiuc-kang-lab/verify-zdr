"""Connect the compiled UTF-8 encoder, placement sweep and bounded result."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift, bv, resize
from check_wipe import block


def execute(m, body, start, stop):
    base = min(body)
    pc = base+start
    while pc < base+stop:
        end, asm = body[pc]
        op, operand = asm.split(maxsplit=1)
        if op in ("setae","seta"):
            eq, below = m.flags
            condition = f"(not {below})" if op == "setae" else f"(not (or {eq} {below}))"
            m.write(operand, f"(ite {condition} #x01 #x00)",8)
        elif asm == "lea (%rsi,%r11,1),%rax":
            m.write("%rax",f"(bvadd {m.read('%rsi',64)} {m.read('%r11',64)})",64)
        elif asm == "lea (%rax,%rcx,1),%rbx":
            m.write("%rbx",f"(bvadd {m.read('%rax',64)} {m.read('%rcx',64)})",64)
        else:
            lift(m, body, pc-base, end-base)
        pc = end


def scalar_spec(m):
    # Source scalar() constructs a fully specified four-byte scratch word,
    # including inactive continuation bytes for the shorter code points.
    for name,limit in (("two",127),("three",2047),("four",65535)):
        m.lines.append(f"(define-fun {name} () Bool (bvugt cp {bv(limit,32)}))")
    def byte(prefix,shift,mask):
        return f"(bvor {bv(prefix,8)} (bvand {bv(mask,8)} ((_ extract {shift+7} {shift}) cp)))"
    low,mid,high = (byte(128,s,63) for s in (0,6,12))
    first = f"(ite four {byte(240,18,7)} (ite three {byte(224,12,15)} (ite two {byte(192,6,31)} {byte(0,0,127)})))"
    m.lines += [f"(define-fun word () (_ BitVec 32) (concat {low} (ite four {mid} {low}) (ite four {high} (ite three {mid} {low})) {first}))",
                "(define-fun valid () Bool (and (bvult cp #x00110000) (or (bvult cp #x0000d800) (bvugt cp #x0000dfff))))"]
    size = bv(1,64)
    for flag in ("two","three","four"):
        size = f"(bvadd {size} (ite {flag} {bv(1,64)} {bv(0,64)}))"
    m.lines += [f"(define-fun size () (_ BitVec 64) {size})"]


def bounded(body):
    m = Lift()
    for operand,name,bits in (("%rdx","used",64),("%rcx","i",64),("%bl","full",8),
                              ("%r13b","invalid",8),("0x40(%rsp)","count",64),
                              ("0x48(%rsp)","dest",64),("0x50(%rsp)","capacity",64),
                              ("(%rax,%rcx,4)","cp",32)):
        m.write(operand,m.var(name,bits),bits)
    m.lines += [f"(assert (bvule used {bv(261,64)}))",
                "(assert (and (bvule full #x01) (bvule invalid #x01)))"]
    execute(m,body,0x4b,0x1ed)
    def equals(reg,n,spec):
        return f"(= {m.read(reg,n)} {spec})"
    scalar_spec(m)
    m.lines += ["(define-fun live () Bool (and (bvult i count) (= invalid #x00) (= full #x00)))",
                f"(define-fun fits () Bool (bvule (bvadd used size) {bv(261,64)}))",
                "(define-fun active () Bool (and live valid fits))"]
    checks = [equals("%r8d",32,"word"),equals("%r9d",32,"(ite active #x00000001 #x00000000)"),
              equals("%rcx",64,"size"),equals("%rdx",64,"used"),equals("%rdi",64,"dest"),
              equals("%rsi",64,"capacity")]
    # place preserves the SysV callee-saved registers and this caller's stack.
    for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
        m.write("%"+reg,m.var("clobber_"+reg),64)
    execute(m,body,0x1f2,0x233)
    return query(m,checks+[
        equals("%r13b",8,"(ite (and live (not valid)) #x01 invalid)"),
        equals("%bl",8,"(ite (and live valid (not fits)) #x01 full)"),
        equals("%rdx",64,f"(ite active (bvadd used size) used)"),
        equals("%rcx",64,f"(bvadd i {bv(1,64)})"),
        f"(= {m.flags[0]} (= i {bv(164,64)}))"])


def admitted(body):
    m = Lift()
    for reg,name,bits in (("%r13","used",64),("%r12","i",64),("0x10(%rsp)","count",64),
                          ("0x18(%rsp)","dest",64),("0x20(%rsp)","capacity",64),
                          ("0x0(%rbp,%r12,4)","cp",32),("%rbp","chars",64)):
        m.write(reg,m.var(name,bits),bits)
    execute(m,body,0x3b,0x159)
    scalar_spec(m)
    live = "(bvult i count)"
    checks = [f"(= {m.read(reg,n)} {expected})" for reg,n,expected in
              (("%r8d",32,"word"),("%r9d",32,f"(ite {live} #x00000001 #x00000000)"),
               ("%rdi",64,"dest"),("%rsi",64,"capacity"),("%rdx",64,"used"),("%rcx",64,"size"))]
    for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
        m.write("%"+reg,m.var("clobber_"+reg),64)
    execute(m,body,0x15e,0x175)
    return query(m,checks+[f"(= {m.read('%r13',64)} (ite {live} (bvadd used size) used))",
                           f"(= {m.read('%r12',64)} (bvadd i {bv(1,64)}))",
                           f"(= {m.read('%rbp',64)} chars)", f"(= {m.flags[0]} (= i {bv(164,64)}))"])


def placement(body):
    m = Lift()
    for reg,name,bits in (("%rdx","start",64),("%rcx","size",64),("%r8d","word",32),
                          ("%r9b","active",8),("%rdi","dest",64),("%rsi","capacity",64)):
        m.write(reg,m.var(name,bits),bits)
    m.lines += [f"(assert (and (bvuge size {bv(1,64)}) (bvule size {bv(4,64)}) (bvule start {bv(261,64)})))",
                "(assert (bvule active #x01))"]
    execute(m,body,0xb,0x40)
    checks = [f"(= {m.read('%r13',64)} {bv(0,64)})"]
    invariant = ["%rax","%r10","%r11","%r8","%bl","%bpl","%cl","%r9b","%rdi","%rdx","%rsi"]
    before = [m.read(r,8 if r in ("%bl","%bpl","%cl","%r9b") else 64) for r in invariant]
    m.write("%r13",m.var("j"),64)
    address = "(%rdi,%r13,1)"
    result = m.var("oldbyte",8)
    m.write(address,result,8)
    execute(m,body,0x49,0xf0)
    for k in range(4):
        sel = f"(and (= active #x01) (bvugt size {bv(k,64)}) (= j (bvadd start {bv(k,64)})))"
        result = f"(ite {sel} ((_ extract {k*8+7} {k*8}) word) {result})"
    for r,old in zip(invariant,before):
        checks.append(f"(= {m.read(r,8 if r in ('%bl','%bpl','%cl','%r9b') else 64)} {old})")
    return query(m,checks+[f"(= {m.read(address,8)} {result})",
                           f"(= {m.read('%r13',64)} (bvadd j {bv(1,64)}))",
                           f"(= {m.flags[0]} (= j {bv(260,64)}))"])


def check(place, encoder, *, admitted_path=False):
    block(place,min(place),"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\npush %rax")
    block(place,min(place)+0xf6,"add $0x8,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    if admitted_path:
        b = min(encoder)
        block(encoder,b+0xe,"mov %r8,0x20(%rsp)\nmov %rcx,0x18(%rsp)\nmov %rdx,0x10(%rsp)\nmov %rsi,0x8(%rsp)\nmov %rdi,%rbp\nxor %r13d,%r13d\nmov %rsp,%r15\nxor %r12d,%r12d")
        block(encoder,b+0x159,f"call {min(place):x}")
        block(encoder,b+0x175,f"jne {b+0x30:x}\nmov %r13,%rax")
        controls = [(admitted,encoder,0x7e,"or $0x80,%r9b","or $0xc0,%r9b"),
                    (admitted,encoder,0x142,"setb %r14b","sete %r14b")]
    else:
        check_bounded_result(encoder)
        controls = [(bounded,encoder,0x167,"cmp $0xfffff800,%ecx","cmp $0xfffff801,%ecx"),
                    (bounded,encoder,0x125,"or $0x80,%r9d","or $0xc0,%r9d")]
    controls.append((placement,place,0x96,"lea 0x2(%rdx),%r12","lea 0x1(%rdx),%r12"))
    solver = solver_path()
    for proof,body,off,original,mutation in controls:
        solve(solver,proof(body),["sat","unsat"])
        pc = min(body)+off
        block(body,pc,original)
        changed = body.copy()
        changed[pc] = body[pc][0],mutation
        solve(solver,proof(changed),["sat","sat"])


def check_bounded_result(encoder):
    b = min(encoder)
    block(encoder,b+0x2c,"xor %edx,%edx\nxor %ecx,%ecx\nxor %r13d,%r13d\nxor %ebx,%ebx")
    block(encoder,b+0x239,f"""test $0x1,%r13b
je {b+0x24a:x}
mov 0x18(%rsp),%rax
movb $0x3,0x1(%rax)
jmp {b+0x258:x}
test $0x1,%bl
mov 0x18(%rsp),%rax
je {b+0x25c:x}
movb $0x1,0x1(%rax)
mov $0x1,%cl
jmp {b+0x262:x}
mov %rdx,0x8(%rax)
xor %ecx,%ecx
mov %cl,(%rax)""")
