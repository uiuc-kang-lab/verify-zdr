"""Connect each native packer store to the group and token consumed by BPE."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import query
from check_token import Lift, bv, resize
from check_wipe import block


def store_step(body, lookup):
    b = min(body)
    block(body,b,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
mov %r9,%rbx
mov %r8d,%r14d
mov %ecx,%ebp
mov 0x50(%rsp),%r15
mov 0x48(%rsp),%r13d
mov 0x40(%rsp),%r12
xor %eax,%eax
mov %rsp,%rcx
xor %r8d,%r8d""")
    block(body,b+0x30,f"cmp %r8,%rsi\nje {b+0xf8:x}")
    block(body,b+0x5c,f"cmp $0x105,%r8\njne {b+0x30:x}\nmovzbl %al,%edi\ncall {lookup:x}")

    m = Lift()
    m.lines[0] = "(set-logic QF_AUFBV)"
    m.lines.append("(declare-const raw (Array (_ BitVec 64) (_ BitVec 8)))")
    index, source, at = (m.var(name) for name in ("i","source","at"))
    inc = f"(bvadd i {bv(1,64)})"
    m.lines.append(f"(assert (bvult i {bv(261,64)}))")

    def gathered(count):
        return f"(ite (bvult source {count}) (select raw source) #x00)"

    m.write("%r8",index,64)
    m.write("%rdx",source,64)
    m.write("%al",gathered(index),8)
    m.write("(%rdi,%r8,1)","(select raw i)",8)
    m.block(body,b+0x39,b+0x5c)
    checks = [f"(= {m.read('%al',8)} {gathered(inc)})",
              f"(= {m.read('%r8',64)} {inc})"]
    # byte_token's independent table proof supplies the 32-bit return in EAX.
    literal = m.var("literal",1)
    ident, token, group = (m.var(name,32) for name in ("id","byte_token","grp"))
    m.write("%r14b",resize(literal,1,8),8)
    m.write("%ebp",ident,32)
    m.write("%eax",token,32)
    # mov %rsp,%rcx only takes the spill address. All mask loads/stores
    # reference the same private stack word.
    m.block(body,b+0x6d,b+0x82)
    value = m.read("%ebp",32)
    checks.append(f"(= {value} (ite (= literal #b1) id byte_token))")
    block(body,b+0x82,"""movd %ebp,%xmm1
movd %r13d,%xmm0
punpckldq %xmm1,%xmm0
xor %eax,%eax""")
    m.write("%rax",index,64)
    m.write("%r12",at,64)
    m.block(body,b+0xa0,b+0xaf)
    mask = m.read("(%rsp)",32)
    block(body,b+0xaf,"""movd (%rsp),%xmm1
mov %rdx,(%rsp)
movd (%rsp),%xmm2
punpckldq %xmm2,%xmm1
movq (%rbx,%rax,8),%xmm2
movdqa %xmm0,%xmm3
pand %xmm1,%xmm3
pandn %xmm2,%xmm1
por %xmm3,%xmm1
movq %xmm1,(%rbx,%rax,8)""")
    block(body,b+0xdb,f"""inc %rax
cmp $0x105,%rax
jne {b+0xa0:x}
decq (%r15)
add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    # The low two lanes are the group then token. A qword store updates
    # just slot i. Prove the prefix invariant at an arbitrary observed j,
    # including the sentinel at 261, which the physical loop never writes.
    m.var("j")
    m.lines.append(f"(assert (bvule j {bv(261,64)}))")
    for field, new in (("groups",group),("tokens",value)):
        m.lines.append(f"(declare-const {field} (Array (_ BitVec 64) (_ BitVec 32)))")
        def prefix(j, count):
            return f"(ite (and (= {j} at) (bvult {j} {count})) {new} (select {field} {j}))"
        before = prefix("i","i")
        written = f"(bvor (bvand (bvnot {mask}) {before}) (bvand {mask} {new}))"
        checks.append(f"(= (ite (= j i) {written} {prefix('j','i')}) {prefix('j',inc)})")
    return query(m,checks)


def check(code):
    body = code("16record_segmenter5store")
    lookup = min(code("10bpe_tables10byte_token"))
    solve(solver_path(),store_step(body,lookup),["sat","unsat"])
    for offset, register in ((0x3f,"%r9b"),(0xa5,"%dl")):
        changed = body.copy()
        pc = min(body)+offset
        block(body,pc,f"sete {register}")
        changed[pc] = body[pc][0],f"setne {register}"
        solve(solver_path(),store_step(changed,lookup),["sat","sat"])
