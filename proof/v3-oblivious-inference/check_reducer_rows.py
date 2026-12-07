"""Bind the compiled reducer's cached pairs to prepare and refresh."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_token import Lift, bv, resize
from check_wipe import block


def refresh_step(body, *, connected=False):
    base = min(body)
    m = Lift()
    i, pos = m.var("i"), m.var("p")
    group, other = m.var("g",32), m.var("h",32)
    m.lines += [f"(assert (bvult i {bv(261,64)}))", f"(assert (bvule p {bv(261,64)}))"]
    m.write("%r8",i,64)
    m.write("%r13",pos,64)
    m.write("%rbp",f"(bvsub p {bv(1,64)})",64)
    m.write("%esi",group,32)
    m.write("0x8(%r14,%r8,8)",other,32)
    pairs = {name:[m.var(name+field,32) for field in ("_rank","_token")]
             for name in ("current","shifted","left","right")}
    vectors = {"%xmm0":pairs["right"],"%xmm1":pairs["left"]}
    flags = None
    stored_pair = None
    address_checks = []
    if connected:
        for reg,name in (("%rbx","rows"),("%r14","slots"),("%rsp","frame")):
            m.write(reg,m.var(name),64)
        cursor = "(bvadd rows (bvmul i (_ bv12 64)))"
        m.write("%rax",cursor,64)
    pc = base+0x150
    while pc < base+0x242:
        pc, asm = body[pc]
        op, operands = asm.split()
        src, *rest = re.split(r",(?![^()]*\))",operands)
        dst = rest[-1] if rest else src
        if connected and op != "lea":
            for arg in (src,dst):
                if "(" not in arg:
                    continue
                if arg in ("(%rax)","0x8(%rax)"):
                    address_checks.append(f"(= {m.read('%rax',64)} {cursor})")
                elif arg == "(%rbx,%rdi,4)":
                    address_checks.append(f"(= {m.read('%rbx',64)} rows)")
                    address_checks.append(f"(= {m.read('%rdi',64)} (bvmul (_ bv3 64) following))")
                elif arg == "0x8(%r14,%r8,8)":
                    address_checks.extend((f"(= {m.read('%r14',64)} slots)",f"(= {m.read('%r8',64)} i)"))
                else:
                    assert arg == "0x10(%rsp)"
                    address_checks.append(f"(= {m.read('%rsp',64)} frame)")
        if op == "lea":
            forms = {"0x1(%r8)":f"(bvadd {m.read('%r8',64)} {bv(1,64)})",
                     "(%rdx,%rdx,2)":f"(bvmul {m.read('%rdx',64)} {bv(3,64)})"}
            m.write(dst,forms[src],64)
        elif op in ("movd","movq","movdqa","punpckldq","pand","pandn","por"):
            if op == "movd":
                vectors[dst] = [m.read(src,32),bv(0,32)]
            elif op == "movdqa":
                vectors[dst] = vectors[src]
            elif op == "punpckldq":
                vectors[dst] = [vectors[dst][0],vectors[src][0]]
            elif op == "movq":
                if src == "(%rax)":
                    vectors[dst] = pairs["current"]
                elif src == "(%rbx,%rdi,4)":
                    idx = f"(ite (bvult i {bv(260,64)}) (bvadd i {bv(1,64)}) {bv(260,64)})"
                    m.checks.append(f"(= {m.read('%rdi',64)} (bvmul {bv(3,64)} {idx}))")
                    vectors[dst] = pairs["shifted"]
                else:
                    assert dst == "(%rax)" and stored_pair is None
                    stored_pair = vectors[src]
                    for j, word in enumerate(vectors[src]):
                        ordinary = f"(ite (bvugt i p) {pairs['shifted'][j]} {pairs['current'][j]})"
                        center = f"(ite (= i p) {pairs['right'][j]} {ordinary})"
                        prev = f"(and (= (bvadd i {bv(1,64)}) p) (bvult p {bv(261,64)}))"
                        m.checks.append(f"(= {word} (ite {prev} {pairs['left'][j]} {center}))")
            else:
                values = []
                for a,b in zip(vectors[dst],vectors[src]):
                    a = f"(bvnot {a})" if op == "pandn" else a
                    values.append(f"({'bvor' if op=='por' else 'bvand'} {a} {b})")
                vectors[dst] = values
        else:
            n = 8*width(dst if dst.startswith("%") else src)
            a, b = m.read(src,n), m.read(dst,n)
            if op == "cmp":
                flags = f"(= {b} {a})", f"(bvult {b} {a})"
            elif op == "mov":
                m.write(dst,a,n)
            elif op == "movzbl":
                m.write(dst,resize(m.read(src,8),8,32),32)
            elif op in ("setb","sete"):
                m.write(dst,f"(ite {flags[op=='setb']} #x01 #x00)",8)
            elif op == "cmovb":
                m.write(dst,f"(ite {flags[1]} {a} {b})",n)
            elif op == "sbb":
                m.write(dst,f"(bvsub (bvsub {b} {a}) (ite {flags[1]} {bv(1,n)} {bv(0,n)}))",n)
                flags = None
            elif op == "neg":
                m.write(dst,f"(bvneg {a})",n)
                flags = None
            elif op in ("and","xor"):
                m.write(dst,f"(bv{op} {b} {a})",n)
                flags = None
            else:
                raise ValueError(f"unexpected row instruction {asm}")
    assert stored_pair is not None and pc == base+0x242
    internal = f"(and (= g h) (bvult g {bv(261,32)}))"
    m.checks.append(f"(= {m.read('0x8(%rax)',8)} (ite {internal} #x01 #x00))")
    # The next iteration receives the previous right group and i+1.
    m.checks.append(f"(= {m.read('%edx',32)} h)")
    m.checks.append(f"(= {m.read('%rcx',64)} (bvadd i {bv(1,64)}))")
    if connected:
        from check_reducer_cache_values import connect
        carry_checks = [f"(= {m.read('%edx',32)} h)",
                        f"(= {m.read('%rcx',64)} (bvadd i (_ bv1 64)))",
                        f"(= {m.read('%rax',64)} {cursor})"]
        for reg,name in (("%rbx","rows"),("%r14","slots"),("%rsp","frame"),("%r13","p")):
            carry_checks.append(f"(= {m.read(reg,64)} {name})")
        carry_checks.append(f"(= {m.read('%rbp',64)} (bvsub p (_ bv1 64)))")
        for reg,name in (("%xmm0","right"),("%xmm1","left")):
            carry_checks.extend(f"(= {held} {initial})" for held,initial
                                in zip(vectors[reg],pairs[name]))
        connect(m, pairs, stored_pair)
        m.checks.extend(address_checks + carry_checks)
    return "\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])


def check(image, code):
    body = code("16record_segmenter6PinnedEBa_")
    b = min(body)
    check_round_calls(image,code,body)
    from check_reducer_cache_values import check_cache
    check_cache(body, refresh_step)
    solve(solver_path(),refresh_step(body),["sat","unsat"])
    # Preserve the loop, memory schedule and table results while selecting
    # the wrong neighbor on a merge, or swapping one pair's token lane.
    for off,old,new in ((0x17d,"sete %r10b","setb %r10b"),
                        (0x204,"punpckldq %xmm5,%xmm2","punpckldq %xmm6,%xmm2")):
        pc = b+off
        block(body,pc,old)
        changed = body.copy()
        changed[pc] = body[pc][0],new
        solve(solver_path(),refresh_step(changed),["sat","sat"])


def check_round_calls(image, code, body):
    from check_bpe_tables_native import indirect_target

    b = min(body)
    get = min(code("19record_piece_merges9PairTable3get"))
    choose = min(code("19record_piece_merges10choose_row"))
    compact = min(code("19record_piece_merges7compact"))
    gather = min(code("19record_piece_merges6gather"))
    for off in (0x44,0xfd,0x116):
        assert indirect_target(image,body[b+off]) == get
    # The first iteration carries slot zero. Each subsequent iteration
    # uses its preceding right-hand slot as the new left-hand slot.
    block(body,b+0xe,"""mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,0x28(%rsp)
mov (%rsi),%r13d
mov 0x4(%rsi),%esi
lea 0x8(%rdx),%r15
mov $0x1,%r12d""")
    block(body,b+0x30,"""mov (%r14,%r12,8),%eax
mov %eax,0xc(%rsp)
mov 0x4(%r14,%r12,8),%ebp
mov 0x28(%rsp),%rdi
mov %ebp,%edx""")
    block(body,b+0x4a,f"""mov 0xc(%rsp),%edi
cmp %edi,%r13d
sete %cl
cmp $0x105,%r13d
setb %sil
and %cl,%sil
mov %eax,-0x8(%r15)
mov %edx,-0x4(%r15)
mov %sil,(%r15)
add $0xc,%r15
inc %r12
mov %edi,%r13d
mov %ebp,%esi
cmp $0x106,%r12
jne {b+0x30:x}
lea 0x10(%rsp),%r12
xor %eax,%eax
mov 0x28(%rsp),%r15""")
    # The chooser returns rank, position and replacement. Compact writes
    # the same slot array from which all three subsequent gathers read.
    block(body,b+0x90,f"""mov %rax,0x30(%rsp)
mov %r12,%rdi
mov %rbx,%rsi
call {choose:x}
mov 0x14(%rsp),%r13d
mov 0x18(%rsp),%edx
mov %r14,%rdi
mov %r13d,%esi
call {compact:x}
mov %r13,%rbp
sub $0x1,%rbp
mov %rbp,%rsi
mov $0x0,%eax
cmovb %rax,%rsi
mov %r14,%rdi
call {gather:x}
mov %eax,0x1c(%rsp)
mov %r14,%rdi
mov %r13,%rsi
call {gather:x}
mov %eax,0xc(%rsp)
lea 0x1(%r13),%rsi
mov %r14,%rdi
call {gather:x}
mov %eax,0x20(%rsp)
mov %r15,%rdi
mov 0x1c(%rsp),%esi
mov 0xc(%rsp),%edx""")
    block(body,b+0x103,"""mov %eax,0x1c(%rsp)
mov %edx,0x24(%rsp)
mov %r15,%rdi
mov 0xc(%rsp),%esi
mov 0x20(%rsp),%edx""")
    block(body,b+0x11c,"""mov (%r14),%esi
movd %edx,%xmm1
movd %eax,%xmm0
punpckldq %xmm1,%xmm0
movd 0x24(%rsp),%xmm2
movd 0x1c(%rsp),%xmm1
punpckldq %xmm2,%xmm1
mov %rbx,%rax
xor %r8d,%r8d""")
    block(body,b+0x242,f"""add $0xc,%rax
mov %edx,%esi
mov %rcx,%r8
cmp $0x105,%rcx
jne {b+0x150:x}
mov 0x30(%rsp),%rax
inc %rax
cmp $0x104,%rax
jne {b+0x90:x}""")
