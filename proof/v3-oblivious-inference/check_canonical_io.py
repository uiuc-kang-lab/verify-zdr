"""Check the actual native transport cursors reached by both canonical client roles."""
import re
from check_bpe_tables_native import indirect_target
from check_timed_poll import dominates, dominates_any
from check_cache import instructions
from check_client_receipt import transfer
from check_wipe import block
from check_sqrt import output
from check_receipt_read import error_tags


def routines(image):
    def routine(marker):
        (entry, name), = ((pc, n) for pc, n in image.names.items() if marker in n)
        return entry, instructions(image.path, name, "t")

    def adapter(body, pc, reg, suffix):
        nxt, asm = body[pc]
        match = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),"+reg, asm)
        assert match
        dest = image.names[image.slots[nxt + int(match[1],16)]]
        assert suffix in dest
        if suffix != "8protocol7io_step":
            assert "9TcpStream" in dest
        return image.slots[nxt + int(match[1],16)]

    return routine, adapter


def check_inline_request(write,w,adapter,z3):
    block(write,w+0x1a4,f"""mov 0x2e8(%rsp),%rbp
test %rbp,%rbp
je {w+0x20a:x}
mov 0x20(%rsp),%rax
mov (%rax),%r15
xor %ebx,%ebx""")
    adapter(write,w+0x1bb,"%r14","5Write5write")
    adapter(write,w+0x1c2,"%r13","8protocol7io_step")
    block(write,w+0x1c9,f"jmp {w+0x1df:x}")
    transfer(write,z3,1085,w+0x1df,w+0x1ec,w+0x1d0,w+0x20a,w+0x278,"%rbx",
             {"%r15":"stream","%r12":"base","%rbp":"size"},
             "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13")


def check(image, z3):
    routine, adapter = routines(image)
    w, write = routine("19send_framed_request")
    r, read = routine("16read_and_deliver")
    callers = [(name,instructions(image.path,name,"t")) for name in image.names.values()
               if "22request_with_admission" in name and name.startswith("_RINvNt")]
    assert len(callers)==2 and sum("13cover_request" in name for name,_ in callers)==1
    for _,body in callers:
        assert sum(asm == f"call {w:x}" for _,asm in body.values()) == 1
        assert sum(asm == f"call {r:x}" for _,asm in body.values()) == 1
    check_inline_request(write,w,adapter,z3)
    block(read,r+0x62,f"""mov 0x130(%r12),%eax
add $0x22,%rax
cmp %rax,%r13
jne {r+0x183:x}
mov %r15,0x20(%rsp)
mov %rbp,0x18(%rsp)
mov 0x0(%rbp),%r15
xor %ebp,%ebp""")
    adapter(read,r+0x87,"%rbx","4Read4read")
    adapter(read,r+0x8e,"%r12","8protocol7io_step")
    block(read,r+0x95,f"jmp {r+0xaf:x}")
    transfer(read,z3,50,r+0xaf,r+0xbc,r+0xa0,r+0xdf,r+0x185,"%rbp",
             {"%r15":"stream","%r14":"base","%r13":"size"},
             "call *%rbx\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")

    # The current compiler outlines delivery and shares one ordinary
    # write_all loop between the header and the digest.
    d, deliver = routine("7receipt7deliver")
    block(read,r+0x128,"mov %r14,%r8\nmov %r13,%r9")
    block(read,r+0x14c,f"call {d:x}\nadd $0x20,%rsp\ncmp $0x1,%rax\njne {r+0x19f:x}")
    block(deliver,d+0xe,"mov %r9,%r12\nmov %r8,0x10(%rsp)")
    block(deliver,d+0xf2,"add $0xfffffffffffffffc,%r12\nmov 0x10(%rsp),%r9\nadd $0x4,%r9")
    block(deliver,d+0x11b,"mov %r9,0x18(%rsp)\npush %r10\nmov %rbx,%r15\npush %rbx\nmov %r12,%rbx\npush %r12")
    for offset, suffix in ((0x12e,"10Primitives4open"),(0x167,"10operations6unpack"),
                           (0x198,"7effects4Hash6sha256")):
        assert image.names[indirect_target(image,deliver[d+offset])].endswith(suffix)
    block(deliver,d+0x134,f"""add $0x20,%rsp
test $0x1,%al
je {d+0x1fb:x}
cmp %r12,%rdx
jne {d+0x212:x}""")
    block(deliver,d+0x16d,"mov %rax,%r13")
    block(deliver,d+0x181,f"""test $0x1,%r13b
je {d+0x220:x}
lea 0x28(%rsp),%rdi
mov 0x10(%rsp),%rsi
mov %rbx,%rdx""")
    # R9 (wire+4) was spilled *after* an eight-byte stack adjustment.
    # On return, 0x10(%rsp) holds that pointer. RBX holds wire.len()-4.
    block(deliver,d+0x10a,"sub $0x8,%rsp")
    wc = int(deliver[d+0x1b8][1].split()[1],16)
    assert "7effects2Io9write_all" in image.names[wc]
    block(deliver,d+0x19e,f"""movl $0x20000000,0x1c(%rsp)
lea 0x1c(%rsp),%rsi
mov $0x4,%edx
mov 0x20(%rsp),%r15
mov %r15,%rdi
call {wc:x}
test %al,%al
je {d+0x234:x}
lea 0x28(%rsp),%rsi
mov $0x20,%edx
mov %r15,%rdi
call {wc:x}
test %al,%al
je {d+0x234:x}
mov $0x1,%eax
jmp {d+0x222:x}""")
    for src,dst in ((0x13a,0x140),(0x143,0x149),(0x185,0x18b),(0x1bf,0x1c1),(0x1d5,0x1d7)):
        dominates(deliver,d+0x1d7,(d+src,d+dst))
    check_write_all(image,z3,adapter,wc,(4,32))


def check_write_all(image,z3,adapter,wc,lengths):
    writer=instructions(image.path,image.names[wc],"t")
    block(writer,wc+0x12,"mov %rdx,%r14\nmov %rsi,%r15\nmov (%rdi),%r12\nxor %r13d,%r13d")
    adapter(writer,wc+0x1e,"%rbp","5Write5write")
    adapter(writer,wc+0x25,"%rbx","8protocol7io_step")
    block(writer,wc+0x2c,f"jmp {wc+0x3b:x}")
    block(writer,wc+0x64,f"mov $0x1,%al\njmp {wc+0x6a:x}\nxor %eax,%eax")
    for length in lengths:
        transfer(writer,z3,length,wc+0x3b,wc+0x48,wc+0x30,wc+0x64,wc+0x68,"%r13",
                 {"%r12":"stream","%r15":"base","%r14":"size"},
                 "call *%rbp\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%rbx")


def check_contiguous_response(image,request,q,read,r,w,opener,adapter,z3,isolated=False):
    site = 0x2b4 if isolated else 0x2bf
    wc = int(request[q+site][1].split()[1],16)
    assert "7effects2Io9write_all" in image.names[wc]
    if isolated:
        block(request,q+0x2a6,f"""mov 0x158(%rsp),%rdi
mov %rbp,%rsi
mov %r12,%rdx
call {wc:x}
test %al,%al
je {q+0x611:x}""")
    else:
        block(request,q+0x2ac,f"""mov 0x158(%rsp),%rdi
mov %r13,%rsi
mov 0x2e0(%rsp),%rdx
call {wc:x}
test %al,%al
je {q+0x613:x}""")
    shift = 3 if isolated else 0
    check_write_all(image,z3,adapter,wc,(1085,))
    block(read,r+0x63,f"""mov 0x130(%r14),%eax
add $0x22,%rax
cmp %rax,%rbp
jne {r+0x30e+shift:x}
mov %r13,0x140(%rsp)
mov %r12,0x138(%rsp)
mov (%r12),%r13
xor %r15d,%r15d""")
    adapter(read,r+0x8e,"%r12","8protocol7io_step")
    block(read,r+0x95,f"jmp {r+0xaf:x}")
    tcp_read = read[r+0xbc]
    assert "9TcpStream" in image.names[indirect_target(image,tcp_read)]
    assert image.names[indirect_target(image,tcp_read)].endswith("4Read4read")
    transfer(read,z3,50,r+0xaf,r+0xbc,r+0xa0,r+0xe3,r+0x310+shift,"%r15",
             {"%r13":"stream","%rbx":"base","%rbp":"size"},
             tcp_read[1]+"\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
    block(read,r+0x152,f"call {opener:x}\nadd $0x20,%rsp\ncmp $0x1,%rax\njne {r+0x47b+shift:x}")
    block(read,r+0x165,"""mov %rdx,%r15
add $0xfffffffffffffffc,%rbp
add $0x4,%rbx
lea 0x148(%rsp),%r14
mov %r14,%rdi
mov %rbx,%rsi
mov %rbp,%rdx""")
    assert image.names[indirect_target(image,read[r+0x181])].endswith("7effects4Hash6sha256")
    block(read,r+0x187,f"""mov 0x138(%rsp),%rdi
mov %r14,%rsi
call {w:x}
test %al,%al
je {r+0x468+shift:x}""")
    # Entry into the receipt writer requires a successful open of this frame,
    # even when only the first header byte becomes visible before a stop.
    dominates(read,r+0x192,(r+0x15f,r+0x165))
    dominates(read,r+0x192,(r+0x181,r+0x187))


def check_atomic_response(image,read,r,w,opener,adapter,z3):
    block(read,r+0x62,f"""mov 0x130(%r12),%ecx
lea 0x22(%rcx),%rax
cmp %rax,%r13
jne {r+0x1aa:x}
mov %rcx,0x20(%rsp)
mov %r15,0x28(%rsp)
mov %r14,0x18(%rsp)
mov (%r14),%r15
xor %ebx,%ebx""")
    adapter(read,r+0x8b,"%r14","4Read4read")
    adapter(read,r+0x92,"%r12","8protocol7io_step")
    block(read,r+0x99,f"jmp {r+0xaf:x}")
    transfer(read,z3,50,r+0xaf,r+0xbc,r+0xa0,r+0xe0,r+0x1ac,"%rbx",
             {"%r15":"stream","%rbp":"base","%r13":"size"},
             "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
    block(read,r+0x11a,"mov %rbp,%rcx\nmov %r13,%r8")
    block(read,r+0x140,f"""call {opener:x}
add $0x20,%rsp
cmp $0x1,%rax
jne {r+0x1d9:x}
mov %rdx,%rbx
add $0xfffffffffffffffc,%r13
add $0x4,%rbp
lea 0x30(%rsp),%r14
mov %r14,%rdi
mov %rbp,%rsi
mov %r13,%rdx""")
    assert image.names[indirect_target(image,read[r+0x16c])].endswith("7effects4Hash6sha256")
    block(read,r+0x172,f"""mov 0x18(%rsp),%rdi
mov %r14,%rsi
call {w:x}
test %al,%al
je {r+0x1c6:x}""")
    dominates(read,r+0x17a,(r+0x14d,r+0x153))
    dominates(read,r+0x17a,(r+0x16c,r+0x172))


def check_placed_response(image,read,r,w,adapter,z3,routine):
    block(read,r+0x61,f"""mov 0x130(%r12),%eax
add $0x22,%rax
cmp %rax,%rbp
jne {r+0x16a:x}
mov %r15,0x18(%rsp)
mov %r13,0x10(%rsp)
mov 0x0(%r13),%r15
xor %r13d,%r13d""")
    adapter(read,r+0x87,"%rbx","4Read4read")
    adapter(read,r+0x8e,"%r12","8protocol7io_step")
    block(read,r+0x95,f"jmp {r+0xaf:x}")
    transfer(read,z3,50,r+0xaf,r+0xbc,r+0xa0,r+0xdf,r+0x16c,"%r13",
             {"%r15":"stream","%r14":"base","%rbp":"size"},
             "call *%rbx\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
    d, deliver = routine("7receipt7deliver")
    block(read,r+0x110,"mov %r14,%r8\nmov %rbp,%r9")
    block(read,r+0x134,f"call {d:x}\nadd $0x20,%rsp\ncmp $0x1,%rax\njne {r+0x185:x}")
    block(deliver,d+0xe,"mov %r9,%r14\nmov %r8,0x8(%rsp)")
    block(deliver,d+0xec,"add $0xfffffffffffffffc,%r14\nmov 0x8(%rsp),%r9\nadd $0x4,%r9")
    block(deliver,d+0x115,"mov %r9,0x10(%rsp)\npush %r10\npush %rbp\nmov %r14,%r12\npush %r14")
    for offset,suffix in ((0x125,"10Primitives4open"),(0x15e,"10operations6unpack"),(0x18e,"7effects4Hash6sha256")):
        assert image.names[indirect_target(image,deliver[d+offset])].endswith(suffix)
    block(deliver,d+0x17e,"lea 0x18(%rsp),%r14\nmov %r14,%rdi\nmov 0x8(%rsp),%rsi\nmov %r12,%rdx")
    block(deliver,d+0x194,f"mov 0x10(%rsp),%rdi\nmov %r14,%rsi\ncall {w:x}\ntest %al,%al\nje {d+0x1ff:x}")
    for src,dst in ((0x131,0x137),(0x13a,0x140),(0x17c,0x17e),(0x18e,0x194)):
        dominates(deliver,d+0x19c,(d+src,d+dst))


def check_single_receipt(image, z3, *, atomic=False, public_notification=False, placed=False, isolated=False, stack=False):
    if public_notification:
        from check_public_notification import check_image as check_latch
    elif atomic:
        from check_atomic_release import check as check_latch
    else:
        from check_latch_publication import check as check_latch
    if public_notification:
        check_latch(image,placed,isolated,stack)
    else:
        check_latch(image)
    routine, adapter = routines(image)
    r, read = routine("16read_and_deliver")
    w, writer = routine("18contiguous_receipt4send")
    if not placed:
        opener, _ = routine("10operations4open")
    q, request = routine("19send_framed_request")
    if public_notification and not (placed or isolated or stack):
        callers = []
        for role in ("17client_checkpoint3run","18genuine_checkpoint3run"):
            name, = [n for n in image.names.values() if "begin_short_backtraceNCNCINvNt" in n and role in n]
            callers.append(instructions(image.path,name,"t"))
    else:
        callers = [instructions(image.path,name,"t") for name in image.names.values()
                   if "22request_with_admission" in name and name.startswith("_RINvNt")]
    assert len(callers)==2
    for caller in callers:
        assert sum(asm==f"call {r:x}" for _,asm in caller.values())==1
        assert sum(asm==f"call {q:x}" for _,asm in caller.values())==1
    if atomic and not isolated:
        check_inline_request(request,q,adapter,z3)
        if placed:
            check_placed_response(image,read,r,w,adapter,z3,routine)
        else:
            check_atomic_response(image,read,r,w,opener,adapter,z3)
    else:
        check_contiguous_response(image,request,q,read,r,w,opener,adapter,z3,isolated)
    check_receipt_writer(writer,w,adapter,z3)


def check_receipt_writer(writer,w,adapter,z3):
    block(writer,w,"push %r15\npush %r14\npush %r12\npush %rbx\nsub $0x28,%rsp")
    block(writer,w+0xb,"""movl $0x20000000,0x4(%rsp)
movups (%rsi),%xmm0
movups 0x10(%rsi),%xmm1
movups %xmm1,0x18(%rsp)
movups %xmm0,0x8(%rsp)
mov (%rdi),%rbx
xor %r14d,%r14d""")
    adapter(writer,w+0x2a,"%r15","5Write5write")
    adapter(writer,w+0x31,"%r12","8protocol7io_step")
    block(writer,w+0x38,f"jmp {w+0x4c:x}")
    transfer(writer,z3,36,w+0x4c,w+0x5f,w+0x40,w+0x7e,w+0x82,"%r14",
             {"%rbx":"stream","%rsp":"base"},
             "call *%r15\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12",base_offset=4)
    block(writer,w+0x7e,f"mov $0x1,%al\njmp {w+0x84:x}\nxor %eax,%eax")
    block(writer,w+0x84,"add $0x28,%rsp\npop %rbx\npop %r12\npop %r14\npop %r15\nret")


def check_receipt_socket(image,writer,w,adapter):
    sock = adapter(writer,w+0x2a,"%r15","5Write5write")
    code = instructions(image.path,image.names[sock],"T")
    call = block(code,sock,"push %rbp\nmov %rsp,%rbp\npush %r14\npush %rbx\nmov (%rdi),%edi\nmov $0x4000,%ecx")
    send = indirect_target(image,code[call])
    assert image.names[send] in ("send","__libc_send","__send")
    block(code,code[call][0],f"""mov %rax,%rbx
mov %rax,%rdx
cmp $0xffffffffffffffff,%rax
jne {sock+0x47:x}""")
    # RBX holds the original send return across error handling and ABI calls.
    def rip(pc, pattern):
        nxt, op = code[pc]
        assert re.fullmatch(pattern,op)
        return nxt

    pc = rip(sock+0x20,r"call \*-?0x[0-9a-f]+\(%rip\)")
    pc = block(code,pc,"movslq (%rax),%rdx")
    pc = rip(pc,r"mov -?0x[0-9a-f]+\(%rip\),%rax")
    pc = block(code,pc,"mov (%rax),%rax")
    pc = rip(pc,r"lea -?0x[0-9a-f]+\(%rip\),%rcx")
    assert block(code,pc,f"cmp %rcx,%rax\njne {sock+0x55:x}\nshl $0x20,%rdx\nor $0x2,%rdx") == sock+0x47
    pc = rip(sock+0x55,r"lea -?0x[0-9a-f]+\(%rip\),%rdi")
    pc = block(code,pc,"mov %rdx,%r14")
    pc = rip(pc,r"call \*-?0x[0-9a-f]+\(%rip\)")
    block(code,pc,f"mov %r14,%rdx\njmp {sock+0x3f:x}")
    assert sum(op=="ret" for _,op in code.values()) == 1
    block(code,sock+0x47,"xor %eax,%eax\ncmp $0xffffffffffffffff,%rbx\nsete %al\npop %rbx\npop %r14\npop %rbp\nret")
    s = adapter(writer,w+0x31,"%r12","8protocol7io_step")
    step = instructions(image.path,image.names[s],"T")
    pc = block(step,s,f"""mov %rsi,%rdx
cmp $0x1,%rdi
jne {s+0x33:x}
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d""")
    nxt, load = step[pc]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rax",load)
    assert disp
    block(step,nxt,"movslq (%rax,%r14,4),%rcx\nadd %rax,%rcx\njmp *%rcx")
    block(step,s+0x33,"xor %eax,%eax\nret")
    error_tags(image.path,step,nxt+int(disp[1],16))


def check_worker_registration(image, genuine, z3):
    role = "18genuine_checkpoint3run" if genuine else "17client_checkpoint3run"
    (entry,name), = ((pc,n) for pc,n in image.names.items()
                     if "begin_short_backtraceNCNCINvNt" in n and role in n)
    code = instructions(image.path,name,"t")
    request = entry + (0x43 if genuine else 0x44)
    op, address = code[request][1].split()
    assert op=="call" and "22request_with_admission" in image.names[int(address,16)]
    close = block(code,code[request][0],"mov 0x180(%rsp),%edi")
    assert image.names[indirect_target(image,code[close])] == "__libc_close"
    clock = block(code,entry+(0x12d if genuine else 0x11e),"lea 0x40(%rsp),%rsi\nmov $0x1,%edi")
    assert image.names[indirect_target(image,code[clock])] == "__clock_gettime"
    success = entry + (0x2a4 if genuine else 0x292)
    block(code,code[clock][0],f"test %eax,%eax\nje {success:x}")
    deadline = "%r14" if genuine else "%r12"
    branch = block(code,success,f"imul $0x3b9aca00,0x40(%rsp),%rax\nadd 0x48(%rsp),%rax\ncmp %rax,({deadline})")
    opcode, target = code[branch][1].split()
    assert opcode=="jbe" and int(target,16) in code
    if genuine:
        from check_fixed_checkpoint_record import predicate
        body = entry+0x8a
        assert image.names[indirect_target(image,code[body])].endswith("8Response4body")
        reject_pc = code[entry+0x81][1].split()[1]
        block(code,entry+0x7c,f"cmpb $0x0,0x18(%rsp)\njne {reject_pc}\nmov %rsp,%rdi")
        check = block(code,code[body][0],f"cmp $0x10,%rdx\njne {reject_pc}\nmov %rax,%rdi")
        op, dest = code[check][1].split()
        assert op=="call" and image.names[int(dest,16)].endswith("18genuine_checkpoint6record9qualifies")
        predicate(instructions(image.path,image.names[int(dest,16)],"t"),z3)
        qualifying = block(code,code[check][0],f"test %al,%al\nje {reject_pc}")
        qualified_branch, = (pc for pc,(nxt,_) in code.items() if nxt==qualifying)
        for test in (entry+0x81,entry+0x94,qualified_branch):
            dominates(code,clock,(test,code[test][0]))
        store, = (pc for pc,(_,asm) in code.items() if asm=="movaps 0x40(%rsp),%xmm0"
                  and code[code[pc][0]][1]=="movaps 0x50(%rsp),%xmm1")
        block(code,store,"movaps 0x40(%rsp),%xmm0\nmovaps 0x50(%rsp),%xmm1\nmovups %xmm1,0x10(%r14)\nmovups %xmm0,(%r14)")
    else:
        store, = (pc for pc,(_,asm) in code.items() if asm=="mov %rbx,0x8(%r15)")
        block(code,store,"mov %rbx,0x8(%r15)\nmov %r14,0x10(%r15)\nmovups %xmm0,0x18(%r15)")
    dominates(code,clock,(close,code[close][0]))
    dominates(code,store,(branch,code[branch][0]))


def check_genuine_cut(image):
    # The preloaded image inlines the scoped coordinator in run; the early
    # image outlines it. Both copy and clear the same slot under its lock.
    scoped = [(pc,n) for pc,n in image.names.items()
              if "6scoped5scope" in n and "18genuine_checkpoint3run" in n]
    early = bool(scoped)
    (entry,name), = scoped or [(pc,n) for pc,n in image.names.items()
                               if n.startswith("_RINvNtCsfV") and "18genuine_checkpoint3run" in n]
    code = instructions(image.path,name,"t")
    if early:
        starts=(0x2ef,0x79f)
        copy="""movups 0x8(%r12),%xmm0
movups 0x18(%r12),%xmm1
movaps %xmm1,0x90(%rsp)
movaps %xmm0,0x80(%rsp)
movq $0xffffffffffffffff,0x8(%r12)"""
        take, load, timer, clock, stamp, gate, address = 0x330,"0x80(%rsp),%r12",0x169,0x35d,0x3a1,"%r15","(%r14)"
        saved, nsec = "0x10(%rsp)", "0x18(%rsp)"
    else:
        starts=(0x632,0xae1)
        copy="""movups (%r14),%xmm0
movups 0x10(%r14),%xmm1
movaps %xmm1,0xe0(%rsp)
movaps %xmm0,0xd0(%rsp)
movq $0xffffffffffffffff,0x48(%rsp)"""
        take, load, timer, clock, stamp, gate, address = 0x670,"0xd0(%rsp),%r15",0x393,0x691,0x6cb,"%r13","0x0(%rbp)"
        saved, nsec = "0x20(%rsp)", "0x28(%rsp)"
    for offset in starts:
        block(code,entry+offset,copy)
    after = block(code,entry+take,f"mov {load}\ncmp $0xffffffffffffffff,{load.split(',')[1]}\nsetne %bl")
    assert "5Armed4wait" in image.names[int(code[entry+timer][1].split()[1],16)]
    timer_result = "%r13" if early else "%r14"
    success = block(code,code[entry+timer][0],f"mov %rax,{timer_result}\ntest %rax,%rax")
    assert code[success][1].startswith("jne ")
    assert image.names[indirect_target(image,code[entry+clock])] == "__clock_gettime"
    block(code,entry+clock-5,"mov $0x1,%edi")
    block(code,code[entry+clock][0],f"test %eax,%eax\nje {entry+stamp:x}")
    limit = block(code,entry+stamp,f"imul $0x3b9aca00,{saved},%rax\nadd {nsec},%rax\ncmp %rax,{gate}")
    assert code[limit][1].startswith("jbe ")
    cas = block(code,code[limit][0],"mov $0x2,%al")
    block(code,cas,f"lock cmpxchg %bl,{address}")
    # On the ordinary path to the CAS, only the time check intervenes.
    assert all("%bl" not in op and "%rbx" not in op and "%ebx" not in op
               for pc,(_,op) in code.items() if after<=pc<entry+clock or entry+stamp<=pc<cas)
    dominates_any(code,entry+take,[(entry+s,code[entry+s][0]) for s in starts])
    dominates(code,entry+take,(success,code[success][0]))
    branch = code[code[entry+clock][0]][0]
    dominates(code,cas,(branch,entry+stamp))
    dominates(code,cas,(limit,code[limit][0]))
    dominates(code,cas,(entry+take,code[entry+take][0]))


def check_cover_reply_cursor(image):
    (entry,name), = ((pc,n) for pc,n in image.names.items() if n.endswith("12nitro_client13cover_request"))
    code = instructions(image.path,name,"t")
    def call(marker):
        pc, = (pc for pc,(_,asm) in code.items() if asm.startswith("call ") and "*" not in asm
               and marker in image.names.get(int(asm.split()[1],16),""))
        return pc
    preload = call("14read_preloaded")
    prepare = call("default_read_exact")
    early = preload-entry==0x142
    reader = int(code[preload][1].split()[1],16)
    body = instructions(image.path,image.names[reader],"t")
    exact = code[prepare][1]
    block(body,reader+0x28,f"mov %rsp,%rsi\nmov $0x41,%edx\nmov %rax,%rdi\n{exact}\ntest %rax,%rax\njne {reader+0x5f:x}\nmovzbl (%rsp),%r14d\ncmp $0x40,%r14")
    block(body,reader+0x5f,"mov %rax,0x8(%rbx)\nmovq $0x0,(%rbx)")
    field, result = ("0x460","%r12") if early else ("0x40","%rbp")
    loaded = block(code,code[preload][0],f"mov {field}(%rsp),{result}\ntest {result},{result}")
    assert code[loaded][1].startswith("je ")
    block(code,prepare-5,"mov $0x1,%edx")
    branch = block(code,code[prepare][0],"test %rax,%rax")
    accepted = entry+(0x26d if early else 0x249)
    block(code,branch,f"je {accepted:x}")
    field = "0xf" if early else "0xb"
    assert code[prepare-10][1]==f"lea {field}(%rsp),%rsi"
    decision = block(code,accepted,f"cmpb $0x1,{field}(%rsp)")
    assert code[decision][1].startswith("jne ")
    encode = entry+(0x516 if early else 0x3e6)
    assert "encode_request" in image.names[indirect_target(image,code[encode])]
    for edge in ((preload,code[preload][0]),(loaded,code[loaded][0]),(branch,accepted),(decision,code[decision][0])):
        dominates(code,encode,edge)


def check_cover_ticket(image):
    (entry,name), = ((pc,n) for pc,n in image.names.items()
                     if "6scoped5scope" in n and "17client_checkpoint3run" in n)
    code = instructions(image.path,name,"t")

    def call_site(suffix):
        sites = []
        for pc,ins in code.items():
            op = ins[1]
            if op.startswith("call "):
                addr = indirect_target(image,ins) if "*" in op else int(op[5:],16)
                if suffix in image.names.get(addr,""):
                    sites.append(pc)
        site, = sites
        return site

    wait = call_site("5Armed4wait")
    write = call_site("5Write9write_all")
    read = call_site("default_read_exact")
    latch = call_site("Dispatcher5latch")
    stdin = call_site("5stdio5stdin")
    clone = call_site("18try_clone_to_owned")
    early = code[stdin][0]-entry == 0x35c
    slot = "%r15" if early else "%r14"
    copied = []
    for pc,(_,op) in code.items():
        if op==f"movups 0x8({slot}),%xmm0":
            block(code,pc,f"""movups 0x8({slot}),%xmm0
movups 0x18({slot}),%xmm1
movaps %xmm1,0x30(%rsp)
movaps %xmm0,0x20(%rsp)
movq $0xffffffffffffffff,0x8({slot})""")
            copied.append((pc,code[pc][0]))
    assert len(copied)==2
    dominates_any(code,write,copied)
    assert block(code,code[stdin][0],f"""movl $0x0,{('0x48' if early else '0x50')}(%rsp)
lea 0xa0(%rsp),%rdi
lea {('0x48' if early else '0x50')}(%rsp),%rsi""")==clone
    branch = block(code,code[clone][0],"cmpl $0x1,0xa0(%rsp)")
    start = entry+(0x393 if early else 0x397)
    block(code,branch,f"jne {start:x}")
    assert block(code,start,"""mov 0xa4(%rsp),%eax
mov %eax,0x14(%rsp)
mov 0x20(%rsp),%r15
cmp $0xffffffffffffffff,%r15
setne %bl
setne 0xa0(%rsp)
lea 0x14(%rsp),%rdi
lea 0xa0(%rsp),%rsi
mov $0x1,%edx""")==write
    dominates(code,write,(branch,start))
    check = block(code,code[write][0],"test %rax,%rax")
    failure = entry+(0x429 if early else 0x421)
    start_read = block(code,check,f"jne {failure:x}")
    assert block(code,start_read,"lea 0x14(%rsp),%rdi\nlea 0x13(%rsp),%rsi\nmov $0x1,%edx")==read
    accepted = block(code,code[read][0],f"test %rax,%rax\njne {failure:x}\nmovzbl 0x13(%rsp),%eax\ncmp %bl,%al")
    target = entry + (0x409 if early else 0x40d)
    block(code,accepted,f"jbe {target:x}")
    args = ("mov 0x88(%rsp),%rcx\nmov (%rcx),%rdi\nmov 0x8(%rcx),%rsi\nmovzbl %al,%edx"
            if early else "movzbl %al,%esi\nmov %r12,%rdi")
    assert block(code,target,args)==latch
    wait_test = block(code,code[wait][0],"mov %rax,%r14\ntest %rax,%rax")
    assert code[wait_test][1].startswith("jne ")
    dominates(code,write,(wait_test,code[wait_test][0]))
    dominates(code,latch,(check,start_read))
    dominates(code,latch,(accepted,target))

    # The other client-to-owner writes on this protocol are one-byte cues.
    writer = code[write][1]
    for label,marker,offset,fd_slot in (
            (b"P","12nitro_client13cover_request",0x15c if early else 0x149,
             "0x14" if early else "0xc"),
            (b"A","22request_with_admission",0x1c1,"0x40")):
        (base,symbol), = ((pc,n) for pc,n in image.names.items()
                           if (n.endswith(marker) if label==b"P" else marker in n and "13cover_request" in n))
        body = instructions(image.path,symbol,"t")
        after,load = body[base+offset]
        disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",load)
        assert disp and image.data(".rodata",after+int(disp[1],16),1)==label
        site = block(body,after,f"lea {fd_slot}(%rsp),%rdi\nmov $0x1,%edx")
        assert [pc for pc,(_,op) in body.items() if op==writer]==[site]


def check_fixed_input_cursor(image,z3):
    routine, adapter = routines(image)
    w, writer = routine("18contiguous_receipt4send")
    check_receipt_writer(writer,w,adapter,z3)
    check_receipt_socket(image,writer,w,adapter)
    check_cover_reply_cursor(image)
    check_cover_ticket(image)
    check_genuine_cut(image)
    for genuine in (False,True):
        check_worker_registration(image,genuine,z3)
    d, deliver = routine("7receipt7deliver")
    block(deliver,d+0x19c,f"""call {w:x}
test %al,%al
je {d+0x1ff:x}
mov $0x1,%eax
jmp {d+0x1ed:x}""")
    block(deliver,d+0x1ff,f"""mov 0x80(%rsp),%rdi
xor %esi,%esi
mov 0x88(%rsp),%rdx
jmp {d+0x1e5:x}""")
    nxt, call = deliver[d+0x1e5]
    disp = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",call)
    assert disp
    slot = nxt + int(disp[1],16)
    resolver, = re.findall(rf"^0*{slot:x}\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$",
                           output("readelf","-Wr",image.path),re.M)
    assert re.search(rf"^{resolver.zfill(16)} i memset$",output("nm","-n",image.path),re.M)
    block(deliver,d+0x1eb,"""xor %eax,%eax
mov %r15,%rdx
add $0x38,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    _, reader = routine("16read_and_deliver")
    site, = (pc for pc,(_,asm) in reader.items() if asm == f"call {d:x}")
    branch = block(reader,site,f"call {d:x}\nadd $0x20,%rsp\ncmp $0x1,%rax")
    assert reader[branch][1].startswith("jne ")


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    from compare_response_decoder import Image
    from trusted_mailbox_epoch import CANONICAL_CLIENT, CONTIGUOUS_RECEIPT_CLIENT, ATOMIC_RELEASE_CLIENT, PUBLIC_NOTIFICATION_CLIENT, PLACED_NOTIFICATION_CLIENT, ISOLATED_LATCH_CLIENT, STACK_LATCH_CLIENT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("z3", type=Path)
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument("--contiguous-receipt", action="store_true")
    profile.add_argument("--atomic-release", action="store_true")
    profile.add_argument("--public-notification",action="store_true")
    profile.add_argument("--placed-notification",action="store_true")
    profile.add_argument("--isolated-latch",action="store_true")
    profile.add_argument("--stack-latch",action="store_true")
    profile.add_argument("--fixed-input-cursor",choices=("preloaded","early-cutoff"))
    args = parser.parse_args()
    if args.fixed_input_cursor:
        from trusted_mailbox_epoch import PRELOADED_CLIENT, EARLY_CUTOFF_CLIENT
        pin = PRELOADED_CLIENT if args.fixed_input_cursor == "preloaded" else EARLY_CUTOFF_CLIENT
        check_fixed_input_cursor(Image(args.client,pin),args.z3)
        print("verified the linked receipt cursor, local delivery, cover ticket byte and genuine cutoff latch")
        raise SystemExit(0)
    args.public_notification = args.public_notification or args.placed_notification or args.isolated_latch or args.stack_latch
    if args.contiguous_receipt or args.atomic_release or args.public_notification:
        pin = ATOMIC_RELEASE_CLIENT if args.atomic_release else CONTIGUOUS_RECEIPT_CLIENT
        if args.public_notification:
            pin = PLACED_NOTIFICATION_CLIENT if args.placed_notification else PUBLIC_NOTIFICATION_CLIENT
        if args.isolated_latch:
            pin = ISOLATED_LATCH_CLIENT
        if args.stack_latch:
            pin = STACK_LATCH_CLIENT
        check_single_receipt(Image(args.client,pin),args.z3,atomic=args.atomic_release or args.public_notification,
                             public_notification=args.public_notification,placed=args.placed_notification,isolated=args.isolated_latch,stack=args.stack_latch)
        print("verified request, response and single authenticated receipt cursors for bounded short returns")
        raise SystemExit(0)
    check(Image(args.client,CANONICAL_CLIENT),args.z3)
    print("verified canonical request, response and authenticated receipt cursors for all bounded short returns")
