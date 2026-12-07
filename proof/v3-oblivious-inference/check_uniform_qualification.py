"""Check fixed-width authenticated response qualification and checkpoint publication on x86."""
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_fixed_checkpoint_record import predicate
from check_pack_bounds import solver_path
from check_wipe import block


def routine(image, *parts, kind="t"):
    name, = (name for name in image.names.values() if all(part in name for part in parts))
    return instructions(image.path, name, kind)


def check_record(image):
    record = routine(image,"18genuine_checkpoint6record9qualifies")
    predicate(record, solver_path())
    pc = min(record)+0x5a
    block(record,pc,"cmpl $0x31413356,(%rdi)")
    changed = record.copy()
    changed[pc] = record[pc][0], "cmpl $0x31413357,(%rdi)"
    try:
        predicate(changed, solver_path())
    except ValueError as error:
        if "client reply proof failed" not in str(error):
            raise
    else:
        raise AssertionError("accepted a changed answer tag")
    return min(record)


def check_body(image, body):
    b = min(body)
    block(body,b,f"""push %rax
mov 0x10(%rdi),%rdx
cmp $0xa,%rdx
jb {b+0x5c:x}
mov 0x8(%rdi),%rax
add $0xa,%rax
cmp $0x1a,%rdx""")
    # The public allocation length, not the authenticated used field, selects
    # the address. The smaller representable fallback is an actual zero block.
    end, asm = body[b+0x17]
    disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rcx",asm).groups()
    assert image.data(".rodata",end+int(disp,16),16) == bytes(16)
    block(body,end,"""cmovae %rax,%rcx
cmpq $0x1a,0x18(%rdi)
sete %al
mov %eax,%edx
neg %dl
mov %dl,0x7(%rsp)
lea 0x7(%rsp),%rdx
movdqu (%rcx),%xmm0
movzbl 0x7(%rsp),%ecx
movd %ecx,%xmm1
punpcklbw %xmm1,%xmm1
pshuflw $0x0,%xmm1,%xmm1
pshufd $0x44,%xmm1,%xmm1
pand %xmm0,%xmm1
movdqu %xmm1,(%rsi)
pop %rcx
ret""")
    # Follow each x86 shuffle lane for the two possible setcc results. The
    # pand therefore copies every loaded bit or clears every loaded bit.
    for exact in (0,1):
        mask = -exact & 255
        vector = bytes([mask])+bytes(15)
        unpacked = bytes(value for value in vector[:8] for _ in range(2))
        words = unpacked[:2]*4 + unpacked[8:]
        broadcast = b"".join(words[4*i:4*i+4] for i in (0,1,0,1))
        assert broadcast == bytes([mask])*16


def check_qualifier(image, record):
    body = routine(image,"8Response15copy_fixed_bodyKj10_")
    check_body(image,body)
    # Same shape and read count, but lets secret logical length select
    # between the zero region and the response's address.
    changed = body.copy()
    access = min(body)+1
    block(body,access,"mov 0x10(%rdi),%rdx")
    changed[access] = body[access][0], "mov 0x18(%rdi),%rdx"
    try:
        check_body(image,changed)
    except ValueError as error:
        if "different instruction:" not in str(error):
            raise
    else:
        raise AssertionError("accepted logical length as the source address selector")
    q = routine(image,"12nitro_client22response_qualification9qualifies")
    start = min(q)
    end = block(q,start,f"""push %rbp
push %r14
push %rbx
sub $0x10,%rsp
mov %rdi,%rbx
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%r14
mov %r14,%rsi
call {min(body):x}
mov %eax,%ebp
mov %r14,%rdi
call {record:x}
and %bpl,%al
cmpb $0x0,0x20(%rbx)
sete %cl
and %cl,%al""")
    for i in range(16):
        offset = f"{i:#x}" if i else ""
        end = block(q,end,f"movb $0x0,{offset}(%rsp)")
    block(q,end,"add $0x10,%rsp\npop %rbx\npop %r14\npop %rbp\nret")
    return start


def constructor(image):
    body = routine(image,"8Response25from_padded_adapter_parts",kind="T")
    b = min(body)
    # Successfully delivered fields satisfy these four guards: status <= 3,
    # 10 <= used <= initialized length, and noncomplete implies used == 10.
    # All four failure edges are untaken on that domain.
    block(body,b,f"""push %rbx
mov 0x10(%rsi),%r8
test %dl,%dl
setne %al
cmp $0xa,%rcx
setne %r9b
test %r9b,%al
jne {b+0x41:x}
cmp $0x3,%dl
ja {b+0x41:x}
cmp $0xa,%rcx
jb {b+0x41:x}
cmp %r8,%rcx
ja {b+0x41:x}
mov 0x10(%rsi),%rax
mov %rax,0x10(%rdi)
movups (%rsi),%xmm0
movups %xmm0,(%rdi)
mov %rcx,0x18(%rdi)
mov %dl,0x20(%rdi)
mov %rdi,%rax
pop %rbx
ret""")
    return b


def check_worker(image, worker, qualifier, publish, receive):
    w = min(worker)
    block(worker,w+0x35,f"lea 0x28(%rsp),%rdi\ncall {receive:x}\nmov 0x190(%rsp),%edi")
    assert image.names[indirect_target(image,worker[w+0x46])] == "__libc_close"
    block(worker,w+0x4c,f"""mov 0x28(%rsp),%rcx
mov 0x30(%rsp),%rax
cmp $0xffffffffffffffff,%rcx
je {w+0xb2:x}
mov 0x48(%rsp),%rdx
mov %rdx,0x20(%rsp)
movups 0x38(%rsp),%xmm0
movups %xmm0,0x10(%rsp)
mov %rcx,(%rsp)
mov %rax,0x8(%rsp)
mov %rsp,%rdi
call {qualifier:x}
mov 0x8(%rbx),%rdi
mov 0x20(%rsp),%rcx
mov %rcx,0x70(%rsp)
movups (%rsp),%xmm0
movups 0x10(%rsp),%xmm1
movaps %xmm1,0x60(%rsp)
movaps %xmm0,0x50(%rsp)
mov (%rbx),%rcx
movzbl %al,%edx
lea 0x50(%rsp),%rsi
call {publish:x}
add $0x1a0,%rsp
pop %rbx
ret""")


def check_publish(image, body):
    p = min(body)
    block(body,p+0xe,f"""mov %edx,%ebp
mov %rdi,%r12
mov (%rsi),%r14
mov 0x8(%rsi),%r15
mov 0x10(%rsi),%r13
mov $0x1,%edx
xor %eax,%eax
lock cmpxchg %edx,(%rdi)
jne {p+0x42d:x}""")
    # On the uncontended, unpoisoned path the only remaining pre-clock
    # branch reads a process-global panic counter.
    end, op = body[p+0x2f]
    disp, = re.fullmatch(r"mov (0x[0-9a-f]+)\(%rip\),%rax", op).groups()
    panic_global = end + int(disp,16)
    block(body,end,f"""mov (%rax),%rax
shl $1,%rax
test %rax,%rax
jne {p+0x44d:x}""")
    block(body,p+0x45,f"""lea 0x4(%r12),%rbx
movzbl 0x4(%r12),%eax
test %al,%al
je {p+0x11b:x}""")
    block(body,p+0x11b,"""mov %rbx,0x8(%rsp)
mov %ebp,(%rsp)
mov %rcx,%rbx
mov %rsi,%rbp
movl $0x0,0x4(%rsp)
xorps %xmm0,%xmm0
movaps %xmm0,0x10(%rsp)
lea 0x10(%rsp),%rsi
mov $0x1,%edi""")
    assert image.names[indirect_target(image,body[p+0x143])] == "__clock_gettime"
    block(body,p+0x149,f"""test %eax,%eax
je {p+0x29a:x}""")
    block(body,p+0x29a,f"""imul $0x3b9aca00,0x10(%rsp),%rcx
add 0x18(%rsp),%rcx
mov %rbp,%rax
add $0x18,%rax
cmp %rcx,%rbx
seta %cl
mov (%rsp),%ebp
and %cl,%bpl
mov 0x8(%r12),%rsi
cmp $0xffffffffffffffff,%rsi
je {p+0x3cc:x}""")
    block(body,p+0x3cc,f"""mov %r14,0x8(%r12)
mov %r15,0x10(%r12)
mov %r13,0x18(%r12)
movups (%rax),%xmm0
movups %xmm0,0x20(%r12)
mov %bpl,0x30(%r12)
cmpb $0x0,0x4(%rsp)
jne {p+0x40d:x}""")
    end, op = body[p+0x3f0]
    disp, = re.fullmatch(r"mov (0x[0-9a-f]+)\(%rip\),%rax", op).groups()
    assert end+int(disp,16) == panic_global
    block(body,end,f"""mov (%rax),%rax
movabs $0x7fffffffffffffff,%rcx
test %rcx,%rax
jne {p+0x511:x}
xor %eax,%eax
xor %ecx,%ecx
xchg %ecx,(%r12)
cmp $0x2,%ecx
je {p+0x503:x}
add $0x28,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def check_allocation(image):
    body = routine(image,"12SecretBuffer3new",kind="T")
    b = min(body)
    block(body,b,f"""push %r15
push %r14
push %rbx
mov %rsi,%rbx
test %rsi,%rsi
jns {b+0x1c:x}""")
    block(body,b+0x1c,f"je {b+0x45:x}\nmov %rdi,%r15")
    assert "___rust_no_alloc_shim" in image.names[indirect_target(image,body[b+0x21])]
    block(body,b+0x27,"mov $0x1,%r14d\nmov $0x1,%esi\nmov %rbx,%rdi")
    assert "___rust_alloc_zeroed" in image.names[indirect_target(image,body[b+0x35])]
    block(body,b+0x3b,f"test %rax,%rax\nje {b+0x10:x}\nmov %r15,%rdi\njmp {b+0x4a:x}")
    block(body,b+0x4a,"""mov %rbx,(%rdi)
mov %rax,0x8(%rdi)
mov %rbx,0x10(%rdi)
mov %rdi,%rax
pop %rbx
pop %r14
pop %r15
ret""")


def check_receive(image, body, cover, construct):
    p = min(body)
    get_alloc, alloc_call, alloc_offset = (0x46b,0x475,0x40) if cover else (0x1a5,0x1af,0x50)
    end, asm = body[p+get_alloc]
    disp, = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),%r13",asm).groups()
    assert "12SecretBuffer3new" in image.names[image.slots[end+int(disp,16)]]
    block(body,p+alloc_call,f"""add $0xa,%rbx
lea {alloc_offset:#x}(%rsp),%rdi
mov %rbx,%rsi
call *%r13""")
    call, status, used, cond, saved, to, moved, ctor = (
        (0x4e5,0x60,0x68,0x568,0x50,0x70,0x80,0x523) if cover else
        (0x24d,0x68,0x70,0x2d6,0x60,0xc0,0xd0,0x291))
    instruction = body[p+call][1]
    assert instruction.startswith("call ") and "16read_and_deliver" in image.names[int(instruction[5:],16)]
    block(body,body[p+call][0],f"""add $0x20,%rsp
cmpb $0x3,{status:#x}(%rsp)
jne {p+cond:x}
mov {used:#x}(%rsp),%rcx
movzbl {status+1:#x}(%rsp),%edx
mov {saved:#x}(%rsp),%rax
mov %rax,{moved:#x}(%rsp)
movups {alloc_offset:#x}(%rsp),%xmm0
movaps %xmm0,{to:#x}(%rsp)
lea 0xd8(%rsp),%rdi
lea {to:#x}(%rsp),%rsi""")
    assert indirect_target(image,body[p+ctor]) == construct
    failed = 0x621 if cover else 0x381
    block(body,body[p+ctor][0],f"""cmpq $0xffffffffffffffff,0xd8(%rsp)
je {p+failed:x}
mov 0xf8(%rsp),%rax
mov 0x8(%rsp),%r13
mov %rax,0x20(%r13)
movups 0xd8(%rsp),%xmm0
movups 0xe8(%rsp),%xmm1
movups %xmm1,0x10(%r13)
movups %xmm0,0x0(%r13)""")


def check_readers(image):
    genuine = routine(image,"18genuine_checkpoint3runNtNt","NCNvB4_15genuine_request")
    g = min(genuine)
    block(genuine,g+0x278,"lea 0x38(%rsp),%r14")
    block(genuine,g+0x502,"""movups (%r14),%xmm0
movups 0x10(%r14),%xmm1
movups 0x20(%r14),%xmm2
movaps %xmm2,0xc0(%rsp)
movaps %xmm1,0xb0(%rsp)
movaps %xmm0,0xa0(%rsp)
movq $0xffffffffffffffff,0x38(%rsp)""")
    block(genuine,g+0x53e,f"""xor %ebx,%ebx
xor %eax,%eax
xchg %eax,0x30(%rsp)
cmp $0x2,%eax
je {g+0x9f7:x}
mov 0xa0(%rsp),%r15
cmp $0xffffffffffffffff,%r15
je {g+0x564:x}
mov 0xc8(%rsp),%ebx""")
    block(genuine,g+0x5cf,"mov $0x2,%al\nlock cmpxchg %bl,0x0(%rbp)")
    cover = routine(image,"6scoped5scopeNCINvNt","17client_checkpoint3run")
    c = min(cover)
    block(cover,c+0x31f,"""movups 0x8(%r14),%xmm0
movups 0x18(%r14),%xmm1
movups 0x28(%r14),%xmm2
movaps %xmm2,0x70(%rsp)
movaps %xmm1,0x60(%rsp)
movaps %xmm0,0x50(%rsp)
movq $0xffffffffffffffff,0x8(%r14)""")
    end = block(cover,c+0x3ac,f"""mov 0x50(%rsp),%r12
xor %ebx,%ebx
cmp $0xffffffffffffffff,%r12
je {c+0x3bd:x}
mov 0x78(%rsp),%ebx
mov %bl,0xb0(%rsp)
lea 0x14(%rsp),%rdi
lea 0xb0(%rsp),%rsi
mov $0x1,%edx""")
    assert "5Write9write_all" in image.names[int(cover[end][1].split()[1],16)]


def check_checkpoint_publication(image):
    check_allocation(image)
    construct = constructor(image)
    qualified = check_qualifier(image,check_record(image))
    publish = routine(image,"12nitro_client22checkpoint_publication7publish")
    for role, target in (("17client_checkpoint","13cover_request00"),("18genuine_checkpoint","7requestB15_")):
        receive = routine(image,"22request_with_admission",target)
        worker = routine(image,"28___rust_begin_short_backtraceNCNCINv",role+"3run")
        check_receive(image,receive,role=="17client_checkpoint",construct)
        check_worker(image,worker,qualified,min(publish),min(receive))
    check_publish(image,publish)
    check_readers(image)
