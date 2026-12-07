"""Bind the refused-exchange admission bit to the native worker, slot and readers.

The checked normal path assumes completed authenticated transport, a successful
thread launch, ordinary SysV calls and memcpy semantics, an empty unpoisoned
slot, and a working monotonic clock. It proves the eligibility bit at these
endpoints. Scheduling, elapsed time and observation of later delivery require
separate evidence.
"""
import re

from check_bpe_tables_native import indirect_target
from check_record_address_flow import register
from check_tokenizer_memory_calls import resolver_slots, slot
from check_uniform_qualification import (check_allocation, check_qualifier, check_receive,
                                         check_record, constructor, routine)
from check_wipe import block


def saved_argument(body, reg, assign, use, noreturn=()):
    """Every ordinary path reaching use carries the definition at assign in a callee-saved register."""
    b = min(body)
    pending = [(b,False)]
    seen = set()
    reached = False
    while pending:
        pc, known = pending.pop()
        if (pc,known) in seen:
            continue
        seen.add((pc,known))
        if pc == b+use:
            assert known, f"redefined {reg} before use at {use:#x}"
            reached = True
            continue
        end, asm = body[pc]
        op, _, args = asm.partition(" ")
        if pc == b+assign:
            known = True
        elif op == "ret" or op in ("ud2","int3") or (op == "call" and pc-b in noreturn):
            continue
        elif op.startswith("j"):
            target = int(args,16)
            if target not in body:
                assert op == "jmp"  # tail call exits this activation
            else:
                pending.append((target,known))
            if op == "jmp":
                continue
        elif op not in ("cmp","cmpb","cmpq","cmpl","test","testb","call","push") and "nop" not in asm:
            dst = re.split(r",(?![^()]*\))",args)[-1]
            if dst.startswith("%") and register(dst) == reg:
                known = False
        if end in body:
            pending.append((end,known))
    assert reached


def check_capture(image, cover, worker, memcpy):
    role, role_call = (("17client_checkpoint","NCNvB4_13cover_request") if cover else
                       ("18genuine_checkpoint","NCNvB4_15genuine_request"))
    request = routine(image,role+"7requestNtNt",role_call)
    run = routine(image,role+"3runNtNt",role_call)
    r, c = min(request), min(run)
    call = 0x26f if cover else 0x299
    arg, saved = ("%edx",0x25d) if cover else ("%ecx",0x284)
    block(request,r+0x11,f"mov {arg},%ebp")
    saved_argument(request,"rbp",0x11,saved)
    if cover:
        block(request,r+saved,"""movzbl %bpl,%r8d
lea 0x4(%rsp),%rsi
mov %rbx,%rdi
mov %r14,%rdx
mov %r15,%rcx""")
    else:
        block(request,r+saved,"""movzbl %bpl,%r9d
lea 0xc(%rsp),%rdx
mov %rbx,%rdi
mov %r14,%rsi
mov %r15,%rcx
mov %r12,%r8""")
    block(request,r+call,f"call {c:x}")

    start, store, base = (0x21,0x147,0xe0) if cover else (0x24,0x184,0x110)
    block(run,c+start,f"mov %{'r8d' if cover else 'r9d'},%ebx")
    saved_argument(run,"rbx",start,store)
    block(run,c+store,f"mov %bl,{base+0x158:#x}(%rsp)")
    place,spawn_call = (0x177,0x198) if cover else (0x1b7,0x1d8)
    block(run,c+place,f"lea {base:#x}(%rsp),%rax\nmov %rax,(%rsp)")
    spawn = routine(image,"_RINvNtNtCsh0g7Hz38UNf_3std6thread9lifecycle15spawn_uncheckedNCNCINvNt",role+"3run")
    shim = routine(image,"_RNSNvYNCINvNtNt",role+"3run","9call_once6vtable")
    s, h = min(spawn), min(shim)
    block(run,c+spawn_call,f"call {s:x}")

    check_spawn(image, spawn, shim, worker, memcpy)
    return run


def check_spawn(image, spawn, shim, worker, memcpy, *, direct=False):
    s, h = min(spawn), min(shim)
    # The seventh SysV argument points at the 0x160-byte closure. Stack
    # allocation + six pushes + return address explain 0x200 at the load.
    block(spawn,s,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x1c8,%rsp")
    block(spawn,s+0x16e,"mov 0x200(%rsp),%rsi\nlea 0x60(%rsp),%rdi\nmov $0x160,%edx")
    block(spawn,s+0x1cb,"mov %rax,%r14\nlea 0x40(%rsp),%rsi\nmov $0x180,%edx\nmov %rax,%rdi")
    for pc in (0x180,0x1db):
        slot(spawn,pc,r"call \*(-?0x[0-9a-f]+)\(%rip\)",memcpy,"__new_memcpy_ifunc")
    block(spawn,s+0x219,"mov %r13,(%rax)\nmov %r14,0x8(%rax)")
    end, op = spawn[s+0x220]
    disp, = re.fullmatch(r"lea (0x[0-9a-f]+)\(%rip\),%rcx",op).groups()
    assert image.slots[end+int(disp,16)+24] == h
    at = block(spawn,end,"mov %rcx,0x10(%rax)\nmov %r15,%rdi\nmov %rax,%rsi")
    assert image.names[indirect_target(image,spawn[at])].endswith("6Thread3new")

    # The heap record begins with 0x20 bytes of thread metadata. The shim
    # copies the captured closure to its own stack and passes it to the worker.
    if direct:
        block(shim,h+0xe,"mov %rdi,%r14\nlea 0x20(%rdi),%rsi\nlea 0x198(%rsp),%rdi")
        slot(shim,0x1d,r"mov (-?0x[0-9a-f]+)\(%rip\),%rbx",memcpy,"__new_memcpy_ifunc")
        block(shim,h+0x24,"mov $0x160,%edx\ncall *%rbx")
        block(shim,h+0x4b,"lea 0x8(%rsp),%rdi\nlea 0x180(%rsp),%rsi\nmov $0x178,%edx\ncall *%rbx")
        block(shim,h+0x5f,"mov %rsp,%rdi\ncall a731c0\nlea 0x20(%rsp),%rdi\ncall "+f"{worker:x}")
        return
    block(shim,h+0xe,"mov %rdi,%r14\nlea 0x20(%rdi),%rbx")
    block(shim,h+0x39,"lea 0x8(%rsp),%r15\nmov $0x160,%edx\nmov %r15,%rdi\nmov %rbx,%rsi")
    slot(shim,0x49,r"call \*(-?0x[0-9a-f]+)\(%rip\)",memcpy,"__new_memcpy_ifunc")
    block(shim,h+0x4f,f"mov %r15,%rdi\ncall {worker:x}")


def check_worker(image, body, receive, qualifier, publish):
    b = min(body)
    block(body,b+0x8,"mov %rdi,%rbx")
    block(body,b+0x35,f"lea 0x28(%rsp),%rdi\ncall {receive:x}\nmov 0x190(%rsp),%edi")
    assert image.names[indirect_target(image,body[b+0x46])] == "__libc_close"
    block(body,b+0x4c,f"""mov 0x28(%rsp),%rcx
mov 0x30(%rsp),%rax
cmp $0xffffffffffffffff,%rcx
je {b+0xb9:x}
mov 0x48(%rsp),%rdx
mov %rdx,0x20(%rsp)
movups 0x38(%rsp),%xmm0
movups %xmm0,0x10(%rsp)
mov %rcx,(%rsp)
mov %rax,0x8(%rsp)
movzbl 0x158(%rbx),%esi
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


def check_publication(image, body):
    p = min(body)
    block(body,p+0xe,f"""mov %rsi,%rbx
mov %rdi,%r14
mov $0x1,%esi
xor %eax,%eax
lock cmpxchg %esi,(%rdi)
jne {p+0x3a6:x}""")
    block(body,p+0x36,f"""mov 0x0(%r13),%rax
shl $1,%rax
test %rax,%rax
jne {p+0x3be:x}
lea 0x4(%r14),%rbp
movzbl 0x4(%r14),%eax
test %al,%al
je {p+0x11d:x}""")
    block(body,p+0x11d,"""mov %rbp,0x8(%rsp)
mov %rcx,%rbp
mov %edx,%r12d
movl $0x0,0x4(%rsp)
xorps %xmm0,%xmm0
movaps %xmm0,0x10(%rsp)
lea 0x10(%rsp),%rsi
mov $0x1,%edi""")
    assert image.names[indirect_target(image,body[p+0x142])] == "__clock_gettime"
    block(body,p+0x148,f"test %eax,%eax\nje {p+0x22f:x}")
    block(body,p+0x22f,f"""imul $0x3b9aca00,0x10(%rsp),%rax
add 0x18(%rsp),%rax
cmp %rax,%rbp
seta %bpl
and %r12b,%bpl
lea 0x8(%r14),%r12
mov 0x8(%r14),%rdx
cmp $0xffffffffffffffff,%rdx
je {p+0x354:x}""")
    block(body,p+0x354,f"""mov 0x20(%rbx),%rax
mov %rax,0x20(%r12)
movups (%rbx),%xmm0
movups 0x10(%rbx),%xmm1
movups %xmm1,0x10(%r12)
movups %xmm0,(%r12)
mov %bpl,0x30(%r14)
cmpb $0x0,0x4(%rsp)
jne {p+0x387:x}
mov 0x0(%r13),%rax
test %r15,%rax
jne {p+0x48e:x}
xor %eax,%eax
xor %ecx,%ecx
xchg %ecx,(%r14)
cmp $0x2,%ecx
je {p+0x47e:x}
add $0x28,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def check_reader(image, run, cover):
    c = min(run)
    if cover:
        block(run,c+0x4e5,"""movups (%rbx),%xmm0
movups 0x10(%rbx),%xmm1
movups 0x20(%rbx),%xmm2
movaps %xmm2,0xa0(%rsp)
movaps %xmm1,0x90(%rsp)
movaps %xmm0,0x80(%rsp)
movq $0xffffffffffffffff,0x50(%rsp)""")
        end = block(run,c+0x57c,f"""mov 0x80(%rsp),%r14
xor %ebp,%ebp
cmp $0xffffffffffffffff,%r14
je {c+0x593:x}
mov 0xa8(%rsp),%ebp
mov %bpl,0xe0(%rsp)
lea 0xc(%rsp),%rdi
lea 0xe0(%rsp),%rsi
mov $0x1,%edx""")
        assert "5Write9write_all" in image.names[int(run[end][1].split()[1],16)]
        block(run,c+0x5d0,f"movzbl 0xb(%rsp),%eax\ncmp %bpl,%al\njbe {c+0x612:x}")
    else:
        block(run,c+0x522,"""movups (%r14),%xmm0
movups 0x10(%r14),%xmm1
movups 0x20(%r14),%xmm2
movaps %xmm2,0xd0(%rsp)
movaps %xmm1,0xc0(%rsp)
movaps %xmm0,0xb0(%rsp)
movq $0xffffffffffffffff,0x40(%rsp)""")
        block(run,c+0x55e,f"""xor %ebx,%ebx
xor %eax,%eax
xchg %eax,0x38(%rsp)
cmp $0x2,%eax
je {c+0xa1a:x}
mov 0xb0(%rsp),%r15
cmp $0xffffffffffffffff,%r15
je {c+0x584:x}
mov 0xd8(%rsp),%ebx""")
        block(run,c+0x5ef,"mov $0x2,%al\nlock cmpxchg %bl,0x0(%rbp)")


def check_cover_receive(image, body, construct):
    p = min(body)
    end, asm = body[p+0x51]
    displacement, = re.fullmatch(r"mov (0x[0-9a-f]+)\(%rip\),%r13",asm).groups()
    assert "12SecretBuffer3new" in image.names[image.slots[end+int(displacement,16)]]
    saved_argument(body,"r13",0x51,0xbb8)
    block(body,p+0xbb8,"""add $0xa,%r12
lea 0x248(%rsp),%rdi
mov %r12,%rsi
call *%r13""")
    call = p+0x1115
    assert "16read_and_deliver" in image.names[int(body[call][1].split()[1],16)]
    end = block(body,body[call][0],f"""cmpb $0x3,0x290(%rsp)
jne {p+0x11ad:x}
mov 0x298(%rsp),%rcx
movzbl 0x291(%rsp),%edx
mov 0x258(%rsp),%rax
mov %rax,0x2b0(%rsp)
movups 0x248(%rsp),%xmm0
movaps %xmm0,0x2a0(%rsp)
lea 0xe0(%rsp),%rdi
lea 0x2a0(%rsp),%rsi""")
    assert indirect_target(image,body[end]) == construct
    block(body,body[end][0],f"""cmpq $0xffffffffffffffff,0xe0(%rsp)
je {p+0x124f:x}
mov 0x100(%rsp),%rax
mov 0xd0(%rsp),%rcx
mov %rax,0x20(%rcx)
movups 0xe0(%rsp),%xmm0
movups 0xf0(%rsp),%xmm1
movups %xmm1,0x10(%rcx)
movups %xmm0,(%rcx)""")


def check_qualified(qualified, full):
    block(qualified,min(qualified),f"""push %rbx
mov %esi,%ebx
call {full:x}
and %bl,%al
pop %rbx
ret""")


def reject_mutation(body, original, replacement, check):
    pc, = (pc for pc, (_, text) in body.items() if text == original)
    changed = dict(body)
    changed[pc] = (body[pc][0],replacement)
    try:
        check(changed)
    except ValueError:
        return
    raise AssertionError(f"accepted mutation {original} -> {replacement}")


def check_checkpoint_publication(image, capture=None, receipt=None):
    check_allocation(image)
    construct = constructor(image)
    full = check_qualifier(image,check_record(image))
    qualified = routine(image,"12nitro_client16uniform_exchange9qualifies")
    check_qualified(qualified,full)
    reject_mutation(qualified,"and %bl,%al","or %bl,%al",lambda body: check_qualified(body,full))
    publish = routine(image,"12nitro_client22checkpoint_publication7publish")
    memcpy = resolver_slots(image)
    for role, target in (("17client_checkpoint","13cover_request00"),("18genuine_checkpoint","7requestB15_")):
        cover = role == "17client_checkpoint"
        receive = routine(image,"22request_with_admission",target)
        worker = routine(image,"28___rust_begin_short_backtraceNCNCINv",role+"3run")
        if capture is not None:
            capture(image,cover,min(worker),memcpy)
        else:
            run = check_capture(image,cover,min(worker),memcpy)
            check_reader(image,run,cover)
        if receipt is not None:
            receipt(image,receive,cover,construct)
        elif cover:
            check_cover_receive(image,receive,construct)
        else:
            check_receive(image,receive,False,construct)
        check_worker(image,worker,min(receive),min(qualified),min(publish))
        reject_mutation(worker,"movzbl 0x158(%rbx),%esi","movzbl 0x159(%rbx),%esi",
                        lambda body: check_worker(image,body,min(receive),min(qualified),min(publish)))
    check_publication(image,publish)
    reject_mutation(publish,"seta %bpl","setae %bpl",lambda body: check_publication(image,body))
