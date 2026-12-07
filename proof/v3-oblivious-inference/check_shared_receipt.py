"""Bind the shared receipt to both response adapters and strict cutoff stores."""
from check_cache import instructions
from check_client_receipt import transfer
from check_fixed_checkpoint_record import predicate
from check_receipt_read import error_tags
from check_timed_poll import dominates, dominates_any
from check_wipe import block


def check(image, z3):
    def body(entry):
        return instructions(image.path, image.names[entry], "t")

    read = body(0x5b6960)
    block(read, 0x5b69c3, """mov 0x130(%r14),%eax
add $0x22,%rax
cmp %rax,%rbp
jne 5b6c73
mov %r13,0x140(%rsp)
mov %r12,0x138(%rsp)
mov (%r12),%r13
xor %r15d,%r15d
mov 0x431703(%rip),%r12
jmp 5b6a0f""")
    if ("9TcpStream" not in image.names[image.slots[0x9e8100]] or
            "4Read4read" not in image.names[image.slots[0x9e8100]] or
            not image.names[image.slots[0x9e80f8]].endswith("7io_step")):
        raise ValueError("different response read adapter")
    step = instructions(image.path, image.names[image.slots[0x9e80f8]], "T")
    block(step, 0x5ca950, """mov %rsi,%rdx
cmp $0x1,%rdi
jne 5ca983
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d
lea -0x516b70(%rip),%rax
movslq (%rax,%r14,4),%rcx
add %rax,%rcx
jmp *%rcx""")
    block(step, 0x5ca983, "xor %eax,%eax\nret")
    error_tags(image.path, step, step[0x5ca969][0] - 0x516b70)
    if z3 is not None:
        transfer(read, z3, 50, 0x5b6a0f, 0x5b6a1c, 0x5b6a00, 0x5b6a43, 0x5b6c75,
                 "%r15", {"%r13": "stream", "%rbp": "size", "%rbx": "base"},
                 "call *0x4316de(%rip)\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
    block(read, 0x5b6a89, """mov %rbx,%rcx
mov %rbp,%r8
mov 0x148(%rsp),%r9
mov 0x1b8(%rsp),%r12
push %r12
mov 0x1b8(%rsp),%r13
push %r13
push 0x1b8(%rsp)
call 5b7610
add $0x20,%rsp
cmp $0x1,%rax
jne 5b6b18
mov %rdx,%r15
add $0xfffffffffffffffc,%rbp
add $0x4,%rbx
lea 0x148(%rsp),%r14
mov %r14,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
call *0x43167d(%rip)
mov $0x20,%edx
mov $0x20,%ecx
mov 0x138(%rsp),%rdi
mov %r14,%rsi
call 5b77e0
cmp $0xff,%al
je 5b6ddd""")
    if ("10operations4open" not in image.names[0x5b7610] or
            not image.names[image.slots[0x9e8160]].endswith("6sha256")):
        raise ValueError("different response opening or receipt hash")
    block(read, 0x5b6f39, """mov 0x8(%rsp),%rax
mov %bl,0x1(%rax)
mov %rax,%rbx
mov %r15,0x8(%rax)
mov $0x3,%al
jmp 5b6c6c""")
    for edge in ((0x5b69d1, 0x5b69d7), (0x5b6abf, 0x5b6ac1), (0x5b6aff, 0x5b6ddd)):
        dominates(read, 0x5b6f48, edge)

    # Tag 3 shares its store with the undelivered tag. The other result
    # store receives only WrongCapacity (0) or Stopped (1).
    block(read, 0x5b6c65, "mov $0x2,%al\nmov 0x8(%rsp),%rbx\nmov %al,(%rbx)\njmp 5b6dc8")
    block(read, 0x5b6c73, "xor %ecx,%ecx\nmov 0x8(%rsp),%rbx\nmov %cl,(%rbx)")
    block(read, 0x5b6a2b, "mov $0x1,%cl\ntest %rax,%rax\njne 5b6a00\ntest %rdx,%rdx\nje 5b6c75")
    block(read, 0x5b6a00, "cmp $0x1,%rax\njne 5b6c75")
    dominates_any(read, 0x5b6c6c, ((0x5b6f4a, 0x5b6c6c), (0x5b6c65, 0x5b6c67)))
    dominates_any(read, 0x5b6c7a, ((0x5b6a04, 0x5b6c75), (0x5b6a35, 0x5b6c75), (0x5b6c73, 0x5b6c75)))
    if not image.names[image.slots[0x9e82f0]].endswith("clock_gettime"):
        raise ValueError("different cutoff clock")
    if z3 is not None:
        predicate(body(0x5c2b90), z3)
    for entry, call, slot, fail, response_store in (
        (0x5b2110, 0x5b23a1, 0x50, 0x5b245b, 0x5b2445),
        (0x5b2ae0, 0x5b3019, 0x68, 0x5b30c3, 0x5b30b9),
    ):
        code = body(entry)
        branch = block(code, call, f"call 5b6960\nadd $0x20,%rsp\ncmpb $0x3,{slot:#x}(%rsp)")
        next_pc = block(code, branch, f"jne {fail:x}")
        dominates(code, response_store, (branch, next_pc))

    cover = body(0x5c1c80)
    genuine = body(0x5c2300)
    block(cover, 0x5c1cc4, """call 5b2ae0
mov 0x180(%rsp),%edi
call *0x4262ca(%rip)
mov 0x20(%rsp),%rbx
mov 0x28(%rsp),%r14
cmp $0xffffffffffffffff,%rbx
je 5c1d81""")
    block(genuine, 0x5c2343, """call 5b2110
mov 0x180(%rsp),%edi
call *0x425c4b(%rip)
mov 0x20(%rsp),%rcx
mov 0x28(%rsp),%rax
cmp $0xffffffffffffffff,%rcx
je 5c2767""")
    block(genuine, 0x5c237c, """cmpb $0x0,0x18(%rsp)
jne 5c2655
mov %rsp,%rdi
call *0x425d00(%rip)
cmp $0x10,%rdx
jne 5c2655
mov %rax,%rdi
call 5c2b90
test %al,%al
je 5c2655""")
    if not image.names[0x5c2b90].endswith("6record9qualifies"):
        raise ValueError("different genuine record qualification")
    block(cover, 0x5c216e, "mov %rbx,0x8(%r15)\nmov %r14,0x10(%r15)\nmovups %xmm0,0x18(%r15)")
    block(genuine, 0x5c25f4, "movaps 0x40(%rsp),%xmm0\nmovaps 0x50(%rsp),%xmm1\nmovups %xmm1,0x10(%r14)\nmovups %xmm0,(%r14)")
    for code, store, clock, disp, compare, deadline, late, guards in (
        (cover, 0x5c216e, 0x5c1da3, 0x426542, 0x5c1f12, "%r12", 0x5c1fd3,
         ((0x5c1ce4, 0x5c1cea),)),
        (genuine, 0x5c25fe, 0x5c2432, 0x425eb3, 0x5c25a4, "%r14", 0x5c2636,
         ((0x5c2363, 0x5c2369), (0x5c2381, 0x5c2387), (0x5c2394, 0x5c239a), (0x5c23a4, 0x5c23aa))),
    ):
        success = block(code, clock, f"mov $0x1,%edi\ncall *{disp:#x}(%rip)\ntest %eax,%eax")
        block(code, success, f"je {compare:x}")
        branch = block(code, compare, f"imul $0x3b9aca00,0x40(%rsp),%rax\nadd 0x48(%rsp),%rax\ncmp %rax,({deadline})")
        before = block(code, branch, f"jbe {late:x}")
        for edge in (*guards, (success, compare), (branch, before)):
            dominates(code, store, edge)
    check_ticket(image)
    print("both receipt slots and the cover owner ticket passed their cutoff guards")


def check_ticket(image):
    cover = instructions(image.path, image.names[0x5bd380], "t")
    genuine = instructions(image.path, image.names[0x5bdb40], "t")
    for code, first, second, regs, stack, target in (
        (cover, 0x5bd6ba, 0x5bda9f, ("%r15", "%r15"), 0x20, 0x5bd764),
        (genuine, 0x5bde85, 0x5be0c1, ("%rbx", "%rax"), 0xa0, 0x5bdf75),
    ):
        copies = []
        for site, reg in zip((first, second), regs):
            clear = block(code, site, f"""movups 0x8({reg}),%xmm0
movups 0x18({reg}),%xmm1
movaps %xmm1,{stack + 16:#x}(%rsp)
movaps %xmm0,{stack:#x}(%rsp)""")
            end = block(code, clear, f"movq $0xffffffffffffffff,0x8({reg})")
            copies.append((clear, end))
        dominates_any(code, target, copies)
    block(cover, 0x5bd51c, "call 5beb70\ntest %rax,%rax\njne 5bd59c")
    block(cover, 0x5bd73e, """mov 0x20(%rsp),%r15
cmp $0xffffffffffffffff,%r15
setne %bl
setne 0xa0(%rsp)
lea 0x14(%rsp),%rdi
lea 0xa0(%rsp),%rsi
mov $0x1,%edx
call 5b98b0
test %rax,%rax
jne 5bd7c2
lea 0x14(%rsp),%rdi
lea 0x13(%rsp),%rsi
mov $0x1,%edx
call 5b47a0
test %rax,%rax
jne 5bd7c2
movzbl 0x13(%rsp),%eax
cmp %bl,%al
jbe 5bd7a9""")
    block(cover, 0x5bd7a9, "movzbl %al,%esi\nmov 0x90(%rsp),%rdi\ncall 5be610")
    for edge in ((0x5bd524, 0x5bd526), (0x5bd76c, 0x5bd76e),
                 (0x5bd785, 0x5bd787), (0x5bd78e, 0x5bd7a9)):
        dominates(cover, 0x5bd7b4, edge)
    block(genuine, 0x5bdcf2, "call 5c2ac0\nmov %rax,%r15\ntest %rax,%rax\njne 5bdd7a")
    block(genuine, 0x5bdebf, "mov 0xa0(%rsp),%r12\ncmp $0xffffffffffffffff,%r12\nsetne %bl")
    block(genuine, 0x5bdf6c, "mov 0x10(%rsp),%rax\nmovb $0x1,0xd(%rax)\nmov %bl,0xe(%rax)")
    block(genuine, 0x5bdfaf, "call *0x42a0d3(%rip)")
    block(genuine, 0x5bdfc9, "call *0x42a301(%rip)")
    if not image.names[image.slots[0x9e82d0]].endswith("9panic_fmt"):
        raise ValueError("different panic target")
    if not image.names[image.slots[0x9e8088]].endswith("18handle_alloc_error"):
        raise ValueError("different allocation failure handler")
    for edge in ((0x5bdcfd, 0x5bdcff), (0x5bdecb, 0x5bdece), (0x5bdf66, 0x5bdf6c)):
        dominates(genuine, 0x5bdf75, edge, noreturn=(0x5bdfaf, 0x5bdfc9))
    for addr, symbol in ((0x5beb70, "Armed4wait"), (0x5c2ac0, "Armed4wait"),
                         (0x5be610, "Dispatcher5latch"), (0x5b98b0, "write_all"), (0x5b47a0, "read_exact")):
        if symbol not in image.names[addr]:
            raise ValueError("different cutoff routine")
