"""Check the shared cover client's owner decision through its merged error paths."""
from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block


def no_request_without_approval(code):
    # Suppress the positive decision edge. The only tracked value is the
    # non-null preparation error in ABI-preserved r15. Unmodeled ordinary
    # instructions forget that fact. All other conditionals fork.
    pending = [(min(code), False)]
    seen = set()
    while pending:
        pc, error = pending.pop()
        if (pc, error) in seen:
            continue
        seen.add((pc, error))
        if pc == 0x5b5053:
            raise ValueError("checkpoint reachable without owner approval")
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op in ("ret", "int3", "ud2") or pc == 0x5b5122:
            continue
        if pc == 0x5b4aea:
            pending.append((0x5b4e63, error))
        elif pc == 0x5b4a8a and error:
            pending.append((0x5b4a93, True))
        elif op.startswith("j"):
            pending.append((int(args, 16), error))
            if op != "jmp":
                pending.append((nxt, error))
        else:
            if pc in (0x5b4967, 0x5b4a5b, 0x5b4e75):
                error = True
            elif op in ("lea", "mov"):
                error = error and not args.split(",")[-1].startswith("%r15")
            elif op not in ("call", "test"):
                error = False
            pending.append((nxt, error))
    for required in ((0x5b4aea, False), (0x5b4a8a, True)):
        if required not in seen:
            raise ValueError("unreachable owner decision or saved rejection")


def check(image):
    code = instructions(image.path, image.names[0x5b48d0], "t")
    block(code, 0x5b4906, """call *0x4336f4(%rip)
movl $0x0,0x884(%rsp)
lea 0x470(%rsp),%rdi
lea 0x884(%rsp),%rsi
call *0x43365b(%rip)
cmpl $0x1,0x470(%rsp)
mov %r12d,0x14(%rsp)
jne 5b49f1""")
    block(code, 0x5b49f1, """mov 0x474(%rsp),%eax
mov %eax,0x10(%rsp)
lea -0x507423(%rip),%rsi
lea 0x10(%rsp),%rdi
mov $0x1,%edx
call 5b98b0
test %rax,%rax
jne 5b4a39
movb $0x0,0xf(%rsp)
lea 0x10(%rsp),%rdi
lea 0xf(%rsp),%rsi
mov $0x1,%edx
call 5b47a0
test %rax,%rax
je 5b4aea""")
    block(code, 0x5b4aea, "cmpb $0x1,0xf(%rsp)\njne 5b4e63")
    block(code, 0x5b4a8a, "test %r15,%r15\nje 5b5016")
    if image.data(".rodata", 0xad5e0, 6) != b"Phello":
        raise ValueError("different owner cue or public cover input")
    for addr, name in ((image.slots[0x9e8000], "5stdin"), (image.slots[0x9e7f88], "18try_clone_to_owned"),
                       (0x5b98b0, "write_all"), (0x5b47a0, "read_exact"),
                       (image.slots[0x9e8088], "18handle_alloc_error")):
        if name not in image.names[addr]:
            raise ValueError("different preparation helper")
    for edge in ((0x5b493a, 0x5b49f1), (0x5b4a15, 0x5b4a17), (0x5b4a33, 0x5b4aea)):
        dominates(code, 0x5b4aef, edge, noreturn=(0x5b5122,))
    block(code, 0x5b4b17, "mov $0x5,%ebx\nlea -0x507542(%rip),%r13")
    block(code, 0x5b4fa8, """lea 0x884(%rsp),%rdi
lea 0x54(%rsp),%rdx
mov %r14d,%esi
call *0x4330c2(%rip)""")
    if not image.names[image.slots[0x9e8080]].endswith("14encode_request"):
        raise ValueError("different public envelope encoder")
    for site in (0x5b4b17, 0x5b4fb8):
        dominates(code, site, (0x5b4aef, 0x5b4af5), noreturn=(0x5b5122,))
    # On the two I/O error paths the allocation was explicitly non-null.
    for test, branch, store in ((0x5b495e, 0x5b4961, 0x5b4967), (0x5b4a52, 0x5b4a55, 0x5b4a5b)):
        block(code, test, "test %rax,%rax\nje 5b5118\nmov %rax,%r15")
        dominates(code, store, (branch, store), noreturn=(0x5b5122,))
    block(code, 0x5b5122, "call *0x432f60(%rip)")
    # For an explicit owner refusal, the boxed error's only ordinary return
    # carries the checked non-null allocation in rax.
    block(code, 0x5b4e6f, "call *0x4331f3(%rip)\nmov %rax,%r15")
    dominates(code, 0x5b4e75, (0x5b4e6f, 0x5b4e75), noreturn=(0x5b5122,))
    boxed = instructions(image.path, image.names[image.slots[0x9e8068]], "T")
    block(boxed, 0x969c1e, """test %rax,%rax
je 969c40
mov %rbx,(%rax)
mov %r14,0x8(%rax)
mov %rbx,0x10(%rax)
lea 0x7d79b(%rip),%rdx
add $0x8,%rsp
pop %rbx
pop %r14
pop %r15
pop %rbp
ret""")
    if [pc for pc, (_, asm) in boxed.items() if asm == "ret"] != [0x969c3f]:
        raise ValueError("different boxed error return")
    dominates(boxed, 0x969c3f, (0x969c21, 0x969c23))
    no_request_without_approval(code)


def admission(image):
    # The aligned build relocates these routines together. Resolve the frame
    # writer by symbol and check every branch/call against its actual address.
    writer, = (addr for addr, name in image.names.items() if "11write_frame" in name and "9TcpStream" in name)
    shift = writer - 0x5b77e0
    for worker_pc, site, target, role in (
        (0x5c1c80, 0x44, 0x5b2ae0, "13cover_request"),
        (0x5c2300, 0x43, 0x5b2110, "15genuine_request"),
    ):
        worker = image.names[worker_pc + shift]
        if "checkpoint3run" not in worker or role not in worker:
            raise ValueError("different request worker")
        if "22request_with_admission" not in image.names[target + shift]:
            raise ValueError("different request routine")
        block(instructions(image.path, worker, "t"), worker_pc + shift + site, f"call {target + shift:x}")

    genuine = instructions(image.path, image.names[0x5b2110 + shift], "t")
    block(genuine, 0x5b229d + shift, f"""add $0x1d,%rbp
add $0x4,%r12
lea 0x40(%rsp),%rdi
mov %r12,%rsi
mov %rbp,%rdx
mov %rbp,%rcx
call {writer:x}
cmp $0xff,%al
je {0x5b22ed + shift:x}""")
    code = instructions(image.path, image.names[0x5b2ae0 + shift], "t")
    block(code, 0x5b2c6f + shift, f"""add $0x1d,%r12
add $0x4,%r13
lea 0x30(%rsp),%rdi
mov %r13,%rsi
mov %r12,%rdx
mov %r12,%rcx
call {writer:x}
cmp $0xff,%al
je {0x5b2c99 + shift:x}""")
    block(code, 0x5b2c99 + shift, f"""call *0x435361(%rip)
movl $0x0,0x78(%rsp)
lea 0xd8(%rsp),%rdi
lea 0x78(%rsp),%rsi
call *0x4352ce(%rip)
cmpl $0x1,0xd8(%rsp)
jne {0x5b2f1f + shift:x}""")
    cue = 0xac967
    cue_write = 0x5b98b0 + shift
    block(code, 0x5b2f1f + shift, f"""mov 0xdc(%rsp),%eax
mov %eax,0x38(%rsp)
lea {cue - (0x5b2f31 + shift):#x}(%rip),%rsi
lea 0x38(%rsp),%rdi
mov $0x1,%edx
call {cue_write:x}""")
    if ("13cover_request" not in image.names[0x5b2ae0 + shift] or
            "write_all" not in image.names[cue_write] or image.data(".rodata", cue, 1) != b"A"):
        raise ValueError("different cover admission callback")
    for src, dst in ((0x5b2c85, 0x5b2c8a), (0x5b2c8c, 0x5b2c99), (0x5b2cc2, 0x5b2f1f)):
        dominates(code, 0x5b2f3b + shift, (src + shift, dst + shift))
    return writer
