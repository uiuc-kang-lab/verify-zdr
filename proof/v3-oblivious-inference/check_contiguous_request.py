"""Check the optimized single-slice request writer and cover admission cue."""
from check_cache import instructions
from check_client_receipt import transfer
from check_timed_poll import dominates
from check_wipe import block


def check_writer(image, z3):
    entry = 0x5ba380
    if "19send_framed_request" not in image.names[entry]:
        raise ValueError("different contiguous writer")
    code = instructions(image.path, image.names[entry], "t")
    for routine, call, cover in ((0x5c0240, 0x5c032e, False), (0x5c0c10, 0x5c0d04, True)):
        name = image.names[routine]
        if "22request_with_admission" not in name or ("13cover_request" in name) != cover:
            raise ValueError("different request routine")
        caller = instructions(image.path, name, "t")
        block(caller, call, f"call {entry:x}")
        if cover:
            block(caller, call, f"""call {entry:x}
movzbl 0x35b(%rsp),%ebp
cmp $0x2,%bpl
jne 5c0d37""")
            block(caller, 0x5c0dd3, """lea -0x512800(%rip),%rsi
lea 0x68(%rsp),%rdi
mov $0x1,%edx
call 5bdc40""")
            if image.data(".rodata", 0xae5da, 1) != b"A" or "write_all" not in image.names[0x5bdc40]:
                raise ValueError("different local admission byte or target")
            dominates(caller, 0x5c0de4, (call, caller[call][0]))
            dominates(caller, 0x5c0de4, (0x5c0d15, 0x5c0d37))

    # The base passed to seal and the contiguous writer is the same pointer.
    # The original caller's stack slots for the wire's base and length are
    # referenced through the temporary argument area during the seal call.
    block(code, 0x5ba46f, """mov 0x2d8(%rsp),%r9
push 0x2f0(%rsp)
mov 0x2f0(%rsp),%r12
push %r12
push 0x2f0(%rsp)
call 5be3c0
add $0x20,%rsp""")
    if "10operations4send" not in image.names[0x5be3c0]:
        raise ValueError("different authenticated seal")
    block(code, 0x5ba524, """mov 0x2e8(%rsp),%rbp
test %rbp,%rbp
je 5ba58a
mov 0x20(%rsp),%rax
mov (%rax),%r15
xor %ebx,%ebx
mov 0x4358be(%rip),%r14
mov 0x43589f(%rip),%r13
jmp 5ba55f""")
    write = image.names[image.slots[0x9efe00]]
    if ("9TcpStream" not in write or "5Write5write" not in write or
            not image.names[image.slots[0x9efde8]].endswith("7io_step")):
        raise ValueError("different socket or write-result adapter")
    dominates(code, 0x5ba56c, (0x5ba4aa, 0x5ba4b0))
    if z3 is not None:
        transfer(code, z3, 1085, 0x5ba55f, 0x5ba56c, 0x5ba550, 0x5ba58a, 0x5ba5f8,
                 "%rbx", {"%r15": "stream", "%r12": "base", "%rbp": "size"},
                 "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13")
        print("verified one 1085-byte TCP write cursor across both request paths")


def check_receipt(image, z3):
    from check_trusted_mailbox_epoch import frame_writer
    read = instructions(image.path, image.names[0x5ba160], "t")
    if "16read_and_deliver" not in image.names[0x5ba160]:
        raise ValueError("different authenticated response worker")
    for entry, site in ((0x5c0240, 0x5c0490), (0x5c0c10, 0x5c131c)):
        block(instructions(image.path, image.names[entry], "t"), site, "call 5ba160")
    block(read, 0x5ba1c2, """mov 0x130(%r12),%ecx
lea 0x22(%rcx),%rax
cmp %rax,%r13
jne 5ba311
mov %rcx,0x20(%rsp)
mov %r15,0x28(%rsp)
mov %r14,0x18(%rsp)
mov (%r14),%r15
xor %ebx,%ebx
mov 0x435bee(%rip),%r14
mov 0x435bef(%rip),%r12
jmp 5ba20f""")
    reader = image.names[image.slots[0x9efde0]]
    if ("9TcpStream" not in reader or "4Read4read" not in reader or
            not image.names[image.slots[0x9efde8]].endswith("7io_step")):
        raise ValueError("different native receive adapter")
    block(read, 0x5ba27a, """mov %rbp,%rcx
mov %r13,%r8
mov 0x30(%rsp),%r9
mov 0x1c8(%rsp),%r15
push %r15
mov 0x1c8(%rsp),%r12
push %r12
push 0x1c8(%rsp)
call 5be1f0
add $0x20,%rsp
cmp $0x1,%rax
jne 5ba2fc
mov %rdx,%rbx
add $0xfffffffffffffffc,%r13
add $0x4,%rbp
lea 0x30(%rsp),%r14
mov %r14,%rdi
mov %rbp,%rsi
mov %r13,%rdx
call *0x435b22(%rip)
mov $0x20,%edx
mov $0x20,%ecx
mov 0x18(%rsp),%rdi
mov %r14,%rsi
call 5be560""")
    if ("10operations4open" not in image.names[0x5be1f0] or
            not image.names[image.slots[0x9efdf0]].endswith("6sha256") or
            "11write_frame" not in image.names[0x5be560]):
        raise ValueError("different opening, digest or receipt writer")
    dominates(read, 0x5ba2e0, (0x5ba2ad, 0x5ba2af))
    dominates(read, 0x5ba2e0, (0x5ba2c8, 0x5ba2ce))
    if z3 is not None:
        transfer(read, z3, 50, 0x5ba20f, 0x5ba21c, 0x5ba200, 0x5ba240, 0x5ba313,
                 "%rbx", {"%r15": "stream", "%rbp": "base", "%r13": "size"},
                 "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
        frame_writer(image, z3, 0x5be560, 0x431856, 0x431837, (32,))
        print("verified the 50-byte response cursor and the receipt hash over its final 46 bytes")
