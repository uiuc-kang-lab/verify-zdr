"""Check completed private-record preparation on admitted and refused inputs."""
import re
import subprocess

from check_bpe_tables_native import indirect_target
from check_bpe_workspace import instruction_count
from check_cache import instructions
from check_canonical_input import check_scans
from check_preloaded_recipient import check_mask
from check_record_address_flow import audit, register, width
from check_record_utf8 import check as check_utf8_step, check_retain
from check_tokenizer_memory_calls import resolver_slots, slot
from check_wipe import block
from check_wire_serializer import check as check_wire_serializer


def check_request_paths(caller, edges, request, noreturn):
    """On every normal control-flow path, check the edges preceding a request."""
    base = min(caller)
    pending = [(0, 0)]
    seen = set()
    reached = False
    while pending:
        pc, passed = pending.pop()
        if (pc, passed) in seen:
            continue
        seen.add((pc, passed))
        if pc == request:
            if passed != len(edges):
                raise ValueError("request bypasses an admission or release edge")
            reached = True
            passed += 1  # A second invocation in the same caller would fail.
        end, asm = caller[base+pc]
        op, _, arg = asm.partition(" ")
        if op in ("ret", "ud2") or pc == noreturn:
            continue
        successors = [] if op == "jmp" else [end-base]
        if op.startswith("j"):
            successors.append(int(arg,16)-base)
        for dest in successors:
            advance = passed<len(edges) and (pc,dest)==edges[passed]
            pending.append((dest, passed+int(advance)))
    assert reached


def check_record_copy(body, begin, end, source, dest):
    """Follow the identity of every input byte through an unrolled copy."""
    memory = {("%rsp",source+k): k for k in range(65)}
    regs = {}
    pc = min(body)+begin
    while pc != min(body)+end:
        pc, asm = body[pc]
        op, operands = asm.split()
        assert op in ("mov", "movaps", "movups", "movzbl", "movzwl")
        src, dst = operands.split(",")
        load = dst.startswith("%")
        reg, address = (dst,src) if load else (src,dst)
        match = re.fullmatch(r"(0x[0-9a-f]+)?\((%rsp|%rbx)\)", address)
        assert match
        base, offset = match[2], int(match[1] or "0",16)
        size = {"movzbl":1, "movzwl":2}.get(op,width(reg))
        if load:
            regs[register(reg)] = tuple(memory[base,offset+k] for k in range(size))
        else:
            value = regs[register(reg)]
            assert len(value)>=size
            for k in range(size):
                memory[base,offset+k] = value[k]
    assert [memory.get((dest[0],dest[1]+k)) for k in range(65)] == list(range(65))


def check_input_reader(image, read, drop_target):
    r = min(read)
    exact = int(read[r+0x31][1].split()[1],16)
    assert "default_read_exact" in image.names[exact]
    block(read,r+5,"mov %rsi,%rax\nmov %rdi,%rbx")
    block(read,r+0x26,f"""mov %rsp,%rsi
mov $0x41,%edx
mov %rax,%rdi
call {exact:x}
test %rax,%rax
je {r+0x51:x}""")
    drop = int(read[r+0x42][1].split()[1],16)
    assert drop == drop_target
    block(read,r+0x3b,f"""mov %rax,0x8(%rbx)
mov %rsp,%rdi
call {drop:x}
mov $0x1,%al
mov %al,(%rbx)
add $0x50,%rsp
pop %rbx
ret""")
    check_record_copy(read,0x51,0x7c,0,("%rbx",1))
    block(read,r+0x7c,"xor %eax,%eax\nmov %al,(%rbx)\nadd $0x50,%rsp\npop %rbx\nret")


def check_preloaded_bytes(image, caller, cover):
    start = min(caller)
    pc = start+(0x116 if cover else 0x91)
    read = instructions(image.path, image.names[int(caller[pc][1].split()[1],16)], "t")
    r = min(read)
    check_input_reader(image,read,int(caller[start+(0x495 if cover else 0x278)][1].split()[1],16))
    if cover:
        block(caller,start+0x109,f"""lea 0x128(%rsp),%rdi
lea 0x4(%rsp),%rsi
call {r:x}
cmpb $0x1,0x128(%rsp)
jne {start+0x132:x}""")
        check_record_copy(caller,0x132,0x1a9,0x129,("%rsp",0x1c))
        nxt, asm = caller[start+0x1a9]
        disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",asm)
        assert disp and image.data(".rodata", nxt+int(disp[1],16), 1)==b"P"
        write = int(caller[start+0x1ba][1].split()[1],16)
        assert "write_all" in image.names[write]
        block(caller,nxt,f"""lea 0x4(%rsp),%rdi
mov $0x1,%edx
call {write:x}
mov %rax,%r12
test %rax,%rax
jne {start+0x2db:x}""")
        block(caller,start+0x22f,"lea 0x1c(%rsp),%rdi\nlea 0x53c(%rsp),%rsi\nlea 0x60(%rsp),%rdx\nmov %r15,%rcx")
    else:
        block(caller,start+0x84,f"""lea 0x130(%rsp),%rdi
lea 0x8(%rsp),%rsi
call {r:x}
cmpb $0x1,0x130(%rsp)
jne {start+0xf2:x}""")
        check_record_copy(caller,0xf2,0x17e,0x131,("%rsp",0xa8))
        block(caller,start+0x1e0,"lea 0xa8(%rsp),%rdi\nlea 0x54c(%rsp),%r14\nlea 0x20(%rsp),%rdx\nmov %r14,%rsi\nmov %r12,%rcx")


def genuine_response_layout_shift(image, caller):
    # An extra word in the qualified Response moves two blocks following
    # the generic request call. Its specialization identifies the layout.
    op = caller[min(caller)+0x355][1]
    target = re.fullmatch(r"call ([0-9a-f]+)", op)
    assert target
    specialization = image.names[int(target[1],16)]
    assert "18genuine_checkpoint7request" in specialization
    return 0x10 if "22response_qualification9qualifies" in specialization else 0


def check_request_entry(image, caller, cover):
    start = min(caller)
    check_preloaded_bytes(image,caller,cover)
    resolvers = resolver_slots(image)
    slot(caller,0x4e9 if cover else 0x328,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"__new_memcpy_ifunc")
    if cover:
        edges = ((0x116,0x11b), (0x123,0x132), (0x1ba,0x1bf), (0x1c5,0x1cb),
                 (0x244,0x24a), (0x2ca,0x2cf), (0x2d2,0x487), (0x4a9,0x4ae),
                 (0x4b1,0x4be), (0x4cc,0x4d2))
        request, noreturn = 0x516, 0x602
        checkpoint = "17client_checkpoint7request"
        terminal = "18handle_alloc_error"
        block(caller,start+0x4ef,"""lea 0x53c(%rsp),%rax
mov %rax,0x128(%rsp)
movq $0x41c,0x130(%rsp)
lea 0x128(%rsp),%rsi
mov %r14,%rdi""")
    else:
        edges = ((0x91,0x96), (0x9e,0xf2), (0x1fb,0x201), (0x282,0x287),
                 (0x28a,0x308), (0x30b,0x311))
        request, noreturn = 0x355, 0x922 + genuine_response_layout_shift(image, caller)
        checkpoint = "18genuine_checkpoint7request"
        terminal = "16slice_index_fail"
        block(caller,start+0x32e,"""mov %r14,0x130(%rsp)
movq $0x41c,0x138(%rsp)
lea 0xa8(%rsp),%rdi
lea 0x130(%rsp),%rdx
mov %rbx,%rsi""")
    assert image.names[indirect_target(image, caller[start+noreturn])].endswith(terminal)
    request_op = caller[start+request][1]
    assert request_op.startswith("call ") and checkpoint in image.names[int(request_op.split()[1],16)]
    assert [pc-start for pc,(_,op) in caller.items() if op==request_op] == [request]
    check_request_paths(caller, edges, request, noreturn)

    # A diversion on the error side of the release wait must fail even if
    # all the successful-path instruction blocks still match.
    error_pc = 0x4b3 if cover else 0x28c
    changed = caller.copy()
    changed[start+error_pc] = caller[start+error_pc][0], f"jmp {start+request:x}"
    try:
        check_request_paths(changed, edges, request, noreturn)
    except ValueError as error:
        assert "bypasses" in str(error)
    else:
        raise AssertionError("accepted a request after release failure")


def check_absolute_wait(image):
    sleep = instructions(image.path, "14RequestRelease4wait", "t")
    wait = min(sleep)
    end, load = sleep[wait+7]
    disp = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),%r14", load)
    assert disp and "clock_nanosleep" in image.names[image.slots[end+int(disp[1],16)]]
    block(sleep,wait+4,"mov %rdi,%rbx")
    block(sleep,wait+0x10,f"""mov $0x1,%edi
mov $0x1,%esi
mov %rbx,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je {wait+0x10:x}
test %eax,%eax
jne {wait+0x35:x}
xor %eax,%eax""")

    return wait


def check_release_gate(image, caller, cover):
    start = min(caller)
    wait = check_absolute_wait(image)

    def target(offset):
        return int(caller[start+offset][1].split()[1], 16)

    drop = target(0x495 if cover else 0x278)
    wipe = instructions(image.path, image.names[drop], "t")
    assert list(op for _, op in wipe.values()) == [
        "movb $0x0,(%rdi)", *(f"movb $0x0,{i:#x}(%rdi)" for i in range(1,65)), "ret"]
    # The public scratch index starts at zero before prepare and survives
    # the call in a callee-saved register. The other register holds admission.
    idx, saved = ("r12","r13") if cover else ("r13","r12")
    words, template = (0x128,0x60) if cover else (0x130,0x20)
    loop = 0x250 if cover else 0x210
    tail = 0x290 if cover else 0x250
    ret = 0x24a if cover else 0x201
    init = 0x21c if cover else 0x1cd
    block(caller,start+init,f"xor %{idx}d,%{idx}d")
    for pc,(_,op) in caller.items():
        if init+3 <= pc-start < ret:
            assert not op.startswith("j") and f"%{idx}" not in op
    block(caller,start+ret,f"mov %eax,%{saved}d")
    assert all("nop" in op for pc,(_,op) in caller.items() if ret+3<=pc-start<loop)
    block(caller,start+loop,"\n".join(
        [f"movl $0x0,{words+i:#x}(%rsp,%{idx},1)" for i in (0,4,8)]
        + [f"add $0xc,%{idx}", f"cmp $0x414,%{idx}", f"jne {start+loop:x}", "xor %eax,%eax"]))
    assert "nop" in caller[start+tail-13][1]
    block(caller,start+tail,"\n".join(
        [f"movb $0x0,{template+i:#x}(%rsp,%rax,1)" for i in range(4)]
        + ["add $0x4,%rax", "cmp $0x88,%rax", f"jne {start+tail:x}"]))
    if cover:
        read = target(0x2ca)
        assert "default_read_exact" in image.names[read]
        block(caller,start+0x2b0,f"""movb $0x0,0x128(%rsp)
lea 0x4(%rsp),%rdi
lea 0x128(%rsp),%rsi
mov $0x1,%edx
call {read:x}
test %rax,%rax
je {start+0x487:x}""")
        block(caller,start+0x487,f"""movzbl 0x128(%rsp),%r12d
lea 0x1c(%rsp),%rdi
call {drop:x}
mov 0x4(%rsp),%edi""")
        assert image.names[indirect_target(image,caller[start+0x49e])] == "__libc_close"
        block(caller,start+0x4a4,f"""lea 0x8(%rsp),%rdi
call {wait:x}
test %rax,%rax
je {start+0x4be:x}""")
        block(caller,start+0x4be,f"""cmp $0x1,%r12b
setne %al
xor $0x1,%r13b
or %al,%r13b
jne {start+0x582:x}""")
    else:
        block(caller,start+0x270,f"""lea 0xa8(%rsp),%rdi
call {drop:x}
lea 0x10(%rsp),%rdi
call {wait:x}
test %rax,%rax
je {start+0x308:x}""")
        refused = start+0x3e4+genuine_response_layout_shift(image, caller)
        block(caller,start+0x308,f"test %r12b,%r12b\nje {refused:x}")
        block(caller,refused,"mov $0x1,%ebx")


def check_checkpoint_publication(image):
    def body(*parts):
        name, = (name for name in image.names.values() if all(part in name for part in parts))
        return instructions(image.path, name, "t")

    publish = body("12nitro_client22checkpoint_publication7publish")
    pub = min(publish)
    qualifies = min(body("18genuine_checkpoint6record9qualifies"))
    for role in ("17client_checkpoint", "18genuine_checkpoint"):
        worker = body("28___rust_begin_short_backtraceNCNCINv", role + "3run")
        w = min(worker)
        # A failed receive returns. Every successful receive supplies the
        # owned response and qualification flag to the same publication code.
        block(worker, w+0x4c, f"""mov 0x20(%rsp),%rcx
mov 0x28(%rsp),%rax
cmp $0xffffffffffffffff,%rcx
je {w+0xb8:x}
movups 0x30(%rsp),%xmm0
movups %xmm0,0x10(%rsp)
mov %rcx,(%rsp)
mov %rax,0x8(%rsp)
cmpb $0x0,0x18(%rsp)
jne {w+0x8f:x}
mov %rsp,%rdi""")
        assert image.names[indirect_target(image, worker[w+0x79])].endswith("8Response4body")
        block(worker, w+0x7f, f"""cmp $0x10,%rdx
jne {w+0x8f:x}
mov %rax,%rdi
call {qualifies:x}
jmp {w+0x91:x}
xor %eax,%eax
mov 0x8(%rbx),%rdi
movups (%rsp),%xmm0
movups 0x10(%rsp),%xmm1
movaps %xmm1,0x50(%rsp)
movaps %xmm0,0x40(%rsp)
mov (%rbx),%rcx
movzbl %al,%edx
lea 0x40(%rsp),%rsi
call {pub:x}
add $0x190,%rsp
pop %rbx
ret""")
    block(publish, pub+0xe, f"""mov %edx,%ebx
mov %rdi,%r12
mov (%rsi),%r14
mov 0x8(%rsi),%r15
movups 0x10(%rsi),%xmm0
mov 0x10(%rsi),%rbp
mov $0x1,%edx
xor %eax,%eax
lock cmpxchg %edx,(%rdi)
jne {pub+0x3f7:x}""")
    block(publish, pub+0x95, """movaps %xmm0,0x10(%rsp)
mov %r13,(%rsp)
mov %ebx,%r13d
mov %rcx,%rbx
xorps %xmm0,%xmm0
movaps %xmm0,0x20(%rsp)
lea 0x20(%rsp),%rsi
mov $0x1,%edi""")
    assert image.names[indirect_target(image, publish[pub+0xb6])] == "__clock_gettime"
    block(publish, pub+0xbc, f"test %eax,%eax\nje {pub+0x274:x}")
    # The worker owns the only write. The initially empty slot takes the
    # 'je' edge regardless of the eligibility flag and the timestamp.
    block(publish, pub+0x274, f"""imul $0x3b9aca00,0x20(%rsp),%rax
add 0x28(%rsp),%rax
xor %ebp,%ebp
cmp %rax,%rbx
seta %al
and %al,%r13b
mov 0x8(%r12),%rcx
cmp $0xffffffffffffffff,%rcx
movaps 0x10(%rsp),%xmm0
je {pub+0x3a0:x}""")
    block(publish, pub+0x3a0, """mov %r14,0x8(%r12)
mov %r15,0x10(%r12)
movups %xmm0,0x18(%r12)
mov %r13b,0x28(%r12)""")


    # The coordinators take ownership and clear the slot. The genuine
    # dispatcher latches its eligibility byte; cover writes the local byte.
    genuine = body("6scoped5scopeNCINvNt", "18genuine_checkpoint3run")
    g = min(genuine)
    block(genuine, g+0x308, """mov 0x28(%r15),%rax
mov %rax,0x70(%rsp)
movups 0x8(%r15),%xmm0
movups 0x18(%r15),%xmm1
movaps %xmm1,0x60(%rsp)
movaps %xmm0,0x50(%rsp)
movq $0xffffffffffffffff,0x8(%r15)""")
    block(genuine, g+0x339, f"""xor %ebx,%ebx
xor %eax,%eax
xchg %eax,(%r15)
cmp $0x2,%eax
je {g+0x7d2:x}
mov 0x50(%rsp),%r12
cmp $0xffffffffffffffff,%r12
je {g+0x358:x}
mov 0x70(%rsp),%ebx""")
    block(genuine, g+0x3ce, """mov 0x0(%r13),%rcx
mov $0x2,%al
lock cmpxchg %bl,(%rcx)""")
    cover = body("17client_checkpoint3runNtNt", "NCNvB4_13cover_request")
    c = min(cover)
    block(cover, c+0x62b, """mov 0x20(%rbx),%rax
mov %rax,0x40(%rsp)
movups (%rbx),%xmm0
movups 0x10(%rbx),%xmm1
movaps %xmm1,0x30(%rsp)
movaps %xmm0,0x20(%rsp)
movq $0xffffffffffffffff,0x80(%rsp)""")
    block(cover, c+0x6b9, f"""mov 0x20(%rsp),%r14
xor %ebp,%ebp
cmp $0xffffffffffffffff,%r14
je {c+0x6ca:x}
mov 0x40(%rsp),%ebp
mov %bpl,0xd0(%rsp)
lea 0xc(%rsp),%rdi
lea 0xd0(%rsp),%rsi
mov $0x1,%edx""")


def check(image, code, *, prove_utf8=False, publication_check=check_checkpoint_publication, client_entries=None):
    if image.path.name == "nitro-client":
        publication_check(image)
    prepare = code("16canonical_record7prepare")
    p = min(prepare)
    sites = {
        "nitro-client": (("12nitro_client13cover_request",0x244), ("12nitro_client15genuine_request",0x1fb)),
        "mailbox-encode": (("14mailbox_encode4main",0x224),),
        "v3-verified-recipient": (("21v3_verified_recipient12read_request",0x24a),),
    }
    if client_entries is not None and image.path.name in ("nitro-client", "nitro-framed-client"):
        client_entries(image, code)
        callers = ()
    else:
        callers = sites[image.path.name]
    for name, offset in callers:
        caller = instructions(image.path, name, "t")
        assert indirect_target(image, caller[min(caller)+offset]) == p
        if image.path.name == "nitro-client":
            check_release_gate(image, caller, "cover_request" in name)
            check_request_entry(image, caller, "cover_request" in name)
    read = min(code("9v3_prompt12prepare_read"))
    assert indirect_target(image, prepare[p+0x6d]) == read
    select = code(image.names[int(prepare[p+0x4a][1].split()[1], 16)])
    retain = code(image.names[int(prepare[p+0x5a][1].split()[1], 16)])
    check_scans(select, retain)
    if prove_utf8:
        check_utf8_step(select)
        check_retain(retain)
    # Only the workspace base agrees. The length, scalar contents and
    # admission result may differ even at the first validation step.
    audit(image,select,{"rdi"},{})
    audit(image,retain,{"rdi"},{})
    block(prepare, p+0xe, f"""mov %rcx,%r14
mov %rdx,%r15
mov %rsi,%rbx
movups 0x1(%rdi),%xmm0
movups 0x11(%rdi),%xmm1
movups 0x21(%rdi),%xmm2
movups 0x31(%rdi),%xmm3
movups %xmm3,0x41(%rdx)
movups %xmm2,0x31(%rdx)
movups %xmm1,0x21(%rdx)
movups %xmm0,0x11(%rdx)
movzbl (%rdi),%eax
mov %eax,%r13d
xor %ecx,%ecx
cmp $0x41,%al
cmovae %ecx,%eax
movzbl %al,%esi
mov %rdx,%rdi
call {min(select):x}
mov %rax,%r12
mov %edx,%ebp
mov %r15,%rdi
mov %rax,%rsi
call {min(retain):x}
lea 0x8(%rsp),%rdi
mov %r15,%rsi
mov %r12,%rdx
mov %r14,%rcx""")
    block(prepare, p+0x73, f"""xor %edx,%edx
movzbl 0x8(%rsp),%eax
test %al,%al
jne {p+0x82:x}
mov 0x10(%rsp),%edx
movl $0x31513356,(%rbx)
mov %edx,%ecx
shr $0x18,%ecx
mov %cl,0x4(%rbx)
mov %edx,%ecx
shr $0x10,%ecx
mov %cl,0x5(%rbx)
mov %dh,0x6(%rbx)
mov %dl,0x7(%rbx)
mov $0x2,%ecx""")
    block(prepare, p+0xb0, f"""mov -0x8(%r14,%rcx,4),%edx
bswap %edx
mov %edx,(%rbx,%rcx,4)
cmp $0x106,%rcx
je {p+0xd4:x}
mov -0x4(%r14,%rcx,4),%edx
bswap %edx
mov %edx,0x4(%rbx,%rcx,4)
add $0x2,%rcx
jmp {p+0xb0:x}
cmp $0x41,%r13b
setb %cl
test %al,%al
sete %al
and %al,%bpl
and %cl,%bpl
mov %ebp,%eax
neg %al
mov %al,0x7(%rsp)
lea 0x7(%rsp),%rax
movzbl 0x7(%rsp),%eax
movd %eax,%xmm0
punpcklbw %xmm0,%xmm0
pshuflw $0x0,%xmm0,%xmm0
pshufd $0x44,%xmm0,%xmm1""")
    check_wire_serializer(prepare)
    for admitted in (True, False):
        check_mask(prepare, admitted, begin=p+0x10a, end=p+0x664, base="rbx", start=0)
    block(prepare, p+0x664, "mov %ebp,%eax")
    # Both refused and admitted records pass a valid formatted input to the
    # tokenizer. Its success follows from bounded_prompt on the enrolled tables.
    resolved = prepare.copy()
    resolved[p+0x6d] = prepare[p+0x6d][0], f"call {read:x}"
    counts = {min(select):instruction_count(select, {0x11e:(63,64)}, {}),
              min(retain):instruction_count(retain, {0x3a:(135,136)}, {}), read:0}
    return instruction_count(resolved, {0x7c:(0,1), 0xc1:(1,131)}, counts, take_last=(0xc1,))


def check_mailbox(mailbox, reference):
    for prompt in (b"", b"hello", "각".encode()*21, b"x"*64, b"x"*65, b"x"*127,
                   b"\xff", b"x"*63+b"\x80", b"\xf0\x9f\x98"):
        def encode(binary):
            return subprocess.run([binary, "encode-input"], input=prompt, capture_output=True,
                                  timeout=60, check=True).stdout
        expected = encode(reference)
        assert len(expected) == 1052 and encode(mailbox) == expected
