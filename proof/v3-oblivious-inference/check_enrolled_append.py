"""Native chronological K/V append inside the enrolled x86-64 Decoder::step."""
import hashlib
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_stack_wipe import MEMSET
from check_wipe import block


def check_frame(code):
    # The ABI preserves R13 and R14 across calls. Track the staging pointer
    # and stack alignment through both edges of every intraprocedural branch.
    targets = {0x52625, 0x52737, 0x52bb1}
    todo = [(min(code), False, False, 8)]
    seen = set()
    reached = set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        pc, staging, decoder, alignment = state
        if pc in targets:
            assert staging and decoder and alignment == 0
            reached.add(pc)
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op in ("ret", "ud2"):
            continue
        if op not in ("test", "cmp", "push", "call"):
            if re.search(r"(?:^|,)%r13[dwb]?$", args):
                staging = asm == "lea 0xa8(%rsp),%r13"
            if re.search(r"(?:^|,)%r14[dwb]?$", args):
                decoder = pc == 0x5102d and asm == "mov %rdi,%r14"
        if op in ("push", "pop") or args.endswith(",%rsp"):
            if op == "push":
                delta = -8
            elif op == "pop":
                delta = 8
            else:
                size = re.fullmatch(r"\$(0x[0-9a-f]+),%rsp",args)
                assert size and op in ("add","sub")
                delta = int(size[1],16) * (1 if op == "add" else -1)
            alignment = (alignment + delta) % 16
            staging = False
        if op.startswith("j"):
            todo.append((int(args,16),staging,decoder,alignment))
        if op != "jmp" and nxt in code:
            todo.append((nxt,staging,decoder,alignment))
    assert reached == targets


def check_body(code):
    # Public driver layer begins at zero and advances through 27.
    assert block(code,0x511af,"""xor %eax,%eax
data16 data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)
mov %rax,0x68(%rsp)""") == 0x511c5
    assert block(code,0x52b48,"""mov 0x68(%rsp),%rax
inc %rax
cmp $0x1c,%rax
lea 0x1068(%r14),%r13
jne 511c0""") == 0x52b61
    assert block(code,0x52625,"""mov $0x1000,%edx
mov %r13,%rdi
lea 0x4068(%r14),%rsi
lea 0x5f1ea(%rip),%r12
call *%r12
mov $0x1000,%edx
lea 0x10a8(%rsp),%rdi
lea 0x5068(%r14),%rsi
call *%r12
mov 0x28(%r14),%rax
cmp 0x20(%r14),%rax
mov 0x68(%rsp),%rax
je 52bb1
cmp 0x30(%r14),%rax
jne 52bb1
cmpq $0x800,0x38(%r14)
jne 52bb1
cmpb $0x1,0x58(%r14)
jne 52bb1
mov 0x48(%r14),%rsi
mov 0x50(%r14),%rdi
mov %rsi,%rax
sub %rdi,%rax
cmp $0x800,%rax
jb 52bb1
mov 0x40(%r14),%rax
xor %ecx,%ecx
jmp 526d1""") == 0x526ad
    assert block(code,0x526b0,"""mov 0xac(%rsp,%rcx,4),%edi
mov %edi,(%rax,%rdx,4)
inc %rdx
mov %rdx,0x50(%r14)
mov %rdx,%rdi
add $0x2,%rcx
cmp $0x800,%rcx
je 52710
mov %rsi,%rdx
cmp %rsi,%rdi
je 526f3
jae 52e59
mov 0xa8(%rsp,%rcx,4),%edx
mov %edx,(%rax,%rdi,4)
inc %rdi
mov %rdi,0x50(%r14)
mov %rdi,%rdx
mov %rsi,%rdi
cmp %rsi,%rdx
je 526c4
jb 526b0
jmp 52e56""") == 0x52702
    assert block(code,0x52710,"""mov 0x18(%r14),%rcx
mov 0x30(%r14),%rax
dec %rcx
cmp %rcx,%rax
jne 52730
lea 0x28(%r14),%rax
incq (%rax)
xor %eax,%eax
jmp 52733
nopl 0x0(%rax,%rax,1)
inc %rax
mov %rax,0x30(%r14)
mov $0x2000,%edx
mov %r13,%rdi
xor %esi,%esi
call *0x589bf9(%rip)
mov %r13,0x18(%rsp)
lea 0x18(%rsp),%rax""") == 0x52751
    assert block(code,0x52bb1,"""mov $0x2000,%edx
mov %r13,%rdi
xor %esi,%esi
call *0x58977f(%rip)
mov %r13,0x18(%rsp)
lea 0x18(%rsp),%rax""") == 0x52bcb


def check(image):
    code = instructions(image.path,"7decoderNtB4_7Decoder4step","T")
    check_frame(code)
    check_body(code)
    copy = code[0x52634][0] + 0x5f1ea
    assert image.names[copy] == "memcpy"
    # This musl memcpy takes the aligned destination path for both 4-KiB
    # copies (512 forward REP MOVSQ elements, no byte tail).
    assert image.primitive("memcpy",50) == bytes.fromhex(
        "4889f84883fa087214f7c707000000740ca448ffcaf7c70700000075f4"
        "4889d148c1e903f348a583e2077405a4ffca75fbc3")
    for pc in (0x52741,0x52bbb):
        assert image.names[indirect_target(image,code[pc])] == "memset"
    assert hashlib.sha256(image.primitive("memset",196)).hexdigest() == MEMSET

    # At every admitted append, both cursor checks in every pair are strict:
    # the greatest touched cursor is used+2047. The counters fit in u64.
    width, layers, positions = 2048, 28, 262
    capacity = 263 * layers * width
    for record in range(positions * layers):
        used = width * record
        assert 0 <= used and used + width <= capacity < (1 << 63) // 4
        pos, layer = divmod(record,layers)
        successor = (pos+1,0) if layer == layers-1 else (pos,layer+1)
        assert used + width == width * (successor[0]*layers + successor[1])
    pairs = 0
    for i in range(0,width,2):
        assert i + 1 < width and (i+2 == width) == (i == 2046)
        pairs += 1
    # From D1 through FB, then B0 through CF: even word in EDX, overwritten
    # by the public cursor before reuse; odd word in EDI, likewise overwritten.
    pair_sites = sum(0x526d1 <= pc <= 0x526fb or 0x526b0 <= pc <= 0x526cf for pc in code)
    assert (pairs,pair_sites) == (1024,21)
    changed = code.copy()
    changed[0x526b7] = code[0x526b7][0], "mov %edi,(%rax,%rdi,4)"
    try:
        check_body(changed)
    except ValueError as err:
        assert "mov %edi,(%rax,%rdi,4)" in str(err)
    else:
        raise ValueError("accepted private payload as cache write index")
    loop = pairs * pair_sites
    common = sum(0x52625 <= pc <= 0x526ab or 0x52710 <= pc <= 0x5271e or
                 0x52733 <= pc <= 0x5274c for pc in code)
    ordinary = loop + common + 1  # 0x52730
    final = loop + common + sum(0x52720 <= pc <= 0x52729 for pc in code)
    assert (ordinary, final) == (21545, 21548)
    return {"record_words":width, "pairs":pairs, "commit_loop_instructions":loop,
            "caller_instructions_layers_0_to_26":ordinary, "caller_instructions_layer_27":final}
