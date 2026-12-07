"""Verify chronological cache appends and record wipes in the integer-divider service."""
import argparse
import hashlib
from pathlib import Path
import re

from check_cache import capacity_induction, instructions
from check_service_div import SERVICE
from check_stack_wipe import MEMSET, memset_body
from check_sqrt import output
from check_wipe import block
from compare_stack_wipe import relocations, symbols


def record_address(code):
    # R12 is callee-saved. Follow both branch outcomes and conservatively
    # drop its stack-relative identity whenever the stack or R12 is assigned.
    queue = [(min(code), False)]
    seen = set()
    targets = {0x48375, 0x48498, 0x4894d}
    while queue:
        pc, valid = queue.pop()
        if (pc, valid) in seen:
            continue
        seen.add((pc, valid))
        if pc in targets and not valid:
            raise ValueError("uncertified stack record base")
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op in ("ret", "ud2"):
            continue
        if asm == "lea 0xb8(%rsp),%r12":
            valid = True
        elif op in ("push", "pop") or (op not in ("test", "cmp", "call") and
                re.search(r"(?:^|,)(?:%r12[dwb]?|%rsp|%esp|%spl|%sp)$", args)):
            valid = False
        if op.startswith("j"):
            queue.append((int(args, 16), valid))
        if op != "jmp" and nxt in code:
            queue.append((nxt, valid))
    if not all((pc, True) in seen for pc in targets):
        raise ValueError("unreached cache route")


def check(binary,z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("different decoder")
    code = instructions(binary,"7decoderNtB4_7Decoder4step","T")
    record_address(code)
    # Copy two contiguous 4096-byte halves into the 8192-byte stack record.
    block(code,0x48375,"""mov $0x1000,%edx
mov %r12,%rdi
lea 0x4068(%r14),%rsi
lea 0x5b8c8(%rip),%r13
call *%r13
mov $0x1000,%edx
lea 0x10b8(%rsp),%rdi
lea 0x5068(%r14),%rsi
call *%r13""")
    # Read the exact next pair and publish both words at successive cache indices.
    block(code,0x483a5,"""mov 0x28(%r14),%rax
cmp 0x20(%r14),%rax
mov 0x90(%rsp),%r13
je 4894d
cmp 0x30(%r14),%r13
jne 4894d
cmpq $0x800,0x38(%r14)
jne 4894d
cmpb $0x1,0x58(%r14)
jne 4894d
mov 0x48(%r14),%rsi
mov 0x50(%r14),%rdi
mov %rsi,%rcx
sub %rdi,%rcx
cmp $0x800,%rcx
jb 4894d
mov 0x40(%r14),%rcx
xor %edx,%edx
jmp 4841d
data16 data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)
add $0x2,%rdx
cmp $0x800,%rdx
je 48470
mov %rsi,%r8
cmp %rsi,%rdi
je 48441
jae 48c3d
mov 0xb8(%rsp,%rdx,4),%r8d
mov %r8d,(%rcx,%rdi,4)
inc %rdi
mov %rdi,0x50(%r14)
mov %rdi,%r8
mov %rsi,%rdi
cmp %rsi,%r8
je 48410
jae 48c3a
mov 0xbc(%rsp,%rdx,4),%edi
mov %edi,(%rcx,%r8,4)
inc %r8
mov %r8,0x50(%r14)
mov %r8,%rdi
jmp 48410""")
    # Advance the layer or position and clear the temporary record on success.
    block(code,0x48470,"""lea 0x18(%r14),%rcx
mov (%rcx),%rcx
dec %rcx
cmp %rcx,%r13
jne 48490
inc %rax
lea 0x28(%r14),%rcx
mov %rax,(%rcx)
xor %eax,%eax
jmp 48494
nopl (%rax)
lea 0x1(%r13),%rax
mov %rax,0x30(%r14)
mov $0x2000,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x581040(%rip)
mov %r12,0x38(%rsp)
lea 0x38(%rsp),%rax""")
    # The descriptor-rejection route clears the same temporary before returning.
    block(code,0x4894d,"""mov $0x2000,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x580b8b(%rip)
mov %r12,0x38(%rsp)
lea 0x38(%rsp),%rax""")
    names, slots = symbols(binary), relocations(binary)
    copy = code[0x48384][0] + 0x5b8c8
    if names[copy] != "memcpy":
        raise ValueError("different record copy")
    # Both destinations are 8-byte aligned under the ordinary x86-64
    # entry convention and the six pushes and 0x20b8-byte frame allocation.
    block(code, min(code), """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0xb8,%rsp""")
    body = output("objdump","-dw", f"--start-address={copy:#x}",
                  f"--stop-address={copy+0x32:#x}",binary)
    copy_code = {}
    for line in body.splitlines():
        fields = line.strip().split("\t")
        if len(fields) == 3:
            pc = int(fields[0][:-1], 16)
            copy_code[pc] = (pc+len(bytes.fromhex(fields[1])), " ".join(fields[2].split(" <")[0].split()))
    block(copy_code,copy,"""mov %rdi,%rax
cmp $0x8,%rdx
jb a3c70
test $0x7,%edi
je a3c70
movsb %ds:(%rsi),%es:(%rdi)
dec %rdx
test $0x7,%edi
jne a3c64
mov %rdx,%rcx
shr $0x3,%rcx
rep movsq %ds:(%rsi),%es:(%rdi)
and $0x7,%edx
je a3c84
movsb %ds:(%rsi),%es:(%rdi)
dec %edx
jne a3c7f
ret""")
    wipes = {slots[code[pc][0]+offset] for pc, offset in
             ((0x484a2,0x581040),(0x48957,0x580b8b))}
    if len(wipes) != 1 or hashlib.sha256(memset_body(binary,wipes.pop())).hexdigest() != MEMSET:
        raise ValueError("different wipe implementation")
    capacity_induction(z3)
    print("2048 ordered words and both 8192-byte record wipes bound to the decoder frame")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
