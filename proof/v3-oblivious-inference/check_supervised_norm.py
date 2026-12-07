"""Check the nonempty BF16 RMSNorm paths used at widths 128 and 1024."""
import re
import struct

from check_cache import instructions
from check_div_norm import induction
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


def check(image, z3):
    raw = instructions(image, "11transformer4norm", "t")
    entry = min(raw)
    code = {}
    slots, names = relocations(image), symbols(image)
    base, data = rodata(image)
    divider_op = raw[entry+0x105][1].split()[0]
    if divider_op not in ("lea", "mov"):
        raise ValueError("different RMSNorm divider pointer load")
    for pc, (end, asm) in raw.items():
        op, _, args = asm.partition(" ")
        if op in ("jne", "je", "jae", "jmp") and not args.startswith("*"):
            asm = f"{op} {int(args,16)-entry:x}"
        if pc-entry in (0x105,0x112,0x11a):
            match = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", asm)
            if not match:
                raise ValueError("different RMSNorm static operand")
            target = end + int(match[1],16)
            if pc-entry == 0x112:
                offset = target-base
                if not 0<=offset<=len(data)-4 or data[offset:offset+4]!=struct.pack("<f",1e-6):
                    raise ValueError("different RMSNorm epsilon")
                label = "epsilon"
            else:
                suffix, label = ("11v3_div_bits","divider_slot") if pc-entry==0x105 else ("4sqrt5sqrtf","sqrt_slot")
                address = target if op == "lea" else slots.get(target)
                if not names.get(address, "").endswith(suffix):
                    raise ValueError("different RMSNorm arithmetic target")
            asm = asm[:match.start()] + label + asm[match.end():]
        code[pc-entry]=(end-entry,asm)

    block(code,0,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
test %rsi,%rsi
je 35
mov %r8,%rbx
mov %rcx,%r12
mov %rdx,%r13
mov %rsi,%r14
mov %rdi,%r15
mov %r14d,%eax
and $0x3,%eax
cmp $0x4,%rsi
jae 70""")
    block(code,0x70,"""movabs $0x1ffffffffffffffc,%rdx
and %r14,%rdx
xorps %xmm0,%xmm0
xor %ecx,%ecx
data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)
movss (%r15,%rcx,4),%xmm1
movss 0x4(%r15,%rcx,4),%xmm2
mulss %xmm1,%xmm1
addss %xmm1,%xmm0
mulss %xmm2,%xmm2
addss %xmm0,%xmm2
movss 0x8(%r15,%rcx,4),%xmm1
mulss %xmm1,%xmm1
addss %xmm2,%xmm1
movss 0xc(%r15,%rcx,4),%xmm0
mulss %xmm0,%xmm0
addss %xmm1,%xmm0
add $0x4,%rcx
cmp %rcx,%rdx
jne 90
test %rax,%rax
je f5""")
    block(code,0xf5,f"""movd %xmm0,%edi
xorps %xmm0,%xmm0
cvtsi2ss %r14d,%xmm0
movd %xmm0,%esi
{divider_op} divider_slot,%rbp
call *%rbp
movd %eax,%xmm0
addss epsilon,%xmm0
call *sqrt_slot
movd %xmm0,%esi
mov $0x3f800000,%edi
call *%rbp
movd %eax,%xmm0
mov 0x0(%r13),%rax
mov 0x8(%r13),%rcx
mov 0x10(%r13),%rsi
test %rax,%rax
je 1bc
cmp $0x1,%eax
jne 1de""")
    block(code,0x1de,"""add %r14,%r14
lea (%rbx,%rbx,1),%rdx
xor %edi,%edi
nopw 0x0(%rax,%rax,1)
cmp %rsi,%rdi
jae 33a
lea 0x1(%rdi),%rax
cmp %rsi,%rax
jae 32a
cmp %rdi,%rdx
je 307
movzbl 0x1(%rcx,%rdi,1),%eax
shl $0x18,%eax
movzbl (%rcx,%rdi,1),%r8d
shl $0x10,%r8d
or %eax,%r8d
movd %r8d,%xmm1
movss (%r15,%rdi,2),%xmm2
mulss %xmm0,%xmm2
mulss %xmm1,%xmm2
movss %xmm2,(%r12,%rdi,2)
add $0x2,%rdi
cmp %rdi,%r14
jne 1f0
jmp 2f8""")
    block(code,0x2f8,"""add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    induction(z3)
    return [128, 1024]
