"""Bind the borrowed-record generator and its BF16 normalization to the verified loops."""
import argparse
from pathlib import Path
import struct

from check_borrowed_records import SERVICE
from check_cache import instructions
from check_div_norm import induction
from check_generation_value import constructor, copies, forwarded, prefix
from check_rounds import RoundLayout, round_flow
from check_sqrt import disassemble
from check_stack_wipe import SERVICE as STACK
from check_wipe import block
from compare_response_decoder import Image


def generator(previous, current, z3):
    old = Image(previous, STACK)
    name, = [n for n in old.functions if n.endswith("9v3_decode8generate")]
    before = old.instructions(name)
    if before != current.instructions(name) or old.primitive("memset",196) != current.primitive("memset",196):
        raise ValueError("different generator code, target, constant or wipe")
    _,_,code = disassemble(current.path,name)
    layout = RoundLayout(0x4aa6f,0x4aa10,0x4abcd,0x4aae0,"*0x57ffd2(%rip)","rbp")
    target = current.slots[code[layout.step][0]+0x57ffd2]
    if not current.names[target].endswith("7Decoder4step"):
        raise ValueError("different decoder step")
    count = round_flow(code,layout)
    prefix(z3)
    print(f"{len(before)} generator sites match, {count} round sites checked for private branches and addresses")


def construction(previous, current):
    old = Image(previous, STACK)
    constructor(previous)
    copies(previous)
    name = current.names[0x465f0]
    fp = current.names[0x19d60]
    if (not name.endswith("7Decoder15from_bf16_bytes") or old.instructions(name) != current.instructions(name)
            or not fp.endswith("13nitro_service14fp_environment5valid")
            or old.instructions(old.names[0x18f00],"t") != current.instructions(fp,"t")
            or old.primitive("memcpy",50) != current.primitive("memcpy",50)):
        raise ValueError("different constructor, copy or floating-point check")
    code = instructions(current.path,current.names[0x1b810],"t")
    block(code,0x1c392,"""cmp $0x25180,%rdx
jne 1c49b
mov 0x118(%rsp),%rsi
mov 0x120(%rsp),%rdx
mov 0x90(%rsp),%rbx
lea 0x11350(%rsp),%rdi
mov $0x107,%r9d
call *0x5ae80d(%rip)
mov 0x11350(%rsp),%r12
cmp $0xffffffffffffffff,%r12
je 1c49b
movups 0x11358(%rsp),%xmm0
movaps %xmm0,0x240(%rsp)
lea 0x11368(%rsp),%rsi
lea 0x2e8(%rsp),%rdi
mov $0x11050,%edx
call *0x5aeac8(%rip)
mov %rbx,0x11338(%rsp)
movq $0x25180,0x11340(%rsp)
mov %r15,0x11348(%rsp)
mov %r12,0x2d0(%rsp)
movdqa 0x240(%rsp),%xmm0
movdqu %xmm0,0x2d8(%rsp)
call 19d60
test %al,%al
je 1c4cf
lea 0x5a924e(%rip),%r8
lea 0x14(%rsp),%rdi
lea 0x168(%rsp),%rsi
lea 0x20(%rsp),%rdx
lea 0x2d0(%rsp),%r9
mov $0x1,%ecx
call 150d0""")
    if (current.slots[code[0x1c3c5][0]+0x5ae80d] != 0x465f0
            or current.names[current.slots[code[0x1c402][0]+0x5aeac8]] != "memcpy"
            or "11serve_model" not in current.names[0x150d0]):
        raise ValueError("different constructor or service wiring")
    protocol = instructions(current.path,current.names[0x150d0],"t")
    handler = instructions(current.path,current.names[0x11b90],"t")
    block(protocol,0x159ed,"call 11b90")
    block(protocol,0x15254,"jmp *0x5b5126(%rip)")
    if not current.names[current.slots[protocol[0x15254][0]+0x5b5126]].endswith("8protocol6failed"):
        raise ValueError("different terminal failure target")
    forwarded(protocol,0x159ed,"r9","rdx",8-0x848-48,0x15254)
    forwarded(handler,0x1255c,"rdx","rsi",0x58-0x7f8-48)
    print("263-position constructor, 151936-word logits buffer and FP environment bound to session")


def normalization(image,z3):
    code = instructions(image.path,"11transformer4norm","t")
    # Widths 128 and 1024 both select the four-lane scalar sum and skip the
    # tail. For first lane i, the byte offsets are 4*i+[0,4,8,12] and preserve addition order.
    block(code,0x49190,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
test %rsi,%rsi
je 491c5
mov %r8,%rbx
mov %rcx,%r12
mov %rdx,%r13
mov %rsi,%r14
mov %rdi,%r15
mov %r14d,%eax
and $0x3,%eax
cmp $0x4,%rsi
jae 49200""")
    block(code,0x49200,"""movabs $0x1ffffffffffffffc,%rdx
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
jne 49220
test %rax,%rax
je 49285""")
    for width in (128,1024):
        if (width & 0x1ffffffffffffffc) != width or width%4 or width >= 2**31:
            raise ValueError("invalid grouped sum or signed width conversion")
    block(code,0x49285,"""movd %xmm0,%edi
xorps %xmm0,%xmm0
cvtsi2ss %r14d,%xmm0
movd %xmm0,%esi
lea -0xadc(%rip),%rbp
call *%rbp
movd %eax,%xmm0
addss 0x45f312(%rip),%xmm0
call *0x581048(%rip)
movd %xmm0,%esi
mov $0x3f800000,%edi
call *%rbp
movd %eax,%xmm0
mov 0x0(%r13),%rax
mov 0x8(%r13),%rcx
mov 0x10(%r13),%rsi
test %rax,%rax
je 4934c
cmp $0x1,%eax
jne 4936e""")
    if (not image.names[code[0x49295][0]-0xadc].endswith("11v3_div_bits")
            or not image.names[image.slots[code[0x492aa][0]+0x581048]].endswith("4sqrt5sqrtf")
            or image.data(".rodata",code[0x492a2][0]+0x45f312,4) != struct.pack("<f",1e-6)):
        raise ValueError("different normalization primitive or epsilon")
    block(code,0x4936e,"""add %r14,%r14
lea (%rbx,%rbx,1),%rdx
xor %edi,%edi
nopw 0x0(%rax,%rax,1)
cmp %rsi,%rdi
jae 494ca
lea 0x1(%rdi),%rax
cmp %rsi,%rax
jae 494ba
cmp %rdi,%rdx
je 49497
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
jne 49380
jmp 49488""")
    block(code,0x49488,"""add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    induction(z3)
    print("BF16 RMS normalization checked for 128 and 1024 words")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stack_wipe",type=Path)
    cli.add_argument("borrowed",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    current=Image(args.borrowed,SERVICE)
    construction(args.stack_wipe,current)
    generator(args.stack_wipe,current,args.z3)
    normalization(current,args.z3)
