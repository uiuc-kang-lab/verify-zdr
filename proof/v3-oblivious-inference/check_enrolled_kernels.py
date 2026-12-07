"""Ordinary BF16 embedding, matrix and normalization instruction schedules."""
import re
from pathlib import Path

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_embedding import BLOCKS, check_loop, relocated_block
from check_matvec import check_frame, check_values, lift, SHAPES
from check_wipe import block


def sites(code,start,end):
    return sum(start <= pc < end for pc in code)


def matrix(image,z3=None):
    # Same instruction boundaries and branch destinations as the audited BF16
    # reduction, relocated as one unit. No callee in the ordinary region.
    code = instructions(image.path,"7decoder6matvec","t")
    shift = min(code)-0x48600
    old = {}
    for pc,(end,op) in code.items():
        jump = re.fullmatch(r"(j\w+) ([a-f0-9]+)",op)
        if jump:
            op = f"{jump[1]} {int(jump[2],16)-shift:x}"
        old[pc-shift] = end-shift,op
    check_frame(old)
    check_values(old)
    if z3 is not None:
        from check_client_reply import solve
        for w,r in SHAPES:
            solve(z3,lift(old,w,r),["sat","unsat"])
    block(old,0x48950,"""lea (%r14,%rdi,1),%r9
cmp %rax,%r9
ja 48a05""")
    block(old,0x4898a,"""add $0x10,%rdi
cmp %rdi,%r10
jne 48950""")
    block(old,0x489e0,"""inc %r15
sub %rdx,%rbx
add %rdx,%r11
add %rdx,%r14
cmp (%rsp),%r15
jne 48940""")
    def count(width,rows):
        # A group consumes 16 weight bytes and eight inputs. The greatest
        # exclusive byte end for each row is exactly (row+1)*2*width.
        assert width%8 == 0 and 0 < width*rows*2 < 1<<63
        return (sites(old,0x48600,0x4862e) + sites(old,0x48919,0x48940)
                + rows*(sites(old,0x48940,0x48950) + (width//8)*sites(old,0x48950,0x48993)
                        + sites(old,0x48993,0x489f6)) + sites(old,0x489f6,0x48a05))
    # The enrolled driver checks these six shape counts across 28 layers.
    calls = (28,56,28,56,28,1)
    return sum(n*count(w,r) for n,(w,r) in zip(calls,SHAPES))


def embedding(image,z3=None):
    code = instructions(image.path,"9embedding4scan","T")
    # The successful outer dispatch and initialization, the public-width
    # exit, and a 4096-byte output memset before the BF16 scan.
    assert block(code,0x54b80,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %rcx,%r14
mov %rdx,%r15
mov %rsi,%r12
mov (%rdi),%rbp
mov 0x10(%rdi),%rbx
mov %rbx,%r13
test %rbp,%rbp
je 54bb6
mov %rbx,%r13
cmp $0x1,%ebp
jne 54ce5""") == 0x54bb2
    assert block(code,0x54ce5,"""shr $1,%r13
test %r14,%r14
jne 54bbf""") == 0x54cf1
    assert block(code,0x54bbf,"""mov %rdi,0x10(%rsp)
lea 0x0(,%r14,4),%rdx
mov %r15,%rdi
xor %esi,%esi
call *0x587769(%rip)
test %r13,%r13
je 54cfa
mov 0x10(%rsp),%rax
mov 0x8(%rax),%r9
mov $0x1,%edi
xor %ecx,%ecx
xor %r11d,%r11d
xor %esi,%esi
jmp 54c5a""") == 0x54bf7
    assert block(code,0x54cfa,"""add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""") == 0x54d09
    assert image.names[indirect_target(image,code[0x54bd1])] == "memset"
    shift = 0xc000
    if z3 is not None:
        check_loop(code,z3,relocation=shift)
    per_element = 0
    for start,lines in BLOCKS:
        end = relocated_block(code,start,lines,shift)
        per_element += len(lines.splitlines())
    assert end == 0x54c5a and 155582464 < 1<<32
    return per_element*155582464 + sum(sites(code,a,b) for a,b in (
        (0x54b80,0x54bb2),(0x54ce5,0x54cf1),(0x54bbf,0x54bf7),(0x54cfa,0x54d09)))


def normalization(image):
    code = instructions(image.path,"11transformer4norm","t")
    assert block(code,0x54050,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
test %rsi,%rsi
je 54085
mov %r8,%rbx
mov %rcx,%r12
mov %rdx,%r13
mov %rsi,%r14
mov %rdi,%r15
mov %r14d,%eax
and $0x3,%eax
cmp $0x4,%rsi
jae 540c0""") == 0x5407b
    assert block(code,0x540c0,"""movabs $0x1ffffffffffffffc,%rdx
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
jne 540e0
test %rax,%rax
je 54145""") == 0x54129
    assert block(code,0x54145,"""movd %xmm0,%edi
xorps %xmm0,%xmm0
cvtsi2ss %r14d,%xmm0
movd %xmm0,%esi
lea -0x391c(%rip),%rbp
call *%rbp
movd %eax,%xmm0
addss 0x462ade(%rip),%xmm0
call *0x588008(%rip)
movd %xmm0,%esi
mov $0x3f800000,%edi
call *%rbp
movd %eax,%xmm0
mov 0x0(%r13),%rax
mov 0x8(%r13),%rcx
mov 0x10(%r13),%rsi
test %rax,%rax
je 5420c
cmp $0x1,%eax
jne 5422e""") == 0x54199
    assert block(code,0x5422e,"""add %r14,%r14
lea (%rbx,%rbx,1),%rdx
xor %edi,%edi
nopw 0x0(%rax,%rax,1)
cmp %rsi,%rdi
jae 5438a
lea 0x1(%rdi),%rax
cmp %rsi,%rax
jae 5437a
cmp %rdi,%rdx
je 54357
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
jne 54240
jmp 54348""") == 0x5429a
    assert block(code,0x54348,"""add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""") == 0x54357
    assert image.names[code[0x54155][0]-0x391c].endswith("15v3_binary32_div11v3_div_bits")
    assert image.names[indirect_target(image,code[0x5416a])].endswith("4sqrt5sqrtf")
    def count(width):
        # Four values per sum-of-squares group, one BF16 weight and one
        # result per final iteration; all three bounds precede private loads.
        assert width in (128,1024) and not width%4
        fixed = ((0x54050,0x5407b),(0x540c0,0x540e0),(0x54124,0x54129),
                 (0x54145,0x54199),(0x5422e,0x54240),(0x54295,0x5429a),(0x54348,0x54357))
        return sum(sites(code,a,b) for a,b in fixed) + (width//4)*sites(code,0x540e0,0x54124) + width*sites(code,0x54240,0x54295)
    return 24*28*count(128) + (2*28+1)*count(1024)


def check(image,z3=None):
    if z3 is not None:
        from check_div_norm import induction
        induction(z3)
    return dict(embedding=embedding(image,z3), matrix=matrix(image,z3), normalization=normalization(image))


if __name__ == "__main__":
    import argparse
    from check_admitted_ordering import UNPACK_SERVICE
    from compare_response_decoder import Image
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("--z3",type=Path)
    args = parser.parse_args()
    print(check(Image(args.service,UNPACK_SERVICE),args.z3))
