"""Bind five ordinary generation reset costs and nested cuts to the enrolled ELF."""
import re
from pathlib import Path

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_packet_clock_kernel import instructions as region
from check_wipe import block


def check(image,generate):
    def code(pc):
        name = image.names[pc]
        return instructions(image.path,name,"T" if pc in (0x27030,0x53b20,0x50ef0) else "t")

    def target(c,pc,suffix):
        dest = indirect_target(image,c[pc])
        assert dest is not None and image.names[dest].endswith(suffix)
        return dest

    # Two successful allocations in V3Workspace::new: workspace_plan supplies
    # the chronological cache word count; logits always use 151936 u32s.
    workspace = code(0x27030)
    # R15 retains cache allocation; the second successful return is the logit base.
    assert block(workspace,0x2703d,"""mov %rdi,%rbx
mov %rsp,%rdi
mov $0x107,%esi
mov $0x2,%edx
mov $0xffffffffffffffff,%rcx
call *0x5b5486(%rip)
cmpl $0x1,(%rsp)
jne 2709a
mov 0x8(%rsp),%r13
lea 0x0(,%r13,4),%r14
mov %r13,%rax""") == 0x27070
    assert block(workspace,0x270a7,"""test %r14,%r14
je 270d3
call *0x5b5cde(%rip)
mov $0x4,%r12d
mov $0x4,%esi
mov %r14,%rdi
call *0x5b5c7a(%rip)
test %rax,%rax
je 2708e
mov %rax,%r15
mov %r13,%r14
jmp 270dc""") == 0x270d3
    assert block(workspace,0x270dc,"""call *0x5b5cae(%rip)
mov $0x94600,%edi
mov $0x4,%esi
call *0x5b5c4e(%rip)
test %rax,%rax
je 27127
mov %r14,(%rbx)
mov %r15,0x8(%rbx)
mov %r13,0x10(%rbx)
movq $0x25180,0x18(%rbx)
mov %rax,0x20(%rbx)
movq $0x25180,0x28(%rbx)""") == 0x27116
    target(workspace,0x27054,"workspace_plan")
    alloc = target(workspace,0x270c0,"___rust_alloc_zeroed")
    assert target(workspace,0x270ec,"___rust_alloc_zeroed") == alloc
    plan = code(0x53b20)
    # With 263 positions, plan returns word count = 263 * 28 * 2048.
    assert block(plan,0x53b20,"""mov %rdi,%rax
lea -0x801(%rsi),%rdi
cmp $0xfffffffffffff800,%rdi
setb %dil
cmp $0x801,%rdx
setae %r8b
or %dil,%r8b
je 53b4b""") == 0x53b45
    assert block(plan,0x53b4b,"""imul $0xe000,%rsi,%rsi
or %rsi,%rdx
lea 0x0(,%rdx,4),%rdi
cmp %rcx,%rdi
jbe 53b68""") == 0x53b62
    assert block(plan,0x53b68,"""mov %rsi,0x8(%rax)
mov %rsi,0x10(%rax)
mov %rdx,0x18(%rax)
mov %rdx,0x20(%rax)
mov %rdi,0x28(%rax)
mov $0x1,%ecx
mov %rcx,(%rax)
ret""") == 0x53b85
    platform = code(max(pc for pc in image.names if pc <= 0x2252d))
    # Recover the two returned pointers through the stack copies into the producer.
    assert block(platform,0x2252d,"""lea 0x350(%rsp),%rdi
call *0x5ba3a5(%rip)
mov 0x350(%rsp),%rax
cmp $0xffffffffffffffff,%rax
je 226c7
mov 0x358(%rsp),%r12
mov 0x360(%rsp),%r13
movdqu 0x368(%rsp),%xmm0
movdqu %xmm0,0x68(%rsp)
mov 0x378(%rsp),%rcx
mov %rcx,0x78(%rsp)
mov %rax,0x50(%rsp)
mov %r12,0x58(%rsp)
mov %r13,0x60(%rsp)
lea 0x2d0(%rsp),%r15
mov %r15,%rdi
mov %ebx,%esi""") == 0x22595
    assert block(platform,0x2259b,"""cmpq $0x25180,0x78(%rsp)
jne 226ad
mov 0x1b8(%rsp),%rsi
mov 0x1c0(%rsp),%rdx
mov 0x70(%rsp),%rbx
lea 0x113d0(%rsp),%rdi
mov $0x107,%r9d
mov %r12,%rcx
mov %r13,%r8
call *0x5ba5b7(%rip)
mov 0x113d0(%rsp),%r14
cmp $0xffffffffffffffff,%r14""") == 0x225e5
    assert block(platform,0x225eb,"""movups 0x113d8(%rsp),%xmm0
movaps %xmm0,0x240(%rsp)
lea 0x113e8(%rsp),%rsi
lea 0x368(%rsp),%rdi
mov $0x11050,%edx
call *0x5ba89a(%rip)
mov %rbx,0x113b8(%rsp)
movq $0x25180,0x113c0(%rsp)
mov %r15,0x113c8(%rsp)
mov %r14,0x350(%rsp)
movdqa 0x240(%rsp),%xmm0
movdqu %xmm0,0x358(%rsp)""") == 0x2264c
    target(platform,0x22535,"V3Workspace3new")
    target(platform,0x225d3,"from_bf16_bytes")
    target(platform,0x22610,"memcpy")
    decoder = code(0x50ef0)
    # Constructor saves the cache base and length at +0x40 and +0x48.
    assert block(decoder,0x50f24,"""imul $0xe000,%r9,%rdx
cmp %rdx,%r8
jne 50fcb
push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
lea 0x0(,%r8,4),%rdx
lea 0x6092e(%rip),%r14
mov %rcx,%rdi
mov %rsi,%r15
xor %esi,%esi
mov %rax,%rbx
mov %r9,%r12
mov %r8,%r13
mov %rcx,%rbp""") == 0x50f62
    assert block(decoder,0x50fa4,"""mov %rbp,0x40(%rbx)
mov %r13,0x48(%rbx)
movq $0x0,0x50(%rbx)""") == 0x50fb4
    assert 0x368+(0x40-0x18)==0x350+0x40
    assert 0x113b8-0x350==0x11068 and 0x368+(0x70-0x68)==0x350+0x20
    assert 263*28*2048 == 0x107*0xe000 and 4*151936 == 0x94600

    # Both align=4 requests take the tail call to calloc(size,1).
    allocation = code(0x7ad90)
    # Requested sizes exceed 0x1ffeb and fit the signed range.
    assert block(allocation,0x7ad9b,"""mov %rdi,%rbx
cmp $0x11,%rsi
setb %al
cmp %rdi,%rsi
setbe %cl
test %cl,%al
je 7adc5
mov $0x1,%esi
mov %rbx,%rdi
add $0x10,%rsp
pop %rbx
pop %r14
pop %rbp
jmp *0x561c7b(%rip)""") == 0x7adc5
    assert image.names[alloc].endswith("___rust_alloc_zeroed")
    assert region(image.path,alloc,alloc+5)[0].split(" <")[0] == "jmp 7ad90"
    assert image.slots[allocation[0x7adbf][0]+0x561c7b] == 0xac1a7
    assert min(263*28*2048*4,151936*4)>0x1ffeb

    # calloc preserves malloc's successful return in RBP. Its other exit
    # is memset's destination-preserving tail call. __libc_malloc_impl
    # obtains a page-aligned Linux anonymous mapping for these large sizes.
    calloc = instructions(image.path,"calloc","T")
    # Ordinary nonnull calloc return routes.
    assert block(calloc,0xac1a7,"""push %r12
mov %rdi,%r12
mov %rsi,%rdi
push %rbp
push %rbx
test %rsi,%rsi
je ac1c2
mov %r12,%rax
mul %rsi
jo ac244
imul %rdi,%r12
mov %r12,%rdi
call ac27d
mov %rax,%rbp
test %rax,%rax
je ac25f""") == 0xac1da
    assert block(calloc,0xac25f,"""mov %rbp,%rax
pop %rbx
pop %rbp
pop %r12
ret
pop %rbx
mov %r12,%rdx
mov %rbp,%rdi
xor %esi,%esi
pop %rbp
pop %r12
jmp b187c""") == 0xac278
    assert not any(op.endswith((",%rbp",",%ebp")) for pc,(_,op) in calloc.items()
                   if 0xac1d1<=pc<0xac244 or 0xac253<=pc<0xac25f)
    assert region(image.path,0xac27d,0xac282)[0].split(" <")[0] == "jmp ad5f9"
    malloc = instructions(image.path,"__libc_malloc_impl","t")
    # Metadata points back to the mapping; the selected slot index R14 is zero.
    assert block(malloc,0xad5f9,"""movabs $0x7fffffffffffeffe,%rax
push %r15
push %r14
push %r13
push %r12
push %rbp
push %rbx
sub $0x8,%rsp
cmp %rax,%rdi
ja ad7c3
mov %rdi,%rbp
cmp $0x1ffeb,%rdi
ja ad7d6""") == 0xad62a
    assert block(malloc,0xad7d6,"""lea 0x14(%rdi),%r14
xor %r9d,%r9d
mov $0xffffffff,%r8d
xor %edi,%edi
mov $0x22,%ecx
mov $0x3,%edx
mov %r14,%rsi
call ae254
mov %rax,%r12
cmp $0xffffffffffffffff,%rax
je ada39""") == 0xad804
    assert block(malloc,0xad823,"""call ac9e0
mov %rax,%r13
test %rax,%rax
je ad8aa
mov %r12,0x10(%rax)
xor %r14d,%r14d
mov %rax,(%r12)""") == 0xad83b
    assert block(malloc,0xad861,"""mov %rax,0x20(%r13)
mov 0x530d01(%rip),%eax
lea 0x1(%rax),%ebx
mov %ebx,0x530cf8(%rip)
jmp ad78b""") == 0xad879
    assert block(malloc,0xad933,"""imul %rcx,%r14
mov %rcx,%rax
mov 0x10(%r13),%rdi
movzbl %bl,%edx
sub %rbp,%rax
sub $0x4,%rax
lea 0x10(%rdi,%r14,1),%r8""") == 0xad94d
    assert block(malloc,0xad9af,"""test %edx,%edx
je ad9cb
mov %dx,-0x2(%r8)
shl $0x4,%edx
movslq %edx,%rdx
movb $0xe0,-0x3(%r8)
add %rdx,%r8
movb $0x0,-0x4(%r8)""") == 0xad9cb
    assert block(malloc,0xada1b,"""add $0x8,%rsp
mov %r8,%rax
pop %rbx
pop %rbp
pop %r12
pop %r13
pop %r14
pop %r15
ret""") == 0xada2d
    assert image.names[0xae254].endswith("mmap")
    # The initial R8 equals map+16+0*stride. Every later update before
    # return either preserves it, adds a multiple of 16, or yields NULL.
    writes=[(pc,op) for pc,(_,op) in malloc.items() if pc>=0xad94d and
            (op.endswith(",%r8") or op.endswith(",%r8d"))]
    assert writes==[(0xad9c3,"add %rdx,%r8"),(0xada39,"xor %r8d,%r8d")]
    # The mmap-backed metadata names its allocation across unlock; R14 is
    # callee-saved and both stride arms enter the same scaled slot address.
    assert block(malloc,0xad78b,"""lea 0x531cf6(%rip),%rdi
call b1a02
testb $0x1f,0x20(%r13)
jne ad916
mov 0x20(%r13),%rcx
test $0xfffffffffffff000,%rcx
je ad916
and $0xfffffffffffff000,%rcx
sub $0x10,%rcx
jmp ad933""") == 0xad7c3
    assert not any(op.endswith((",%r14",",%r14d",",%r14w",",%r14b")) for pc,(_,op) in malloc.items()
                   if 0xad916<=pc<0xad933 or 0xad837<=pc<0xad879)

    # Caller instruction counts identify the PC immediately after each CALL.
    # Only these PCs permit a partial reset offset in the generation game.
    b = min(generate)
    cuts = [sum(start<=pc<=b+off for pc in generate) for start,off in
            ((b,0x39),(b,0x60),(b+0x26d,0x28b),(b+0x26d,0x2bb),(b+0x26d,0x2c9))]
    assert [generate[b+off][1] for off in (0x2bb,0x2c9)] == ["call *%rbx"]*2
    memset = next(pc for pc,n in image.names.items() if n=="memset")
    def length(a,b): return len(region(image.path,memset+a,memset+b))
    aligned = length(0,0x18)+length(0x90,0xae)
    unaligned = aligned+length(0xae,0xc4)
    assert (aligned,unaligned)==(14,22)
    expected = dict(zip(("ENTRY_CACHE","ENTRY_SCRATCH","EXIT_CACHE","EXIT_SCRATCH","EXIT_LOGITS"),cuts))
    expected.update(RESET_ALIGNED=aligned,RESET_UNALIGNED=unaligned)
    proof = Path(__file__).with_name("generate_instruction_count.rs").read_text()
    for name,value in expected.items():
        bound, = re.findall(rf"^pub const {name}:u64=(\d+);$",proof,re.M)
        assert int(bound) == value
    return sum((aligned,unaligned,aligned,unaligned,aligned))
