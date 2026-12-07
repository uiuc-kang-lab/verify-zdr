"""Verify the post-cutoff response selection, joins and native decoder on the pinned client."""
import re
import sys

from check_bpe_tables_native import indirect_target
from check_uniform_qualification import routine
from check_uniform_exchange_publication import check_spawn, reject_mutation, saved_argument
from check_timed_poll import dominates
from check_wipe import block

CLIENT = "8b16079e2d48189cca1c9f0e2ccfb99eca7e275df46725326636a5b17971d238"


def check_selection(image, body):
    start = min(body)
    # The incoming Rust bool in SIL is exactly zero or one. NEG broadcasts
    # 00 or ff. The first three stores select the ASCII V, 3, A individually.
    block(body,start,"""neg %sil
mov %sil,-0x1(%rsp)
lea -0x1(%rsp),%rax
movzbl -0x1(%rsp),%eax
mov %eax,%ecx
not %cl
movzbl (%rdi),%edx
and %al,%dl
mov %ecx,%esi
and $0x56,%sil
or %dl,%sil
mov %sil,(%rdi)
movzbl 0x1(%rdi),%edx
and %al,%dl
mov %ecx,%esi
and $0x33,%sil
or %dl,%sil
mov %sil,0x1(%rdi)
movzbl 0x2(%rdi),%edx
and %al,%dl
and $0x41,%cl
or %dl,%cl
mov %cl,0x2(%rdi)
movd %eax,%xmm0
movdqa %xmm0,%xmm1""")
    # The second constant keeps only byte zero of the first PANDN result.
    # Its low byte is '1' & !mask; all other bytes use the replicated mask.
    for offset, mnemonic, data in ((0x50,"pandn",b"1\0\0\0"*4),
                                   (0x72,"movdqa",b"\0"+b"\xff"*15)):
        end, op = body[start+offset]
        disp, = re.fullmatch(mnemonic+r" (-?0x[0-9a-f]+)\(%rip\),%xmm1",op).groups()
        assert image.data(".rodata",end+int(disp,16),16) == data
    block(body,start+0x58,"""movq 0x3(%rdi),%xmm2
movdqa %xmm2,%xmm3
pand %xmm0,%xmm3
punpcklbw %xmm0,%xmm0
por %xmm1,%xmm3
pshuflw $0x0,%xmm0,%xmm0""")
    block(body,start+0x7a,"""pand %xmm1,%xmm2
pandn %xmm3,%xmm1
pand %xmm0,%xmm2
por %xmm1,%xmm2
movq %xmm2,0x3(%rdi)
movd 0xb(%rdi),%xmm1
pand %xmm0,%xmm1
movd %xmm1,0xb(%rdi)
and %al,0xf(%rdi)
ret""")


def check_finish(image, finish, *, allocation_free_withheld=False):
    f = min(finish)
    copy = min(routine(image,"8Response15copy_fixed_bodyKj10_"))
    select = min(routine(image,"14uniform_decode13select_record"))
    end = block(finish,f,f"""push %rbp
push %r15
push %r14
push %r12
push %rbx
sub $0x140,%rsp
mov %esi,%ebp
mov %rdi,%r14
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%rbx
mov %rbx,%rsi
call {copy:x}
movzbl 0x20(%r14),%r14d
test %r14b,%r14b
sete %cl
and %bpl,%al
and %cl,%al
movzbl %al,%esi
mov %rbx,%rdi
call {select:x}
movq $0x0,0x20(%rsp)
xorps %xmm0,%xmm0""")
    for offset in range(0x130,0x3f,-16):
        end = block(finish,end,f"movaps %xmm0,{offset:#x}(%rsp)")
    end = block(finish,end,"lea 0x20(%rsp),%rsi\nlea 0x40(%rsp),%rdx\nmov $0x100,%ecx\nmov %rbx,%rdi")
    assert image.names[indirect_target(image,finish[end])].endswith("7v3_wire19decode_for_delivery")
    if allocation_free_withheld:
        from check_allocation_free_withheld import check_decision
        check_decision(image,finish,finish[end][0])
        return
    block(finish,finish[end][0],f"test %ebp,%ebp\nje {f+0xfa:x}\ntest %r14b,%r14b\nje {f+0x1d0:x}")
    block(finish,f+0x1d0,f"test %dl,%dl\nje {f+0x1e5:x}")
    block(finish,f+0x1e5,f"mov %rax,%rbx\ncmp $0x101,%rax\njae {f+0x2c5:x}")
    assert image.names[indirect_target(image,finish[f+0x1f4])].endswith("5stdio6stdout")
    for edge in ((0xd3,0xd9),(0xdb,0xdd),(0xe0,0x1d0),(0x1d2,0x1e5),(0x1ee,0x1f4)):
        dominates(finish,f+0x1f4,(f+edge[0],f+edge[1]))
    # With zero readiness, the only calls before cleanup allocate the same
    # checkpoint error. The fixed wipe returns without entering the writer.
    end, op = finish[f+0xfa]
    disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",op).groups()
    assert image.data(".rodata",end+int(disp,16),33) == b"no addressed record at checkpoint"
    block(finish,end,"mov $0x21,%edx\nmov $0x2a,%edi")
    for off,suffix in ((0x10b,"Error3newReECsh0g7Hz38UNf_3std"),(0x114,"___rust_no_alloc_shim_is_unstable_v2"),(0x124,"___rust_alloc")):
        assert image.names[indirect_target(image,finish[f+off])].endswith(suffix)
    block(finish,f+0x12a,f"test %rax,%rax\nje {f+0x2b5:x}\nmov %rbx,(%rax)")
    for pc,(_,op) in finish.items():
        if f+0x13d <= pc <= f+0x1cf:
            assert not op.startswith("call")
            if op.startswith("j"):
                assert op == f"jne {f+0x140:x}"
    block(finish,f+0x1cf,"ret")


def check_return(image,finish):
    caller = routine(image,"12nitro_client15genuine_request")
    request = routine(image,"18genuine_checkpoint7requestNtNt","NCNvB4_15genuine_request")
    b = min(caller)
    block(caller,b+0x39b,f"""call {min(request):x}
mov 0x20(%rsp),%r15
mov 0x28(%rsp),%rbx
cmp $0xffffffffffffffff,%r15
je {b+0x4bf:x}
mov 0x40(%rsp),%rax
mov %rax,0x148(%rsp)
movups 0x30(%rsp),%xmm0
movups %xmm0,0x138(%rsp)
movzbl 0x48(%rsp),%eax
mov %r15,0x128(%rsp)
mov %rbx,0x130(%rsp)
xor %ecx,%ecx
data16 cs nopw 0x0(%rax,%rax,1)
movb $0x0,0x53c(%rsp,%rcx,1)
movb $0x0,0x53d(%rsp,%rcx,1)
movb $0x0,0x53e(%rsp,%rcx,1)
movb $0x0,0x53f(%rsp,%rcx,1)
add $0x4,%rcx
cmp $0x41c,%rcx
jne {b+0x3f0:x}
movzbl %al,%esi
lea 0x128(%rsp),%rdi
call {min(finish):x}""")
    failure = caller[b+0x5db]
    assert image.names[indirect_target(image,failure)].endswith("18handle_alloc_error")
    dominates(caller,b+0x428,(b+0x3ae,b+0x3b4),(b+0x5db,))


def check_cover_scope(image,worker,memcpy):
    role = "17client_checkpoint"
    request = routine(image,role+"7requestNtNt","NCNvB4_13cover_request")
    run = routine(image,role+"3runNtNt","NCNvB4_13cover_request")
    scope = routine(image,"6scoped5scopeNCINvNt",role+"3run")
    spawn = routine(image,"_RINvNtNtCsh0g7Hz38UNf_3std6thread9lifecycle15spawn_uncheckedNCNCINvNt",role+"3run")
    shim = routine(image,"_RNSNvYNCINvNtNt",role+"3run","9call_once6vtable")
    r,c,s = min(request),min(run),min(scope)
    block(request,r+0x11,"mov %edx,%ebp")
    use, = (pc for pc, (_,op) in request.items() if op=="movzbl %bpl,%r8d")
    saved_argument(request,"rbp",0x11,use-r)
    args = "mov %r12,%rdi\nmov 0x8(%rsp),%rdx\nmov %r14,%rcx" if use-r==0x3da else "mov %rbx,%rdi\nmov %r14,%rdx\nmov %r15,%rcx"
    block(request,use,f"""movzbl %bpl,%r8d
lea 0x4(%rsp),%rsi
{args}
call {c:x}""")
    block(run,c+0x26,"mov %r8d,%ebp")
    layout_shift = 0x144 if use-r==0x3da else 0
    saved_argument(run,"rbp",0x26,0xe6+layout_shift)
    block(run,c+0xe6+layout_shift,"mov %bpl,0x1d4(%rsp)")
    block(run,c+0x128+layout_shift,f"lea 0x60(%rsp),%rdi\ncall {s:x}")
    block(scope,s+0x19,"mov %rdi,%r15")
    block(scope,s+0xa9,"movzbl 0x174(%r15),%eax\nmov %al,0x208(%rsp)")
    block(scope,s+0xe2,"lea 0xb0(%rsp),%rax\nmov %rax,(%rsp)")
    block(scope,s+0x100,f"call {min(spawn):x}")
    check_spawn(image,spawn,shim,worker,memcpy)
    block(scope,s+0x32f,"""movups 0x8(%r12),%xmm0
movups 0x18(%r12),%xmm1
movups 0x28(%r12),%xmm2
movaps %xmm2,0x70(%rsp)
movaps %xmm1,0x60(%rsp)
movaps %xmm0,0x50(%rsp)
movq $0xffffffffffffffff,0x8(%r12)""")
    block(scope,s+0x3c2,f"""mov 0x50(%rsp),%r12
xor %ebx,%ebx
cmp $0xffffffffffffffff,%r12
je {s+0x3d3:x}
mov 0x78(%rsp),%ebx
mov %bl,0xb0(%rsp)
lea 0x14(%rsp),%rdi
lea 0xb0(%rsp),%rsi
mov $0x1,%edx""")
    assert "5Write9write_all" in image.names[int(scope[s+0x3ec][1].split()[1],16)]
    block(scope,s+0x40f,f"movzbl 0x13(%rsp),%eax\ncmp %bl,%al\njbe {s+0x431:x}")


def check_scope(image, cover, worker, memcpy, *, direct=False):
    if cover:
        return check_cover_scope(image,worker,memcpy)
    role = "18genuine_checkpoint"
    request = routine(image,role+"7requestNtNt","NCNvB4_15genuine_request")
    run = routine(image,role+"3runNtNt","NCNvB4_15genuine_request")
    scope = routine(image,"6scoped5scopeNCINvNt",role+"3run")
    spawn = routine(image,"_RINvNtNtCsh0g7Hz38UNf_3std6thread9lifecycle15spawn_uncheckedNCNCINvNt",role+"3run")
    shim = routine(image,"_RNSNvYNCINvNtNt",role+"3run","9call_once6vtable")
    r, c, s = min(request), min(run), min(scope)
    block(request,r+0x11,"mov %ecx,%ebp")
    use, = (pc for pc, (_,op) in request.items() if op=="movzbl %bpl,%r9d")
    saved_argument(request,"rbp",0x11,use-r)
    block(request,use,f"""movzbl %bpl,%r9d
lea 0xc(%rsp),%rdx
mov %rbx,%rdi
mov %r14,%rsi
mov %r15,%rcx
mov %r12,%r8
call {c:x}""")
    block(run,c+0x2f,"mov %r9d,%ebp")
    layout_shift = -0x10 if direct else (0xf8 if use-r==0x3c4 else 0)
    saved_argument(run,"rbp",0x2f,0x109+layout_shift)
    block(run,c+0xd3+layout_shift,"""movl $0x0,0x18(%rsp)
movb $0x0,0x1c(%rsp)
movq $0xffffffffffffffff,0x20(%rsp)
lea 0x18(%rsp),%rax
mov %rax,0x60(%rsp)""")
    block(run,c+0x109+layout_shift,"mov %bpl,0x1d4(%rsp)")
    output_reg = "%rbx" if direct else "%r14"
    block(run,c+0x14d+layout_shift,f"lea 0x60(%rsp),%rsi\nmov {output_reg},%rdi\ncall {s:x}")
    block(scope,s+0x14,"mov %rsi,%r13")
    block(scope,s+0x73,"mov 0x0(%r13),%rbx")
    block(scope,s+0xaf,"movzbl 0x174(%r13),%eax\nmov %al,0x1d8(%rsp)\nmov %rbx,0x88(%rsp)")
    block(scope,s+0xe6,"mov %rbx,%r13\nlea 0x80(%rsp),%rax\nmov %rax,(%rsp)")
    block(scope,s+0x107,f"call {min(spawn):x}")
    check_spawn(image,spawn,shim,worker,memcpy,direct=direct)
    # The address captured at run's +0xe9 is the same locked slot in the
    # worker closure (+8), the cutoff sample and the post-join take.
    ready = routine(image,role+"12cutoff_ready")
    take = routine(image,role+"11take_joined")
    check_slot(ready,take)
    for offset,suffix in ((0x456,"18handle_alloc_error"),(0x46d,"9panic_fmt")):
        assert image.names[indirect_target(image,scope[s+offset])].endswith(suffix)
    noreturn = (0x456,0x46d)
    saved_argument(scope,"r13",0xe6,0x19e,noreturn)
    saved_argument(scope,"r13",0xe6,0x484,noreturn)
    assert image.names[int(scope[s+0x185][1].split()[1],16)].endswith("5Armed4wait")
    block(scope,s+0x18a,f"""mov %rax,%r12
test %rax,%rax
jne {s+0x2cf:x}
lea 0x80(%rsp),%rdi
mov %r13,%rsi
call {min(ready):x}
cmpb $0x1,0x80(%rsp)
jne {s+0x1cb:x}
mov 0x88(%rsp),%r12
jmp {s+0x2cf:x}""")
    block(scope,s+0x1cb,"movzbl 0x81(%rsp),%r15d")
    saved_argument(scope,"r15",0x1cb,0x245,noreturn)
    block(scope,s+0x23a,f"""cmp %rax,0x8(%r14)
jbe {s+0x2b5:x}
mov (%r14),%rcx
mov $0x2,%al
lock cmpxchg %r15b,(%rcx)
jne {s+0x2b5:x}""")
    join = int(scope[s+0x273][1].split()[1],16)
    assert "JoinInner" in image.names[join] and "4join" in image.names[join]
    block(scope,s+0x273,f"""call {join:x}
mov 0x48(%rsp),%r14
mov 0x50(%rsp),%r12
test %r14,%r14
je {s+0x3db:x}""")
    block(scope,s+0x3db,f"""test %r12,%r12
jne {s+0x305:x}
mov 0x38(%rsp),%rax
mov %rax,0x90(%rsp)
movups 0x28(%rsp),%xmm0
movaps %xmm0,0x80(%rsp)
lea 0x48(%rsp),%rdi
lea 0x80(%rsp),%rsi
call {join:x}
mov 0x48(%rsp),%r14
mov 0x50(%rsp),%r12
test %r14,%r14
je {s+0x473:x}""")
    saved_argument(scope,"r15",0x1cb,0x487,noreturn)
    block(scope,s+0x473,f"""test %r12,%r12
jne {s+0x33b:x}
lea 0x80(%rsp),%rdi
mov %r13,%rsi
call {min(take):x}
mov 0x80(%rsp),%r14
mov 0x88(%rsp),%r12
cmp $0xffffffffffffffff,%r14
je {s+0x33b:x}
movups 0x90(%rsp),%xmm0
movaps %xmm0,0x60(%rsp)
mov 0xa0(%rsp),%r13""")
    for before,after in ((0x185,0x18a),(0x190,0x196),(0x1ae,0x1cb),(0x1ec,0x1f2),
                         (0x23e,0x240),(0x24a,0x24c),(0x273,0x278),(0x285,0x3db),
                         (0x3de,0x3e4),(0x40b,0x410),(0x41d,0x473),(0x476,0x47c)):
        dominates(scope,s+0x487,(s+before,s+after),tuple(s+n for n in noreturn))
    block(scope,s+0x33b,"mov $0xffffffffffffffff,%r14\nxor %r15d,%r15d")
    block(scope,s+0x38a,"""mov 0x40(%rsp),%rcx
and $0xffffffffffffff00,%rcx
or %rcx,%r15
mov 0x78(%rsp),%rbx
mov %r14,(%rbx)
mov %r12,0x8(%rbx)
movaps 0x60(%rsp),%xmm0
movups %xmm0,0x10(%rbx)
mov %r13,0x20(%rbx)
mov %r15,0x28(%rbx)""")


def check_slot(ready,take):
    for body, lock_slow in ((ready,0xac),(take,0x124)):
        b = min(body)
        block(body,b+0xb,f"""mov %rsi,%r14
mov %rdi,%rbx
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%rsi)
jne {b+lock_slow:x}""")
    b = min(ready)
    block(ready,b+0x86,f"""xor %ebp,%ebp
cmpq $0xffffffffffffffff,0x8(%r14)
je {b+0x130:x}
movzbl 0x30(%r14),%eax
mov %al,0x1(%rbx)
movb $0x0,(%rbx)""")
    block(ready,b+0x130,"xor %eax,%eax\nmov %al,0x1(%rbx)\nmovb $0x0,(%rbx)")
    b = min(take)
    block(take,b+0x98,f"""mov 0x8(%r14),%r12
movq $0xffffffffffffffff,0x8(%r14)
lea 0x8(%rbx),%r15
cmp $0xffffffffffffffff,%r12
je {b+0xcb:x}
movups 0x10(%r14),%xmm0
movups 0x20(%r14),%xmm1
movups %xmm1,0x10(%r15)
movups %xmm0,(%r15)
mov %r12,(%rbx)""")


def check_receipt(image,body,cover,construct,*,common_refusal=False):
    b = min(body)
    load,call,storage = (0x65b,0x6d8,0x20) if cover else (0x1a6,0x24d,0x50)
    if common_refusal:
        load,call,storage = (0x50,0x6f4,0x60) if cover else (0x1a5,0x24d,0x50)
    end,op = body[b+load]
    disp, = re.fullmatch(r"mov (0x[0-9a-f]+)\(%rip\),%r13",op).groups()
    assert "12SecretBuffer3new" in image.names[image.slots[end+int(disp,16)]]
    if common_refusal and cover:
        saved_argument(body,"r13",load,0x678)
        end=b+0x678
    block(body,end,f"call *%r13\nadd $0xa,%rbx\nlea {storage:#x}(%rsp),%rdi\nmov %rbx,%rsi\ncall *%r13")
    assert "16read_and_deliver" in image.names[int(body[b+call][1].split()[1],16)]
    status,used,moved,result,fail = (0x78,0x80,0x1c0,0x1f0,0x760) if cover else (0x68,0x70,0xc0,0xd8,0x2d6)
    end = body[b+call][0]
    if common_refusal and cover:
        status,used,moved,result,fail = 0x98,0xa0,0x1e0,0x230,0x77f
    else:
        end = block(body,end,"add $0x20,%rsp")
    end = block(body,end,f"""cmpb $0x3,{status:#x}(%rsp)
jne {b+fail:x}
mov {used:#x}(%rsp),%rcx
movzbl {status+1:#x}(%rsp),%edx
mov {storage+16:#x}(%rsp),%rax
mov %rax,{moved+16:#x}(%rsp)
movups {storage:#x}(%rsp),%xmm0
movaps %xmm0,{moved:#x}(%rsp)
lea {result:#x}(%rsp),%rdi
lea {moved:#x}(%rsp),%rsi""")
    assert indirect_target(image,body[end]) == construct
    out,reg,offset,fail = ("(%rsp)","%rbx","",0x810) if cover else ("0x10(%rsp)","%r13","0x0",0x381)
    if common_refusal:
        out = "0x38(%rsp)" if cover else "0x8(%rsp)"
        if cover:
            fail = 0x831
    block(body,body[end][0],f"""cmpq $0xffffffffffffffff,{result:#x}(%rsp)
je {b+fail:x}
mov {result+32:#x}(%rsp),%rax
mov {out},{reg}
mov %rax,0x20({reg})
movups {result:#x}(%rsp),%xmm0
movups {result+16:#x}(%rsp),%xmm1
movups %xmm1,0x10({reg})
movups %xmm0,{offset}({reg})""")


def check_checkpoint_publication(image, *, allocation_free_withheld=False, common_refusal=False):
    from check_uniform_exchange_publication import check_checkpoint_publication as check_exchange
    from check_reply_output import check as check_reply
    from functools import partial
    check_exchange(image,capture=check_scope,receipt=partial(check_receipt,common_refusal=common_refusal))
    select = routine(image,"14uniform_decode13select_record")
    finish = routine(image,"14uniform_decode6finish")
    check_selection(image,select)
    if common_refusal:
        from check_common_refusal import check as check_common
        check_common(image,finish)
    else:
        check_finish(image,finish,allocation_free_withheld=allocation_free_withheld)
        from check_decode_writer import check as check_writer
        check_writer(image,finish,allocation_free_withheld=allocation_free_withheld)
        reject_mutation(finish,"and %bpl,%al","or %bpl,%al",lambda body: check_finish(image,body,allocation_free_withheld=allocation_free_withheld))
    check_return(image,finish)
    reject_mutation(select,"and $0x56,%sil","and $0x57,%sil",lambda body: check_selection(image,body))
    decoder_steps = check_reply(image.path)
    if common_refusal:
        from check_common_refusal import instruction_counts
        gate, refused = instruction_counts(image,finish,decoder_steps)
        print(f"Genuine decoder entry through release decision: {gate:,} instructions; through refusal return: {refused:,}", file=sys.stderr)
    return decoder_steps
