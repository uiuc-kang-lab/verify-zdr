"""Follow the enrolled producer pointer from the platform stack to the BF16 worker."""
import struct

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_supervised_capture import check_pthread_adapter
from check_timed_poll import dominates
from check_wipe import block


def producer_argument(start):
    block(start,0x22676,"lea 0x350(%rsp),%r9\nmov $0x1,%ecx\ncall 22aa0")


def check(image):
    def body(pc):
        return instructions(image.path,image.names[pc],"t")

    def linked(code,pc,expected):
        name=image.names[indirect_target(image,code[pc])]
        if name!=expected and not (expected.startswith("_") and name.endswith(expected[1:])):
            raise ValueError(f"unexpected target {name} at {pc:x}")
        return code[pc][1]

    platform=max(pc for pc in image.names if pc<=0x22676)
    assert "13LinuxPlatform" in image.names[platform]
    start=body(platform)
    # At an ordinary SysV call, RSP is 16-byte aligned. This LEA is
    # adjacent to the call and the intervening MOV cannot change RSP or R9.
    producer_argument(start)
    displaced=start.copy()
    displaced[0x22676]=(start[0x22676][0],"lea 0x358(%rsp),%r9")
    try:
        producer_argument(displaced)
    except ValueError as exc:
        assert "0x358" in str(exc)
    else:
        raise ValueError("accepted an eight-byte shift in producer placement")
    block(start,0x22616,"mov %rbx,0x113b8(%rsp)\nmovq $0x25180,0x113c0(%rsp)\nmov %r15,0x113c8(%rsp)\nmov %r14,0x350(%rsp)")
    assert (0x113b8-0x350,0x113c0-0x350,0x113c8-0x350)==(0x11068,0x11070,0x11078)
    serve=body(0x22aa0)
    block(serve,0x22ab1,"mov %r9,%r15")
    block(serve,0x22cf0,"mov %r15,0x28(%rsp)")
    block(serve,0x231f2,"mov 0x28(%rsp),%rdi\nmov %r14,%rsi\ncall 235d0")
    assert not any(op.endswith((",%r15",",%r15d",",%r15w",",%r15b")) for pc,(_,op) in
                   serve.items() if 0x22ab1<pc<0x22ca7 and not op.startswith("pop "))
    assert [op for _,op in serve.values() if op.endswith(",0x28(%rsp)")] == ["mov %r15,0x28(%rsp)"]
    # The protocol dispatch uses a bounded five-way jump table. Include all
    # arms when establishing that the store dominates the exchange call.
    assert block(serve,0x22f56,"cmp $0x4,%al\nja 22ff8\nlea 0x4b0(%rsp),%rdi\nmovzbl %al,%eax")==0x22f69
    block(serve,0x22f69,"lea 0xa3594(%rip),%rcx\nmovslq (%rcx,%rax,4),%rax\nadd %rcx,%rax\njmp *%rax")
    assert serve[0x22f69][0]+0xa3594==0xc6504
    table=0xc6504
    arms=[table+n for n in struct.unpack("<5i",image.data(".rodata",table,20))]
    dominates(serve,0x22cf0,(0x22ca7,0x22ceb),(0x22c11,),jump_tables={0x22f77:arms})
    for pc in (0x22ab1,0x22cf0,0x231f2):
        dominates(serve,0x231fa,(pc,serve[pc][0]),(0x22c11,),jump_tables={0x22f77:arms})

    exchange=body(0x235d0)
    block(exchange,0x235df,"mov %rdi,%r15")
    block(exchange,0x2361b,"mov %r15,0x1c0(%rsp)")
    block(exchange,0x23635,f"lea 0x48(%rsp),%rdi\nmov $0x170,%edx\nmov %r14,%rsi\n{linked(exchange,0x23642,'memcpy')}")
    block(exchange,0x2364f,"lea 0x28(%rsp),%rdi\ncall 1fde0")
    assert 0x48+0x170<=0x1c0 and 0x1c0-0x28==0x198
    scope=body(0x1fde0)
    block(scope,0x1fdf4,"mov %rdi,%r13")
    block(scope,0x1fe52,f"lea 0x8(%r13),%rsi\nlea 0x420(%rsp),%rdi\nmov $0x1a0,%edx\n{linked(scope,0x1fe63,'memcpy')}")
    assert 0x420+0x198-8==0x5b0
    block(scope,0x1fe93,"mov 0x5b0(%rsp),%rax\nmov %rax,0x70(%rsp)")
    block(scope,0x1fec7,"""sub $0x8,%rsp
lea 0x68(%rsp),%rax
lea 0x2f0(%rsp),%rdi
lea 0x198(%rsp),%rsi
xor %edx,%edx
xor %r8d,%r8d
mov %rbx,%r9
push %rax
call 133b0""")
    assert 0x70-(0x68-8)==0x10
    for procedure,call,definitions in (
        (exchange,0x23654,(0x235df,0x2361b,0x2364f)),
        (scope,0x1fee9,(0x1fdf4,0x1fe63,0x1fe93,0x1fe9b,0x1fecb,0x1fee8)),
    ):
        for pc in definitions:
            dominates(procedure,call,(pc,procedure[pc][0]))
    check_spawn_capture(image,body,linked,0x5c34ca,0x1fdb0,0x1fa40)
    worker=body(0x1fa40)
    block(worker,0x1fa51,"mov %rdi,%r15")
    block(worker,0x1faf2,"mov 0x10(%r15),%r12\nmov 0x11068(%r12),%rax")
    block(worker,0x1fb43,"mov %r12,%rsi")
    linked(worker,0x1fb54,"_9v3_decode8generate")
    return (0x350+0x68)%16


def check_spawn_capture(image,body,linked,vtable_displacement,hooks,worker_entry):
    spawn=body(0x133b0)
    block(spawn,0x133b0,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x88,%rsp")
    assert 6*8+0x88+8==0xc0
    block(spawn,0x1351e,"""mov 0xc0(%rsp),%rax
mov 0x20(%rax),%rcx
mov %rcx,0x60(%rsp)
movups (%rax),%xmm0
movups 0x10(%rax),%xmm1
movaps %xmm1,0x50(%rsp)
movaps %xmm0,0x40(%rsp)""")
    block(spawn,0x13585,"""mov %rax,%r14
mov 0x80(%rsp),%rax
mov %rax,0x40(%r14)
movaps 0x40(%rsp),%xmm0
movaps 0x50(%rsp),%xmm1
movaps 0x60(%rsp),%xmm2
movaps 0x70(%rsp),%xmm3
movups %xmm3,0x30(%r14)
movups %xmm2,0x20(%r14)
movups %xmm1,0x10(%r14)
movups %xmm0,(%r14)""")
    block(spawn,0x135f0,f"""mov %r13,(%rax)
mov %r14,0x8(%rax)
lea {vtable_displacement:#x}(%rip),%rcx
mov %rcx,0x10(%rax)
mov %r15,%rdi
mov %rax,%rsi
{linked(spawn,0x13608,'_3std3sys6thread4unixNtB5_6Thread3new')}""")
    assert image.slots[spawn[0x135f7][0]+vtable_displacement+24]==0x13e90
    for pc in (0x1351e,0x13532,0x13536,0x13599,0x135b2,0x135f3,0x135fe):
        dominates(spawn,0x13608,(pc,spawn[pc][0]))
    check_pthread_adapter(image.path,image.names,linked)
    trampoline=body(0x13e90)
    block(trampoline,0x13eae,"movups (%rdi),%xmm0\nmovups 0x10(%rdi),%xmm1\nmovaps %xmm0,0x20(%rsp)\nmovaps %xmm1,0x30(%rsp)")
    block(trampoline,0x13edc,f"call {hooks:x}\nlea 0x20(%rsp),%rdi\ncall {worker_entry:x}")
