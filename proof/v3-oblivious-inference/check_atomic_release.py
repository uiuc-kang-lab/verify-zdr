"""Audit the single CAS publisher and consuming exchange in each linked client role."""
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block


def check(image):
    def routine(*markers):
        (entry,name), = ((pc,n) for pc,n in image.names.items() if all(m in n for m in markers))
        return entry, instructions(image.path,name,"t")

    p, publisher = routine("client_checkpoint","Dispatcher5latch")
    block(publisher,p+7,f"cmp $0x1,%sil\njbe {p+0x2b:x}")
    block(publisher,p+0x2b,"mov %rdi,%r14\nmov %esi,%ebx")
    block(publisher,p+0x37,"mov %rsp,%rsi\nmov $0x1,%edi")
    assert image.names[indirect_target(image,publisher[p+0x3f])] in ("clock_gettime","__clock_gettime")
    block(publisher,p+0x45,f"test %eax,%eax\nje {p+0x78:x}")
    block(publisher,p+0x78,f"""imul $0x3b9aca00,(%rsp),%rax
add 0x8(%rsp),%rax
cmp %rax,(%r14)
jbe {p+0xd:x}
mov $0x2,%al
lock cmpxchg %bl,0x8(%r14)
jne {p+0xd:x}""")
    tail, asm = publisher[p+0x25]
    assert asm.startswith("jmp *")
    assert "2io5error5Error3new" in image.names[indirect_target(image,(tail,asm.replace("jmp","call",1)))]
    for src,dst in ((0xb,0x2b),(0x47,0x78),(0x88,0x8a)):
        dominates(publisher,p+0x8c,(p+src,p+dst),noreturn=(p+0x25,))
    cover, body = routine("12nitro_client17client_checkpoint3run","NCNvB4_13cover_request0NCB1I_s_0EB4_")
    assert body[cover+0x61e][1] == f"call {p:x}"

    # LLVM inlines the genuine publisher into the scoped coordinator and
    # converts the record's Option discriminant directly to a boolean.
    g, genuine = routine("scoped5scopeNCINv","18genuine_checkpoint3run")
    block(genuine,g+0x387,"cmp $0xffffffffffffffff,%r12\nsetne %bl\nxorps %xmm0,%xmm0\nmovaps %xmm0,0x10(%rsp)\nlea 0x10(%rsp),%rsi\nmov $0x1,%edi")
    assert image.names[indirect_target(image,genuine[g+0x3a0])] in ("clock_gettime","__clock_gettime")
    block(genuine,g+0x3a6,f"test %eax,%eax\nmov 0x80(%rsp),%rcx\nje {g+0x3ec:x}")
    block(genuine,g+0x3ec,f"""imul $0x3b9aca00,0x10(%rsp),%rax
add 0x18(%rsp),%rax
cmp %rax,(%rcx)
jbe {g+0x46b:x}
mov $0x2,%al
lock cmpxchg %bl,0x8(%rcx)
jne {g+0x46b:x}""")
    for src,dst in ((0x38b,0x38e),(0x3b0,0x3ec),(0x3fd,0x3ff)):
        dominates(genuine,g+0x401,(g+src,g+dst))

    for role,wait,consume,send_at,reg in (
            ("genuine_checkpoint",0x18,0x29,0x49,"r15"),
            ("client_checkpoint",0x16,0x27,0x46,"r14")):
        d, callback = routine(role,"Dispatcher8dispatch")
        assert image.names[int(callback[d+wait][1].split()[1],16)].endswith("5Armed4wait")
        returned = callback[d+wait][0]
        branch = block(callback,returned,"mov %rax,%rbx\ntest %rax,%rax")
        assert callback[branch][1].startswith("jne ") and callback[branch][0]==d+consume
        check = block(callback,d+consume,f"mov $0x3,%al\nxchg %al,0x8(%{reg})\ncmp $0x2,%al")
        assert callback[check][1].startswith("jae ")
        copied=callback[check][0]
        end=block(callback,copied,"mov %al,0xb(%rsp)")
        if role=="genuine_checkpoint":
            end=block(callback,end,"mov (%r14),%edi")
        end=block(callback,end,"lea 0xb(%rsp),%rsi\nmov $0x1,%edx")
        if role=="client_checkpoint":
            end=block(callback,end,"mov %ebp,%edi")
        assert block(callback,end,"mov $0x4040,%ecx")==d+send_at
        assert image.names[indirect_target(image,callback[d+send_at])] in ("send","__send","__libc_send")
        dominates(callback,d+send_at,(branch,d+consume))
        dominates(callback,d+send_at,(check,copied))
        assert sum(s.startswith("xchg %al,") for _,s in callback.values())==1
