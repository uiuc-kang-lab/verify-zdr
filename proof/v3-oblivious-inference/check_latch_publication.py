"""Bind the publisher clock check and callback mutex probe in both enrolled roles."""
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block


def check(image):
    for role, clock, convert, reject, unlock, wait, probe, send in (
        ("genuine_checkpoint", 0xec, 0x128, 0x94, 0x15c, 0x19, 0x31, 0xc8),
        ("client_checkpoint", 0x125, 0x181, 0x95, 0x16a, 0x1a, 0x32, 0xca),
    ):
        def code(method):
            (entry,name), = ((a,n) for a,n in image.names.items()
                             if role in n and n.endswith("10Dispatcher"+method))
            return entry, instructions(image.path,name,"t")

        p, publisher = code("5latch")
        block(publisher,p+0xe,"mov %rdi,%rbx\nmov $0x1,%ecx\nxor %eax,%eax\nlock cmpxchg %ecx,0x8(%rdi)")
        block(publisher,p+clock-8,"mov %rsp,%rsi\nmov $0x1,%edi")
        assert image.names[indirect_target(image,publisher[p+clock])] in ("clock_gettime","__clock_gettime")
        clock_return = publisher[p+clock][0]
        block(publisher,clock_return,f"test %eax,%eax\nje {p+convert:x}")
        branch = block(publisher,p+convert,"imul $0x3b9aca00,(%rsp),%rax\nadd 0x8(%rsp),%rax\ncmp %rax,(%rbx)")
        store = block(publisher,branch,f"jbe {p+reject:x}")
        value = block(publisher,store,"movb $0x1,0xd(%rbx)")
        block(publisher,value,"mov %r13b,0xe(%rbx)")
        dominates(publisher,value,(p+clock,clock_return))
        dominates(publisher,value,(branch,store))
        dominates(publisher,value,(publisher[clock_return][0],p+convert))
        block(publisher,p+unlock,"xchg %ecx,0x8(%rbx)")

        d, callback = code("8dispatch")
        wait_call = callback[d+wait][1]
        assert image.names[int(wait_call.split()[1],16)].endswith("5Armed4wait")
        after = block(callback,d+probe,"lock cmpxchg %ecx,0x8(%rbx)")
        assert callback[after][1].startswith("jne ")
        send_pc = d+send
        assert image.names[indirect_target(image,callback[send_pc])] in ("send","__send","__libc_send")
        dominates(callback,send_pc,(d+wait,callback[d+wait][0]))
        dominates(callback,send_pc,(after,callback[after][0]))
        assert sum(asm.startswith("lock cmpxchg") for _,asm in callback.values()) == 1
