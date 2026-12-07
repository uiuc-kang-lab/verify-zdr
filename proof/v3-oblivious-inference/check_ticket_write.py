"""Check the pinned cover coordinator's stdin duplication and first ticket write."""
import re

from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block


def check(binary, names, slots):
    (start, symbol), = ((a,n) for a,n in names.items()
                        if "6scoped5scope" in n and "17client_checkpoint3run" in n)
    body = instructions(binary,symbol,"t")

    def indirect(code, pc, pattern):
        end, asm = code[pc]
        match = re.fullmatch(pattern,asm)
        if not match:
            raise ValueError("different local-ticket indirect call or load")
        return slots[end + int(match[1],16)]

    call = r"call \*(-?0x[0-9a-f]+)\(%rip\)"
    clone_pc = block(body,start+0x359,"movl $0x0,0x30(%rsp)\nlea 0x90(%rsp),%rdi\nlea 0x30(%rsp),%rsi")
    for pc in (start+0x359,start+0x361,start+0x369):
        dominates(body,clone_pc,(pc,body[pc][0]))
    clone = indirect(body,clone_pc,call)
    if not names[clone].endswith("10BorrowedFd18try_clone_to_owned"):
        raise ValueError("different ticket descriptor constructor")
    dup = instructions(binary,names[clone],"T")
    fcntl_pc = block(dup,clone,"""push %rbp
mov %rsp,%rbp
push %r14
push %rbx
mov %rdi,%rbx
mov (%rsi),%edi
xor %r14d,%r14d
mov $0x406,%esi
mov $0x3,%edx
xor %eax,%eax""")
    if names[indirect(dup,fcntl_pc,call)]!="__libc_fcntl64":
        raise ValueError("different ticket descriptor duplication")
    block(dup,dup[fcntl_pc][0],f"""cmp $0xffffffff,%eax
je {clone+0x2b:x}
mov %eax,0x4(%rbx)
jmp {clone+0x5c:x}""")
    block(dup,clone+0x5c,"mov %r14d,(%rbx)\nmov %rbx,%rax\npop %rbx\npop %r14\npop %rbp\nret")
    block(body,body[clone_pc][0],f"cmpl $0x1,0x90(%rsp)\njne {start+0x390:x}")
    write_pc = block(body,start+0x390,"""mov 0x94(%rsp),%eax
mov %eax,0xc(%rsp)
mov 0x10(%rsp),%r12
cmp $0xffffffffffffffff,%r12
setne %bl
setne 0x90(%rsp)
lea 0xc(%rsp),%rdi
lea 0x90(%rsp),%rsi
mov $0x1,%edx""")
    dominates(body,write_pc,(clone_pc,body[clone_pc][0]))
    dominates(body,write_pc,(start+0x37c,start+0x390))
    for pc in (start+0x390,start+0x397,start+0x3af,start+0x3b4,start+0x3bc):
        dominates(body,write_pc,(pc,body[pc][0]))
    write_all = int(body[write_pc][1].removeprefix("call "),16)
    if "Write9write_all" not in names[write_all]:
        raise ValueError("different ticket write routine")
    writer = instructions(binary,names[write_all],"t")
    load = block(writer,write_all,f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
test %rdx,%rdx
je {write_all+0xf7:x}
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%r15""")
    target = indirect(writer,load,r"mov (-?0x[0-9a-f]+)\(%rip\),%r13")
    if not names[target].endswith("5Write5write"):
        raise ValueError("different ticket write adapter")
    if not re.fullmatch(r"lea -?0x[0-9a-f]+\(%rip\),%r12",writer[writer[load][0]][1]):
        raise ValueError("different ticket write setup")
    block(writer,writer[writer[load][0]][0],f"jmp {write_all+0x69:x}")
    block(writer,write_all+0x69,"mov %r15,%rdi\nmov %r14,%rsi\nmov %rbx,%rdx\ncall *%r13")
    adapter = instructions(binary,names[target],"T")
    pc = block(adapter,target,"push %rbp\nmov %rsp,%rbp\npush %r14\npush %rbx\nmov (%rdi),%edi")
    if names[indirect(adapter,pc,call)]!="write":
        raise ValueError("different ticket write entry")
