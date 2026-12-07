"""Check the wait, latch sample and single nonblocking send in each pinned callback."""
import argparse
import hashlib
from pathlib import Path
import re

from check_cache import instructions
from check_dispatch_send import check_send_abi
from check_wipe import block
from check_timed_poll import dominates
from compare_stack_wipe import symbols,relocations
from development_profiles import DISPATCH_REAL,DISPATCH_COVER


def inspect(binary,pin):
    if hashlib.sha256(binary.read_bytes()).hexdigest()!=pin:
        raise ValueError("different client binary")
    names=symbols(binary)
    main=instructions(binary,"12nitro_client4main","t")
    def unique_call(fragment):
        sites=[pc for pc,(_,asm) in main.items() if re.fullmatch(r"call [0-9a-f]+",asm)
               and fragment in names[int(asm.split()[1],16)]]
        pc,=sites
        return pc
    auth=unique_call("8protocol13connect_nitro")
    arm=unique_call("14RequestRelease20after_authentication")
    prepare=unique_call("12nitro_client15prepare_request")
    # Both pinned binaries return the authentication discriminant on stack.
    # Check the exact extraction and require its non-error edge before either
    # initializing the release clock or reading the application prompt.
    tag="0x28b" if pin==DISPATCH_REAL else "0x233"
    pc=main[auth][0]
    owned="0x168" if pin==DISPATCH_REAL else "0x110"
    for asm in (f"movzbl {tag}(%rsp),%ebp",f"mov {owned}(%rsp),%r12","cmp $0x2,%bpl"):
        if main[pc][1]!=asm:
            raise ValueError("different authentication tag check")
        pc=main[pc][0]
    branch,_,dest=main[pc][1].partition(" ")
    if branch!="jne":
        raise ValueError("different authentication success edge")
    for target in (arm,prepare):
        dominates(main,target,(auth,main[auth][0]))
        dominates(main,target,(pc,int(dest,16)))
    dominates(main,prepare,(arm,main[arm][0]))
    start,=(addr for addr,sym in names.items() if sym.endswith("Dispatcher8dispatch"))
    slots=relocations(binary)
    edges=dispatcher_edges(binary,names,slots,start)
    check_sample_copy(binary,names,slots,start)
    if pin==DISPATCH_COVER:
        from check_ticket_write import check
        check(binary,names,slots)
    return edges


def dispatcher_edges(binary,names,slots,start):
    code=instructions(binary,names[start],"t")
    edges=[]
    sends=[]
    for pc,(end,asm) in code.items():
        op,_,args=asm.partition(" ")
        if op=="call":
            if args.startswith("*"):
                m=re.fullmatch(r"\*(-?0x[0-9a-f]+)\(%rip\)",args)
                if not m: raise ValueError("unknown indirect callback edge")
                callee=names[slots[end+int(m[1],16)]]
            else:
                callee=names[int(args,16)]
            if callee in ("send","__send","__libc_send"):
                sends.append(pc)
            edges.append((pc-start,callee))
        elif op.startswith("j"):
            edges.append((pc-start,op,int(args,16)-start))
    send,=sends
    def require(offset,asm):
        if code[start+offset][1]!=asm:
            raise ValueError(f"different dispatcher instruction at {offset:#x}")
    for offset,asm in ((0x32,"lock cmpxchg %ecx,0x8(%rbx)"),(0x8f,"cmpb $0x0,0xd(%rbx)"),
                       (0x95,"movzbl 0xe(%rbx),%eax"),(0x99,"mov %al,0x3(%rsp)"),
                       (0xac,"xchg %eax,0x8(%rbx)"),(0xbb,"lea 0x3(%rsp),%rsi"),
                       (0xc0,"mov $0x1,%edx"),(0xc5,"mov $0x4040,%ecx")):
        require(offset,asm)
    if send!=start+0xca or not any(e[0]==0x1a and e[1].endswith("5Armed4wait") for e in edges):
        raise ValueError("different public wait or sender")
    for a,b in ((0x25,0x2b),(0x37,0x39),(0xac,0xaf)):
        dominates(code,send,(start+a,start+b))
    # The panic-state slow path has a second copy of the Option discriminant
    # check. Both paths load the latched byte into the same outgoing stack slot.
    require(0x1ad,"cmpb $0x0,0xd(%rbx)")
    require(0x1b3,"movzbl 0xe(%rbx),%eax")
    require(0x1b7,"mov %al,0x3(%rsp)")
    def reaches_send(first,blocked):
        pending=[first]
        seen=set()
        while pending:
            pc=pending.pop()
            if pc==send: return True
            if pc in seen or pc in blocked: continue
            seen.add(pc)
            nxt,asm=code[pc]
            op,_,args=asm.partition(" ")
            if op in ("ret","ud2"): continue
            if op.startswith("j"): pending.append(int(args,16))
            if op!="jmp": pending.append(nxt)
        return False
    if reaches_send(start,{start+0x95,start+0x1b3}) or reaches_send(code[send][0],set()):
        raise ValueError("unguarded or repeated public send")
    return edges


def check_sample_copy(binary,names,slots,start):
    code=instructions(binary,names[start],"t")
    send=start+0xca
    end, call=code[send]
    send_target=slots[end+int(call.split("*")[1].split("(")[0],16)]
    check_send_abi(binary,send_target)
    block(code,start+0xb,"mov %rdx,%r15\nmov %rdi,%rbx")
    dominates(code,send,(start+0xb,start+0xe))
    for guard, sample, empty in ((0x93,0x95,0xe0),(0x1b1,0x1b3,0x1db)):
        block(code,start+guard,f"je {start+empty:x}")
        dominates(code,start+sample,(start+guard,start+sample))
    # Check the entire continuation after either latch load, including
    # branches around poisoning and the contended mutex wake. Each block
    # either falls through or names the next checked block explicitly.
    def at(offset, lines):
        return block(code,start+offset,lines)-start
    def target_call(offset, continuation, suffix):
        end, asm = code[start+offset]
        match = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",asm)
        if end!=start+continuation or not match or not names[slots[end+int(match[1],16)]].endswith(suffix):
            raise ValueError("different helper on the notification byte path")
        return slots[end+int(match[1],16)]
    checks = (
        (0x95,0xaa,f"movzbl 0xe(%rbx),%eax\nmov %al,0x3(%rsp)\nmov 0x0(%r13),%rax\ntest %r12,%rax\njne {start+0x203:x}"),
        (0x1b3,0x1c9,f"movzbl 0xe(%rbx),%eax\nmov %al,0x3(%rsp)\ntest %bpl,%bpl\njne {start+0x9d:x}\njmp {start+0xaa:x}"),
        (0xaa,0xca,f"xor %eax,%eax\nxchg %eax,0x8(%rbx)\ncmp $0x2,%eax\nje {start+0x1c9:x}\nmov (%r15),%edi\nlea 0x3(%rsp),%rsi\nmov $0x1,%edx\nmov $0x4040,%ecx"),
        (0x1c9,0x1d0,"add $0x8,%rbx\nmov %rbx,%rdi"),
        (0x1d6,0x1db,f"jmp {start+0xb8:x}"),
        (0x209,0x21a,f"test %al,%al\njne {start+0xaa:x}\nmovb $0x1,0xc(%rbx)\njmp {start+0xaa:x}"),
    )
    for offset, end, lines in checks:
        if at(offset,lines)!=end:
            raise ValueError("different notification copy path")
    panic = target_call(0x203,0x209,"panic_count17is_zero_slow_path")
    block(instructions(binary,names[panic],"T"),panic,
          "push %rbp\nmov %rsp,%rbp\ndata16 data16 data16 mov %fs:0x0,%rax\n"
          "cmpq $0x0,-0x58(%rax)\nsete %al\npop %rbp\nret")
    wake = target_call(0x1d0,0x1d6,"5Mutex4wake")
    body = instructions(binary,names[wake],"T")
    tail = block(body,wake,"mov %rdi,%rsi\nmov $0xca,%edi\nmov $0x81,%edx\nmov $0x1,%ecx\nxor %eax,%eax")
    end, asm = body[tail]
    jump = re.fullmatch(r"jmp \*(-?0x[0-9a-f]+)\(%rip\)",asm)
    if not jump or names[slots[end+int(jump[1],16)]]!="syscall":
        raise ValueError("different mutex wake syscall wrapper")
    syscall = slots[end+int(jump[1],16)]
    block(instructions(binary," syscall","T"),syscall,
          f"mov %rdi,%rax\nmov %rsi,%rdi\nmov %rdx,%rsi\nmov %rcx,%rdx\nmov %r8,%r10\n"
          f"mov %r9,%r8\nmov 0x8(%rsp),%r9\nsyscall\ncmp $0xfffffffffffff001,%rax\n"
          f"jae {syscall+0x22:x}\nret\nmov $0xffffffffffffffc8,%rcx\nneg %eax\n"
          "mov %eax,%fs:(%rcx)\nor $0xffffffffffffffff,%rax\nret")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("real",type=Path)
    cli.add_argument("cover",type=Path)
    args=cli.parse_args()
    left=inspect(args.real,DISPATCH_REAL)
    right=inspect(args.cover,DISPATCH_COVER)
    if left!=right:
        raise ValueError("different local branches or resolved callees in the two dispatchers")
    print("verified authentication before request preparation and the latch copy through both libc sendto paths in each dispatcher")
