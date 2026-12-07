"""Check the timed client's response read, receipt write and private delivery gate."""
import argparse
import hashlib
from pathlib import Path

from check_attention import VOLATILE
from check_attention_bounds import guards
from check_cache import instructions
from check_client_reply import solve
from check_sqrt import output
from check_receipt_read import error_tags
from check_request_release import check as release
from check_token import Lift, bv
from check_wipe import block
from compare_stack_wipe import relocations, symbols
from development_profiles import TIMED_REQUEST_CLIENT


def transfer(code,z3,length,loop,call,retry,end,failure,cursor,inputs,adapter_calls,base_offset=0):
    """Induct on the prefix at a read/write call, across arbitrary short returns."""
    m = Lift()
    offset,amount,tag,base,stream = (m.var(x) for x in ("offset","amount","tag","base","stream"))
    size = bv(length,64)
    left = f"(bvsub {size} {offset})"
    after = f"(bvadd {offset} {amount})"
    m.lines.extend([f"(assert (bvult offset {size}))", f"(assert (bvule amount {left}))",
                    f"(assert (bvule tag {bv(2,64)}))"])
    def put(r,x): m.write(r,x,64)
    def expect(r,x): m.checks.append(f"(= {m.read(r,64)} {x})")
    put(cursor,offset)
    for r,x in inputs.items():
        put(r,{"stream":stream,"size":size,"base":base}[x])
    def run(a,b,conditions=None):
        guards(m,code,a,b,conditions or {},set())
    run(loop,call)
    expect("%rdi",stream)
    address = f"(bvadd {base} {offset})"
    expect("%rsi",f"(bvadd {address} {bv(base_offset,64)})")
    expect("%rdx",left)
    for r in VOLATILE: m.state.pop(r,None)
    put("%rax",tag)
    put("%rdx",amount)
    step = block(code,call,adapter_calls)
    branch = block(code,step,"test %rax,%rax")
    check_zero = block(code,branch,f"jne {retry:x}")
    zero_branch = block(code,check_zero,"test %rdx,%rdx")
    progress = block(code,zero_branch,f"je {failure:x}")
    run(step,progress,{branch:f"(distinct {tag} {bv(0,64)})",zero_branch:f"(= {amount} {bv(0,64)})"})
    expect(cursor,offset)
    terminal = block(code,retry,"cmp $0x1,%rax")
    check_cursor = block(code,terminal,f"jne {failure:x}")
    complete = code[check_cursor][0]
    if block(code,complete,f"jae {end:x}") != loop:
        raise ValueError("interruption does not retry the same operation")
    # Error-class payload words may be arbitrary. Neither branch that
    # handles an error is allowed to consume that word as a byte count.
    put("%rdx",m.var("error_payload"))
    run(retry,loop,{terminal:f"(distinct {tag} {bv(1,64)})",complete:"false"})
    expect(cursor,offset)
    put("%rdx",amount)
    compare = block(code,progress,f"add %rdx,{cursor}")
    back = code[compare][0]
    if block(code,back,f"jb {loop:x}") != end:
        raise ValueError("short transfer does not retry the same operation")
    run(progress,end,{back:f"(bvult {amount} {left})"})
    expect(cursor,after)
    m.checks.extend([f"(bvule {after} {size})",f"(= (= {after} {size}) (= {amount} {left}))"])
    solve(z3,"\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))",
                               "(check-sat)"]),["sat","unsat"])


def check(client,z3):
    if hashlib.sha256(client.read_bytes()).hexdigest() != TIMED_REQUEST_CLIENT:
        raise ValueError("different timed client")
    names,slots = symbols(client),relocations(client)
    def code_at(pc,part):
        if part not in names[pc]: raise ValueError("different linked routine")
        return instructions(client,names[pc],"t")
    read = code_at(0x5b6e40,"16read_and_deliver")
    writer = code_at(0x5b1650,"11write_frame")
    request = code_at(0x5af4c0,"8protocol7request")
    if ("10operations4open" not in names[0x5b0630] or "9drop_glue" not in names[0x5b71a0] or
            not names[slots[0x9d6ce0]].endswith("7effects4Hash6sha256") or
            not names[slots[0x9d6a88]].endswith("8protocol7io_step") or
            (slots[0x9d6a90],slots[0x9d6a80]) != (0x8725d0,0x872640)):
        raise ValueError("different socket, channel, digest or classification routine")
    # Pinned read/write adapters preserve buffer and length and unwrap the
    # same TcpStream fd. Send uses Linux MSG_NOSIGNAL.
    linked = output("nm","-n",client).splitlines()
    for addr,suffix,site,asm,slot,callee in (
            (0x8725d0,"Read4read",0x8725d7,"mov (%rdi),%edi\nxor %r14d,%r14d\nxor %ecx,%ecx\ncall *0x164cd4(%rip)",0x9d72b8,"recv"),
            (0x872640,"Write5write",0x872647,"mov (%rdi),%edi\nmov $0x4000,%ecx\ncall *0x164c6c(%rip)",0x9d72c0,"send")):
        symbol, = [s.split()[-1] for s in linked if s.startswith(f"{addr:016x} T ") and
                   "9TcpStream" in s and s.endswith(suffix)]
        sock = instructions(client,symbol,"T")
        block(sock,site,asm)
        if not any(s.split() == [f"{slots[slot]:016x}",kind,callee] for s in linked for kind in ("T","W")):
            raise ValueError("different libc stream operation")
        if callee == "recv":
            block(sock,0x8725e4,"cmp $0xffffffffffffffff,%rax\nje 8725ef\nmov %rax,%rbx\njmp 87261c")
            block(sock,0x872616,"mov $0x1,%r14d\nmov %r14,%rax\nmov %rbx,%rdx\npop %rbx\npop %r14\npop %rbp\nret")
            block(sock,0x87260e,"shl $0x20,%rbx\nor $0x2,%rbx")
        else:
            block(sock,0x872654,"mov %rax,%rbx\nmov %rax,%rdx\ncmp $0xffffffffffffffff,%rax\njne 872687")
            block(sock,0x87267f,"shl $0x20,%rdx\nor $0x2,%rdx\nxor %eax,%eax\ncmp $0xffffffffffffffff,%rbx\nsete %al\npop %rbx\npop %r14\npop %rbp\nret")
    # The OS error representation may vary. Every path from its tagged
    # dispatch returns retry or failure. A successful socket return passes
    # through unchanged as a byte count.
    step = instructions(client,names[slots[0x9d6a88]],"T")
    block(step,0x5bf610,"""mov %rsi,%rdx
cmp $0x1,%rdi
jne 5bf643
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d
lea -0x50d030(%rip),%rax
movslq (%rax,%r14,4),%rcx
add %rax,%rcx
jmp *%rcx""")
    block(step,0x5bf643,"xor %eax,%eax\nret")
    error_tags(client,step,step[0x5bf629][0]-0x50d030)
    block(read,0x5b6e51,"""mov %r9,%r15
mov %r8,%r13
mov %rcx,%rbp
mov %rdx,%r14
mov %rsi,%r12
mov %rdi,0x8(%rsp)""")
    block(read,0x5b6e9d,"""mov %r12,0x10(%rsp)
mov 0x130(%r12),%ecx
lea 0x22(%rcx),%rax
cmp %rax,%r13
jne 5b6ff1
mov %rcx,0x20(%rsp)
mov %r15,0x28(%rsp)
mov %r14,0x18(%rsp)
mov (%r14),%r15
xor %ebx,%ebx
mov 0x41fbbe(%rip),%r14
mov 0x41fbaf(%rip),%r12
jmp 5b6eef""")
    transfer(read,z3,50,0x5b6eef,0x5b6efc,0x5b6ee0,0x5b6f20,0x5b6ff3,"%rbx",
             {"%r15":"stream","%r13":"size","%rbp":"base"},
             "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
    block(read,0x5b6f20,"""mov 0x10(%rsp),%rsi
mov (%rsi),%rbx
add $0x8,%rsi
lea 0x50(%rsp),%r15
mov $0x128,%edx
mov %r15,%rdi
call *0x420c89(%rip)
mov %rbx,0x31(%rsp)
movb $0x1,0x30(%rsp)
sub $0x8,%rsp
lea 0x38(%rsp),%rsi
mov %r15,%rdi
mov 0x28(%rsp),%rdx
mov %rbp,%rcx
mov %r13,%r8
mov 0x30(%rsp),%r9
mov 0x1c8(%rsp),%r15
push %r15
mov 0x1c8(%rsp),%r12
push %r12
push 0x1c8(%rsp)
call 5b0630
add $0x20,%rsp
cmp $0x1,%rax
jne 5b6fdc
mov %rdx,%rbx
add $0xfffffffffffffffc,%r13
add $0x4,%rbp
lea 0x30(%rsp),%r14
mov %r14,%rdi
mov %rbp,%rsi
mov %r13,%rdx
call *0x41fd32(%rip)
mov $0x20,%edx
mov $0x20,%ecx
mov 0x18(%rsp),%rdi
mov %r14,%rsi
call 5b1650
cmp $0xff,%al
je 5b701d
test %r15,%r15
je 5b6fdc
mov %r12,%rdi
xor %esi,%esi
mov %r15,%rdx
call *0x420bf4(%rip)
lea 0x50(%rsp),%rdi
call 5b71a0
mov $0x2,%cl
mov 0x8(%rsp),%rax
mov %cl,(%rax)
jmp 5b700b
xor %ecx,%ecx
mov 0x8(%rsp),%rbx
mov %cl,(%rbx)
mov 0x10(%rsp),%rdi
add $0x8,%rdi
call 5b71a0
mov %rbx,%rax
add $0x178,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret
cmp $0x9,%r15
jbe 5b7044
movzbl 0x9(%r12),%ebp
lea 0x50(%rsp),%rdi
call 5b71a0
mov 0x8(%rsp),%rax
mov %bpl,0x1(%rax)
mov %rbx,0x8(%rax)
mov $0x3,%cl
jmp 5b6fed""")
    block(writer,0x5b165e,"""mov %rsi,0x10(%rsp)
lea -0x1(%rdx),%rax
cmp %rcx,%rax
setae %al
mov %rdx,%rcx
shr $0x20,%rcx
setne %cl
or %al,%cl
mov $0x4,%bpl
jne 5b173e
mov %rdx,%rbx
mov %ebx,%eax
bswap %eax
mov %eax,0xc(%rsp)
mov (%rdi),%r15
xor %r14d,%r14d
mov 0x4253e6(%rip),%r12
mov 0x4253e7(%rip),%r13
mov $0x3,%bpl
jmp 5b16c0""")
    block(writer,0x5b16f2,"test %rbx,%rbx\nje 5b173b\nxor %r14d,%r14d\njmp 5b170b")
    block(writer,0x5b173b,"mov $0xff,%bpl\nmov %ebp,%eax\nadd $0x18,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    write_calls = "call *%r12\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13"
    transfer(writer,z3,4,0x5b16c0,0x5b16d3,0x5b16b0,0x5b16f2,0x5b173e,"%r14",
             {"%r15":"stream","%rsp":"base"},write_calls,base_offset=12)
    transfer(writer,z3,32,0x5b170b,0x5b171d,0x5b1700,0x5b173b,0x5b173e,"%r14",
             {"%r15":"stream","0x10(%rsp)":"base","%rbx":"size"},write_calls)
    # Follow the argument, stream and cap slots from the application call.
    # The authenticated profile supplies q=1052, r=16. Sealing uses the
    # fixed 1061-byte record and the q+33 wire allocation.
    block(request,0x5af4d1,"""mov %rcx,0x10(%rsp)
mov %rdx,%rbp
mov %rsi,0x38(%rsp)
mov %rdi,0x28(%rsp)
lea 0x458(%rsp),%rdi
mov $0x130,%edx
mov %rbp,%rsi
call *0x4286cf(%rip)
mov 0x580(%rsp),%ebx
mov 0x584(%rsp),%eax
mov %rax,0x20(%rsp)""")
    block(request,0x5af5d7,"""lea 0x21(%rbx),%r12
sub $0x8,%rsp
lea -0x502547(%rip),%rsi
mov $0x425,%r8d
mov %r14,%rdi
mov %ebx,%edx
mov %r13,%rcx
mov %r15,%r9
push %r12
mov 0x18(%rsp),%r14
push %r14
push 0x30(%rsp)
call 5b0800
add $0x20,%rsp
mov %eax,%ebp
mov %r13,%rdi
xor %esi,%esi
lea 0x9(%rbx),%rdx
call *0x4285b2(%rip)
test %bpl,%bpl
je 5af932""")
    if "10operations4send" not in names[0x5b0800]:
        raise ValueError("different channel sender")
    block(request,0x5af6a4,"""mov 0x38(%rsp),%rbp
mov %rbp,0x48(%rsp)
mov $0x4,%al
cmp $0xffffffe2,%ebx
ja 5afb8b
add $0x1d,%rbx
mov 0x8(%rsp),%r12
add $0x4,%r12
mov %ebx,%eax
bswap %eax
mov %eax,0x1f8(%rsp)
xor %r14d,%r14d
mov 0x4273ad(%rip),%r13
jmp 5af6f0""")
    transfer(request,z3,4,0x5af6f0,0x5af706,0x5af6e0,0x5af72c,0x5afb89,"%r14",
             {"%rbp":"stream","%rsp":"base"},
             "call *0x427374(%rip)\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13",base_offset=0x1f8)
    block(request,0x5af72c,"mov 0x48(%rsp),%r14\nxor %ebp,%ebp\njmp 5af78f")
    transfer(request,z3,1081,0x5af78f,0x5af79c,0x5af780,0x5af7c1,0x5afb89,"%rbp",
             {"%r14":"stream","%r12":"base","%rbx":"size"},
             "call *0x4272de(%rip)\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13")
    block(request,0x5afb89,"""mov $0x3,%al
movzbl %al,%edi
call *0x426f04(%rip)
mov 0x28(%rsp),%rcx
mov %rax,0x8(%rcx)
movq $0xffffffffffffffff,(%rcx)""")
    block(request,0x5af7c1,"mov 0x20(%rsp),%rbx\nlea 0x22(%rbx),%rbp")
    block(request,0x5af850,"""sub $0x8,%rsp
lea 0x88(%rsp),%rdi
lea 0x50(%rsp),%rdx
mov %r12,%rsi
mov %r14,0x28(%rsp)
mov %r14,%rcx
mov %rbp,0x38(%rsp)
mov %rbp,%r8
mov %r9,0x18(%rsp)
push %rbx
push %r13
mov %rax,0x50(%rsp)
push %rax
call 5b6e40
add $0x20,%rsp
cmpb $0x3,0x80(%rsp)
jne 5afdc5
movzbl 0x81(%rsp),%ebp
mov 0x88(%rsp),%r14""")
    block(request,0x5afdc5,"mov $0x4,%edi\ncall *0x426cc8(%rip)\nmov 0x28(%rsp),%rcx\nmov %rax,0x8(%rcx)\nmovq $0xffffffffffffffff,(%rcx)")
    print("1085 request bytes, 50 response bytes and 36 receipt bytes precede client delivery")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    release(args.client,args.z3)
    check(args.client,args.z3)
