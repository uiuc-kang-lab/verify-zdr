"""Check borrowed V3 record addresses in the inlined service handler."""
import argparse
import hashlib
from pathlib import Path
import re

from compare_response_decoder import Image
from check_response_release import SERVICE as PREVIOUS, writer_paths
from check_attention import VOLATILE
from check_cache import instructions
from check_client_reply import solve
from check_token import Lift, bv
from check_wipe import block
from compare_stack_wipe import relocations, symbols

SERVICE = "67de81796c5570b9034946a139d10813d06be334c1b352b12a6ebe0a4ddaf4c3"


def compare_clock_and_helpers(previous,path):
    old,new=Image(previous,PREVIOUS),Image(path,SERVICE)
    for entry in (0x19c00,0x19f40):
        name=new.names[entry]
        if old.instructions(name,"t") != new.instructions(name,"t"):
            raise ValueError("different release clock or last-read behavior")
    caller=instructions(path,new.names[0x150d0],"t")
    block(caller,0x158cc,"lea 0xc0(%rsp),%rdi\nmov $0x43d,%esi\ncall 15b60")
    block(caller,0x15937,"""mov 0xd0(%rsp),%r13
mov %r12,0x60(%rsp)
mov %r13,0x68(%rsp)
movl $0x3b9aca00,0x70(%rsp)
lea 0x60(%rsp),%rax""")
    block(caller,0x159ed,"""call 11b90
mov %eax,%ebp
cmpl $0x3b9aca00,0x70(%rsp)
je 15a87
lea 0x60(%rsp),%rdi
call 19c00""")
    serve=instructions(path,new.names[0x11b90],"t")
    block(serve,0x11cc1,"call 19f40")
    block(serve,0x126c5,"call 19810")
    send=instructions(path,new.names[0x19810],"t")
    sends={}
    for gate,ok,write in ((0x198c3,0x198e0,0x198f4),(0x19942,0x19960,0x1996e)):
        block(send,gate,f"call 19c00\ntest %rax,%rax\nje {ok:x}")
        nxt,asm=send[write]
        disp,=re.findall(r"^call \*(-?0x[0-9a-f]+)\(%rip\)$",asm)
        if not new.names[new.slots[nxt+int(disp,16)]].endswith("5Write5write"):
            raise ValueError("different response stream writer")
        sends[write]=asm
    block(send,0x19a59,"call *0x5b0b31(%rip)")
    if not new.names[new.slots[0x5ca590]].endswith("16slice_index_fail"):
        raise ValueError("different panic edge")
    writer_paths(send,sends,{(0x198cb,0x198e0),(0x1994a,0x19960)},0x19c00,(0x19a59,))
    # Only bodies for which every instruction and reference still match.
    sites=0
    for suffix in ("15from_bf16_bytes","12native_float3exp","11v3_div_bits","17decoder_attention3run",
                   "4sqrt5sqrtf","14workspace_plan","7decoder6matvec","9embedding4scan","4Drop4drop"):
        name,=(n for n in old.functions if n.endswith(suffix))
        before,after=old.instructions(name),new.instructions(name)
        if before!=after:
            raise ValueError("different kernel "+suffix)
        sites+=len(before)
    for name,size in (("memcpy",50),("memset",196)):
        if old.primitive(name,size)!=new.primitive(name,size):
            raise ValueError("different linked memory routine")
    print(f"Gate clock/read loops, guarded frame writes and {sites} inference instruction sites matched")


def wire_routes(path):
    # Each conditional branch before the ordinary RET is a public length,
    # index, or loop check. Track the last flag setter at adjacent checks.
    decode=instructions(path,"14decode_request","T")
    start = min(decode)
    counts = []
    block(decode,start+0x8e,"""lea -0x5(%rsi),%r14
shr $0x2,%r14
lea -0x6(%rsi),%r15
shr $0x2,%r15
lea -0x7(%rsi),%r12
shr $0x2,%r12
mov %rsi,0x10(%rsp)
lea -0x8(%rsi),%r13
shr $0x2,%r13""")
    block(decode,start+0x61,"xor %r10d,%r10d")
    block(decode,start+0x128,f"""mov %r8d,(%rdx,%r10,4)
inc %r10
add $0x4,%rcx
cmp $0x105,%r10
jne {start+0xc0:x}""")
    block(decode,start+0xe4,"mov 0x8(%rdi,%r10,4),%r11d")
    for code,length,length_reg,last in ((decode,1052,"%rsi",start+0x16e),
                          (instructions(path,"12encode_reply","T"),16,"%rcx",None)):
        if last is None:
            last=min(pc for pc,(_,asm) in code.items() if asm=="ret")
        steps=0
        cuts=0
        flags=None
        writes=[]
        for pc,(nxt,asm) in code.items():
            if pc>last: break
            steps += 261 if code is decode and start+0xc0 <= pc <= start+0x13a else 1
            op,_,args=asm.partition(" ")
            if op in ("cmp","test") and args.endswith(","+length_reg):
                first=args.split(",")[0]
                a=length
                if first.startswith("$"): b=int(first[1:],0)
                elif op=="test" and first==length_reg: b=0
                else: raise ValueError("unexpected length check")
                flags=(a,b)
            elif op=="cmp" and args in ("%r10,%r14","%r10,%r15","%r10,%r12","%r10,%r13"):
                if code is not decode or any((length-i)//4<261 for i in (5,6,7,8)):
                    raise ValueError("invalid loop guard")
                flags=(261,260)  # every left operand exceeds every reached index
            elif op=="cmp" and args=="$0x105,%r10" and pc==start+0x133:
                flags="loop"
            elif op.startswith("j"):
                cuts+=1
                if flags=="loop" and asm==f"jne {start+0xc0:x}": continue
                if not isinstance(flags,tuple) or int(args,16)<=last:
                    raise ValueError("unexpected borrowed-wire control flow")
                a,b=flags
                if {"je":a==b,"jb":a<b,"jbe":a<=b}[op]:
                    raise ValueError("reachable bounds failure")
            elif op not in ("mov","lea","push","pop","nop","ret"):
                flags=None
            if code is not decode and "(%rdx)" in args:
                dest=args.split(",")[-1]
                match=re.fullmatch(r"(0x[0-9a-f]+)?\(%rdx\)",dest)
                if not match or op not in ("mov","movb") or not (
                        op=="movb" or re.match(r"%(?:[abcd][lh]|[sd]il),",args)):
                    raise ValueError("unexpected encoded output access")
                writes.append(int(match[1] or "0",16))
        if code is not decode and writes!=list(range(16)):
            raise ValueError("incorrect reply byte stores")
        counts.append(steps)
        print(f"{length}-byte routine: {cuts} public branch sites, {steps} instructions through ordinary return")
    return tuple(counts)


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different borrowed-record service")
    names, slots = symbols(path), relocations(path)
    code = instructions(path,names[0x11b90],"t")
    block(code,min(code),"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x7f8,%rsp""")
    # Request and response are the two slice arguments on the caller's stack.
    # Query exactly the valid-width handler arm selected by the emitted guards.
    block(code,0x1248e,"""cmp $0x9,%rbx
jb 126e3
cmp %r12,%rbx
ja 126e3
lea -0xa(%r15),%rdx
mov 0x848(%rsp),%rax
lea 0xa(%rax),%rdi
cmp $0x10,%rdx
mov %rbp,0x8(%rsp)
jne 125d5
cmp $0x425,%rbx
jne 125d5""")
    m = Lift()
    def bind(k,name):
        m.write(k,m.var(name),64)
    for k,name in (("0x838(%rsp)","request"),("0x848(%rsp)","response"),
                   ("0x840(%rsp)","request_capacity"),("%rsp","stack"),("0x58(%rsp)","producer")):
        bind(k,name)
    def plus(name,n):
        return f"(bvadd {name} {bv(n,64)})"
    def expect(k,val):
        m.checks.append(f"(= {m.read(k,64)} {val})")
    def call(pc,suffix):
        nxt,asm=code[pc]
        disp,=re.findall(r"^call \*(-?0x[0-9a-f]+)\(%rip\)$",asm)
        if not names[slots[nxt+int(disp,16)]].endswith(suffix):
            raise ValueError("wrong helper at "+hex(pc))
        for reg in VOLATILE:
            m.state.pop(reg,None)
        return nxt
    m.block(code,0x124a5,0x124b1)
    start=0x124cd
    m.block(code,start,0x12515)
    for reg,val in (("%rdi",plus("stack",0x190)),("%rsi",bv(0,64)),("%rdx",bv(1044,64))):
        expect(reg,val)
    m.block(code,call(0x12515,"memset"),0x12527)
    expect("%rdi",plus("request",9))
    expect("%rsi",bv(1052,64))
    expect("%rdx",plus("stack",0x190))
    nxt=call(0x12527,"14decode_request")
    bind("%rax","used")
    m.block(code,nxt,0x1255c)
    expect("%rdi",plus("stack",0x5a8))
    expect("%rsi","producer")
    expect("%rdx",plus("stack",0x190))
    expect("%rcx","used")
    m.block(code,call(0x1255c,"8generate"),0x12571)
    expect("%rdi",plus("stack",0x190))
    expect("%rsi",bv(0,64))
    expect("%rdx",bv(1044,64))
    nxt=call(0x12571,"memset")
    block(code,nxt,"""mov 0x48(%rsp),%rax
mov (%rax),%eax
mov %eax,0x28(%rsp)
movl $0x2000,0x2c(%rsp)
lea 0x28(%rsp),%rdi
mov $0x1,%esi
xor %edx,%edx""")
    nxt=call(0x12596,"poll")
    next_args=block(code,nxt,"""test %eax,%eax
setns %al
movzwl 0x2e(%rsp),%ecx
test $0x2038,%ecx
sete %cl
and 0x7(%rsp),%cl
and %al,%cl
movzbl %cl,%esi""")
    m.block(code,next_args,0x125ca)
    expect("%rdi",plus("stack",0x5a8))
    expect("%rdx",plus("response",10))
    expect("%rcx",bv(16,64))
    block(code,call(0x125ca,"12encode_reply"),"xor %r9d,%r9d\njmp 125f6")
    solve(z3,"\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))",
                               "(check-sat)"]),["sat","unsat"])
    print("Direct 1052-byte request and 16-byte reply; both 1044-byte ID-array wipes checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    compare_clock_and_helpers(args.previous,args.service)
    check(args.service,args.z3)
    wire_routes(args.service)
