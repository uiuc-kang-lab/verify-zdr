"""Check the bounded service's guest-monotonic response gate in the linked ELF."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_reply import solve
from check_wipe import block
from compare_stack_wipe import relocations, symbols

SERVICE = "4e2a45d99ed88df8d1c1e082610453d738a535fa1befdb1c26a4ea5abd013183"


def writer_paths(code, sends, good, release, noreturn=()):
    # The boolean is a fresh successful release on this visit to a write.
    # Clear it after each physical write and at each new gate call.
    pending = [(min(code),False)]
    seen = set()
    reached = set()
    while pending:
        pc, permitted = pending.pop()
        if (pc,permitted) in seen:
            continue
        seen.add((pc,permitted))
        nxt,asm = code[pc]
        if pc in sends:
            if not permitted or asm != sends[pc]:
                raise ValueError("unguarded response write")
            reached.add(pc)
            permitted = False
        if asm == f"call {release:x}":
            permitted = False
        op,_,arg = asm.partition(" ")
        if op == "ret" or pc in noreturn:
            continue
        edges = [] if op == "jmp" else [nxt]
        if op.startswith("j"):
            edges.append(int(arg,16))
        pending.extend((dest,permitted or (pc,dest) in good) for dest in edges)
    if reached != set(sends):
        raise ValueError("unreachable response write")


def check(service,z3):
    if hashlib.sha256(service.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different gated service")
    names,slots=symbols(service),relocations(service)
    def code(pc,kind="t"):
        return instructions(service,names[pc],kind)
    def expect(pc,text):
        if text not in names[pc]:
            raise ValueError(f"different linked helper at {pc:x}")
    for addr,suffix in ((0x1c310,"7release"),(0x1c7d0,"5Write5write"),(0x1c4c0,"4Read4read"),
                        (0x80ca0,"5sleep"),(0x6f740,"7Instant3now"),(0x6f700,"22checked_duration_since"),
                        (0x1b640,"5serve"),(0x12f60,"7respond"),(0x1bee0,"11write_frame")):
        expect(addr,suffix)
    if any(slots[s]!=t for s,t in ((0x5c9df8,0x6f740),(0x5c9c30,0x6f700),
                                    (0x5c9900,0x6f6c0),(0x5c9328,0x1c780))):
        raise ValueError("different request clock/read bindings")
    expect(0x6f6c0,"11checked_add")
    expect(slots[0x5c95f8],"clock_gettime")
    block(code(0x6f740,"T"),0x6f740,"mov $0x1,%edi\njmp 709a0")
    block(code(0x709a0),0x709ad,"call *0x558c45(%rip)")
    read=code(0x1c4c0)
    block(read,0x1c4fb,"""mov 0x8(%rdi),%rbx
cmp %rbx,%rdx
cmovae %rbx,%rdx
mov %rax,%rdi
mov %rdx,%r15
call *0x5ace16(%rip)
test $0x1,%al
jne 1c543
cmp %rdx,%r15
jae 1c552""")
    block(read,0x1c552,"""sub %rdx,%rbx
jne 1c58f
mov %rdx,%r15
movl $0x3b9aca03,0x10(%r14)
call *0x5ad890(%rip)
mov %rax,(%rsp)
mov %edx,0x8(%rsp)
mov %rsp,%rdi
mov $0xb4,%esi
xor %edx,%edx
call *0x5ad380(%rip)
cmp $0xffffffff,%edx
je 1c5a0
mov %rax,%rbx
mov %edx,%eax
mov %r15,%rdx
jmp 1c594
mov $0x3b9aca00,%eax
mov %rbx,0x8(%r14)
mov %eax,0x10(%r14)""")
    wait=code(0x1c310)
    block(wait,0x1c310,"""mov 0x10(%rdi),%ecx
sub $0x3b9aca00,%ecx
mov $0x1,%eax
cmovae %ecx,%eax
cmp $0x2,%eax
je 1c3a3
cmp $0x1,%eax
jne 1c3a6""")
    block(wait,0x1c334,"""mov %rdi,%r14
lea 0x8(%rdi),%rbx
call *0x5adab7(%rip)
mov %rbx,%rdi
mov %rax,%rsi
call *0x5ad8e3(%rip)
cmp $0xffffffff,%edx
je 1c392
lea 0x64947(%rip),%r15
lea 0x533e0(%rip),%r12
lea 0x53399(%rip),%r13
jmp 1c389""")
    block(wait,0x1c370,"""mov %rax,%rdi
mov %edx,%esi
call *%r15
call *%r12
mov %rbx,%rdi
mov %rax,%rsi
call *%r13
cmp $0xffffffff,%edx
je 1c392
test %rax,%rax
jne 1c370
test %edx,%edx
jne 1c370
movl $0x3b9aca02,0x10(%r14)""")
    send=code(0x1bee0)
    block(send,0x1bf30,"lea 0x899(%rip),%r12\nlea 0x4ca2(%rip),%r13")
    for pc,dest in ((0x1bf5c,0x1bf80),(0x1bfcf,0x1bff0)):
        block(send,pc,f"mov %r15,%rdi\ncall 1c310\ntest %rax,%rax\nje {dest:x}")
    writer_paths(send, {0x1bf93:"call *%r12",0x1c002:"call *%r12"},
                 {(0x1bf67,0x1bf80),(0x1bfda,0x1bff0)},0x1c310)
    block(code(0x12f60),0x1301b,"call 1bee0")
    block(code(0x1b640),0x1b76c,"call 1c4c0")
    block(code(0x1b640),0x1ba57,"call 12f60")
    caller=code(0x165a0)
    block(caller,0x16ad7,"call 1c080\ncmp $0xff,%al\nje 16b0e")
    block(caller,0x16b0e,"lea 0xb0(%rsp),%rdi\nmov $0x43d,%esi\ncall 17990")
    allocation = code(0x17990)
    block(allocation,0x17994,"mov %rsi,%rbx\nmov %rdi,%r14")
    block(allocation,0x179ae,"""test %rax,%rax
je 179c6
mov %rbx,(%r14)
mov %rax,0x8(%r14)
mov %rbx,0x10(%r14)""")
    block(caller,0x16b79,"mov 0xc0(%rsp),%rbp")
    block(caller,0x16b81,"""mov %r13,0x4c8(%rsp)
mov %rbp,0x4d0(%rsp)
movl $0x3b9aca00,0x4d8(%rsp)""")
    block(caller,0x16c38,"""call 1b640
mov %eax,%ebp
cmpl $0x3b9aca00,0x4d8(%rsp)
je 16cdd
lea 0x4c8(%rsp),%rdi
call 1c310""")
    # Per coupled row, early stops before both targets cannot see a reply.
    # On-time rows whose target plus wake/transport offsets differ by <= jitter
    # can disagree only if the cut is inside the corresponding jitter window.
    solve(z3,"""(set-logic QF_LIA)
(declare-const a Int)(declare-const b Int)(declare-const ra Int)(declare-const rb Int)
(declare-const wa Int)(declare-const wb Int)(declare-const jitter Int)(declare-const cut Int)
(define-fun time ((target Int)(ready Int)(wake Int)) Int (+ (ite (> target ready) target ready) wake))
(define-fun x () Int (time a ra wa))(define-fun y () Int (time b rb wb))
(assert (and (<= 0 wa)(<= 0 wb)(<= 0 jitter)))
(check-sat)
(push)(assert (and (< cut a)(< cut b)(or (<= x cut)(<= y cut))))(check-sat)(pop)
(assert (and (<= ra a)(<= rb b)(<= (- jitter) (- (+ a wa) (+ b wb)) jitter)
  (distinct (<= x cut)(<= y cut))
  (or (< cut (- (+ a wa) jitter))(>= cut (+ (+ a wa) jitter)))))
(check-sat)""",["sat","unsat","unsat"])
    print("1085-byte request, 180-second guest target, gated header/body writes and finish checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
