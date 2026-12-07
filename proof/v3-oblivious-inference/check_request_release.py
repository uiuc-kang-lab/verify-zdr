"""Verify the absolute request release in the trusted Linux client."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_reply import parser, solve
from check_sqrt import output
from check_wipe import block
from compare_stack_wipe import relocations, symbols
from development_profiles import TIMED_REQUEST_CLIENT


def request_path(code):
    # Track the authenticated return, captured target, preparation return and
    # successful wait. Conditional jumps fork. Exits and error paths remain
    # in the graph. Calls have ordinary ABI fallthrough on return.
    edges = ((0x5b29bf,0x5b29f0), (0x5b2a4e,0x5b2a75),
             (0x5b2aa0,0x5b2aa5), (0x5b2abb,0x5b2af2),
             (0x5b2af5,0x5b2b3c), (0x5b2b7b,0x5b2b81),
             (0x5b2b9a,0x5b2b9c), (0x5b2beb,0x5b2c21),
             (0x5b2c30,0x5b2c36), (0x5b2c4f,0x5b2c55),
             (0x5b2c83,0x5b2c89), (0x5b2cbb,0x5b2d25),
             (0x5b2d33,0x5b2d39))
    pending = [(min(code),0)]
    seen = set()
    reached = set()
    while pending:
        pc,stage = pending.pop()
        if (pc,stage) in seen:
            continue
        seen.add((pc,stage))
        for site,required in ((0x5b2b72,5),(0x5b2d46,len(edges))):
            if pc == site:
                if stage != required:
                    raise ValueError(f"release at {site:x} bypassed a guard")
                reached.add(site)
        nxt,asm = code[pc]
        op,_,arg = asm.partition(" ")
        if op in ("ret","ud2","int3") or pc in (0x5b2aec,0x5b3098,0x5b30af,0x5b2d1f):
            continue
        successors = [] if op == "jmp" else [nxt]
        if op.startswith("j"):
            successors.append(int(arg,16))
        for dest in successors:
            pair = (pc,dest)
            if pair in edges and edges.index(pair) != stage:
                raise ValueError(f"out-of-order release edge {pair} at stage {stage}")
            pending.append((dest,stage+int(pair in edges)))
    if reached != {0x5b2b72,0x5b2d46}:
        raise ValueError("unreachable request")


def timing_law(z3):
    # Induct over arbitrary integer weights in a coupling of the two timing
    # laws. One row shares the public history, anchor and dispatch delay.
    # A deadline test may choose its cut from that row's public history.
    solve(z3,"""(set-logic QF_UFLIA)
(declare-const target Int)(declare-const a Int)(declare-const b Int)
(declare-const delay Int)(declare-const cut Int)(declare-const weight Int)
(declare-fun test (Int) Bool)
(define-fun send ((r Int)) Int (+ (ite (> r target) r target) delay))
(define-fun paid ((v Bool)) Int (ite v weight 0))
(define-fun lateA () Int (paid (> a target)))
(define-fun lateB () Int (paid (> b target)))
(define-fun either () Int (paid (or (> a target) (> b target))))
(define-fun gap () Int (- (paid (test (send a))) (paid (test (send b)))))
(define-fun byCut () Int (- (paid (<= (send a) cut)) (paid (<= (send b) cut))))
(assert (and (<= 0 weight) (<= 0 delay)))
; Signed previous sums. Zero initial mass satisfies both pairs of bounds.
(declare-const G Int)(declare-const U Int)(declare-const D Int)
(declare-const LA Int)(declare-const LB Int)
(assert (and (<= (- U) G U) (<= (- LA) D LB)))
(check-sat)
(push)
(assert (not (and (<= (- (+ U either)) (+ G gap) (+ U either))
                  (<= (- (+ LA lateA)) (+ D byCut) (+ LB lateB)))))
(check-sat)(pop)
; On-time real and ideal executions agree for every test and cut.
(push)(assert (and (<= a target) (<= b target)
                   (or (distinct (send a) (send b)) (distinct gap 0) (distinct byCut 0))))
(check-sat)(pop)
; A missed deadline can yield a different observation.
(assert (and (= weight 1) (<= a target) (> b target) (= byCut 1)))
(check-sat)""",["sat","unsat","unsat","sat"])


def check(client,z3):
    if hashlib.sha256(client.read_bytes()).hexdigest() != TIMED_REQUEST_CLIENT:
        raise ValueError("different trusted client")
    main = instructions(client,"12nitro_client4main","t")
    arm = instructions(client,"14RequestRelease20after_authentication","t")
    wait = instructions(client,"14RequestRelease4wait","t")
    names = symbols(client)
    for pc,suffix in ((0x5aeea0,"8protocol13connect_nitro"),(0x5b30c0,"20after_authentication"),
                      (0x5b1930,"15prepare_request"),(0x5b3170,"14RequestRelease4wait"),
                      (0x5af4c0,"8protocol7request")):
        if suffix not in names[pc]:
            raise ValueError("different request helper")
    block(main,0x5b29a5,"""call 5aeea0
movzbl 0x333(%rsp),%r12d
mov 0x210(%rsp),%rbp
cmp $0x2,%r12b
jne 5b29f0""")
    block(main,0x5b2a39,"""lea 0x210(%rsp),%rdi
call 5b30c0
cmpl $0x1,0x210(%rsp)
jne 5b2a75""")
    block(main,0x5b2a75,"""movups 0x218(%rsp),%xmm0
movaps %xmm0,0x130(%rsp)
lea 0x210(%rsp),%r12
mov $0x41c,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x425133(%rip)
mov %r12,%rdi
call 5b1930
mov %rax,%r12
mov %rdx,%rbp
lea 0x130(%rsp),%rdi
call 5b3170
test %rax,%rax
je 5b2af2""")
    block(main,0x5b2af2,"test %r12,%r12\nje 5b2b3c")
    block(main,0x5b2b67,"lea 0x210(%rsp),%rcx\nmov %r12,%rdx\ncall 5af4c0\nmov 0xc(%rsp),%edi\ncall *0x423edf(%rip)")
    block(main,0x5b3098,"call *0x423a2a(%rip)")
    block(main,0x5b30af,"call *0x423a13(%rip)")
    if not names[relocations(client)[0x9d6ac8]].endswith("16slice_index_fail"):
        raise ValueError("different diverging panic target")
    block(main,0x5b2aec,"call *0x42409e(%rip)")
    if not names[relocations(client)[0x9d6b90]].endswith("18handle_alloc_error"):
        raise ValueError("different diverging allocation error")
    for start,loop in ((0x5b2af7,0x5b2af9),(0x5b2bb8,0x5b2bba)):
        block(main,start,"xor %eax,%eax")
        end = block(main,loop,"\n".join(
            f"movb $0x0,0x{0x210+lane:x}(%rsp,%rax,1)" for lane in range(4)))
        block(main,end,f"add $0x4,%rax\ncmp $0x41c,%rax\njne {loop:x}")
    # Close precedes both the request-error check and private output. Bind
    # the accepted 16-byte body and token count to their actual consumers.
    block(main,0x5b2b81,"""mov 0x140(%rsp),%rax
mov 0x148(%rsp),%r13
mov %rax,0x10(%rsp)
cmp $0xffffffffffffffff,%rax
je 5b2c0a""")
    block(main,0x5b2be6,"cmpb $0x0,0x70(%rsp)\nje 5b2c21")
    block(main,0x5b2c21,"""lea 0x58(%rsp),%rdi
call *0x423fa4(%rip)
cmp $0x10,%rdx
jne 5b2cda
lea 0x768(%rsp),%rdi
mov %rax,%rsi
call *0x423f91(%rip)
cmpb $0x0,0x768(%rsp)
je 5b2cec
mov 0x770(%rsp),%rax
mov 0x778(%rsp),%r12
mov %rax,0x20(%rsp)
lea 0x768(%rsp),%rdi
mov $0x400,%edx
xor %esi,%esi
call *0x424f51(%rip)
cmp $0x3,%r12
jae 5b3087
lea 0x80(%rsp),%rdi
lea 0x20(%rsp),%rsi
lea 0x768(%rsp),%rcx
mov $0x400,%r8d
mov %r12,%rdx
mov $0x1,%r9d
call *0x423f2d(%rip)
cmpb $0x1,0x80(%rsp)
jne 5b2d25""")
    block(main,0x5b2d1f,"call *0x423ecb(%rip)")
    block(main,0x5b2d25,"""mov 0x88(%rsp),%rax
cmp $0x401,%rax
jae 5b309e
lea 0x768(%rsp),%rsi
xor %edi,%edi
mov %rax,%rdx
call 5aecf0""")
    slots = relocations(client)
    for slot,suffix in ((0x9d6bd0,"8Response4body"),(0x9d6bd8,"7v3_wire12decode_reply"),
                        (0x9d6be0,"15verified_decode6decode"),(0x9d6bf0,"7process4exit")):
        if not names[slots[slot]].endswith(suffix):
            raise ValueError("different reply consumer")
    if "16release_response" not in names[0x5aecf0]:
        raise ValueError("different output routine")
    parser(instructions(client,"7v3_wire12decode_reply","T"),z3)
    request_path(main)
    block(arm,0x5b30c0,"""push %r14
push %rbx
sub $0x18,%rsp
mov %rdi,%rbx
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%rsi
mov $0x1,%edi
call *0x423b19(%rip)
test %eax,%eax
je 5b3115""")
    block(arm,0x5b3115,"""mov (%rsp),%rax
inc %rax
jo 5b3147
mov 0x8(%rsp),%rcx
mov %rax,0x8(%rbx)
mov %rcx,0x10(%rbx)
xor %eax,%eax
mov %rax,(%rbx)
add $0x18,%rsp
pop %rbx
pop %r14
ret""")
    block(wait,0x5b3170,"""push %r14
push %rbx
push %rax
mov %rdi,%rbx
mov 0x423a9a(%rip),%r14
xchg %ax,%ax
mov $0x1,%edi
mov $0x1,%esi
mov %rbx,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je 5b3180
test %eax,%eax
jne 5b31a5
xor %eax,%eax
add $0x8,%rsp
pop %rbx
pop %r14
ret""")
    syms = {tuple(line.split()) for line in output("nm","-n",client).splitlines()}
    for slot,name in ((0x9d6bf8,"clock_gettime"),(0x9d6c18,"clock_nanosleep"),(0x9d6a60,"__libc_close")):
        if not any((f"{slots[slot]:016x}",kind,name) in syms for kind in ("W","T")):
            raise ValueError("different libc target")
    timing_law(z3)
    print("fixed absolute target, EINTR retry and gated request checked; a late preparation can change a stopped observation")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("z3",type=Path)
    args = cli.parse_args()
    check(args.client,args.z3)
