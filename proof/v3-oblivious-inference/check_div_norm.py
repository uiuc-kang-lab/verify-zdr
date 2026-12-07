"""Check the two bounded BF16 normalization routes in the integer-divider service."""
import argparse
from pathlib import Path

from check_cache import instructions
from check_client_reply import solve
from check_service_div import check as divider_calls
from check_wipe import block
from compare_div_helpers import check as compare_helpers


def body(code):
    # RSI/R8 are the public input/output widths. Preserve the input, weight
    # descriptor, and output bases in callee-saved registers over all calls.
    block(code, 0x48ce0, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
mov %r8,%rbx
mov %rcx,%r12
mov %rdx,%r13
mov %rsi,%r14
mov %rdi,%r15
mov %r14d,%eax
and $0x3,%eax
mov %r14d,%edx
and $0x7fc,%edx
xorps %xmm0,%xmm0
mov %rdi,%rcx
nop
movss (%rcx),%xmm1
movss 0x4(%rcx),%xmm2
mulss %xmm1,%xmm1
addss %xmm1,%xmm0
mulss %xmm2,%xmm2
addss %xmm0,%xmm2
movss 0x8(%rcx),%xmm1
mulss %xmm1,%xmm1
addss %xmm2,%xmm1
movss 0xc(%rcx),%xmm0
mulss %xmm0,%xmm0
addss %xmm1,%xmm0
add $0x10,%rcx
add $0xfffffffffffffffc,%rdx
jne 48d10
test %rax,%rax
je 48d75""")
    block(code, 0x48d75, """test %r14,%r14
js 48d84
xorps %xmm1,%xmm1
cvtsi2ss %r14,%xmm1
jmp 48d9f""")
    # check_service_div resolves the calls and epsilon. Tie the result and
    # the restored descriptor to the BF16 route and its two byte loads.
    block(code, 0x48d9f, """movd %xmm0,%edi
movd %xmm1,%esi
lea -0x26ce(%rip),%rbp
call *%rbp
movd %eax,%xmm0
addss 0x45e6e0(%rip),%xmm0
call *0x580586(%rip)
movd %xmm0,%esi
mov $0x3f800000,%edi
call *%rbp
movd %eax,%xmm0
mov 0x0(%r13),%rax
mov 0x8(%r13),%rcx
mov 0x10(%r13),%rsi
test %rax,%rax
je 48e5c
cmp $0x1,%eax
jne 48e7e""")
    block(code, 0x48e7e, """add %r14,%r14
lea (%rbx,%rbx,1),%rdx
xor %edi,%edi
nopw 0x0(%rax,%rax,1)
cmp %rsi,%rdi
jae 48fda
lea 0x1(%rdi),%rax
cmp %rsi,%rax
jae 48fca
cmp %rdi,%rdx
je 48fa7
movzbl 0x1(%rcx,%rdi,1),%eax
shl $0x18,%eax
movzbl (%rcx,%rdi,1),%r8d
shl $0x10,%r8d
or %eax,%r8d
movd %r8d,%xmm1
movss (%r15,%rdi,2),%xmm2
mulss %xmm0,%xmm2
mulss %xmm1,%xmm2
movss %xmm2,(%r12,%rdi,2)
add $0x2,%rdi
cmp %rdi,%r14
jne 48e90
jmp 48f98""")
    block(code, 0x48f98, """add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def induction(z3):
    solve(z3, """(set-logic QF_BV)
(declare-const w (_ BitVec 64))(declare-const i (_ BitVec 64))
(declare-const hi (_ BitVec 8))(declare-const lo (_ BitVec 8))
(assert (or (= w (_ bv128 64)) (= w (_ bv1024 64))))
(assert (bvult i w))
(define-fun weight () (_ BitVec 64) (bvadd i i))
(define-fun limit () (_ BitVec 64) (bvadd w w))
(define-fun next () (_ BitVec 64) (bvadd weight (_ bv2 64)))
(define-fun word () (_ BitVec 32) (bvor (bvshl ((_ zero_extend 24) hi) (_ bv24 32))
                                      (bvshl ((_ zero_extend 24) lo) (_ bv16 32))))
(check-sat)
(assert (not (and (= (bvand w (_ bv2044 64)) w)
  (= (bvand w #x1ffffffffffffffc) w) (= (bvand w (_ bv3 64)) (_ bv0 64))
  (bvult weight limit) (bvult (bvadd weight (_ bv1 64)) limit)
  (= (bvadd weight weight) (bvmul i (_ bv4 64)))
  (= next (bvmul (bvadd i (_ bv1 64)) (_ bv2 64)))
  (= (= next limit) (= i (bvsub w (_ bv1 64))))
  (= word (concat hi lo #x0000)))))
(check-sat)""", ["sat", "unsat"])
    solve(z3, """(set-logic QF_BV)
(declare-const w (_ BitVec 64))(declare-const g (_ BitVec 64))
(assert (or (= w (_ bv128 64)) (= w (_ bv1024 64))))
(assert (bvult g (bvlshr w (_ bv2 64))))
(define-fun i () (_ BitVec 64) (bvmul g (_ bv4 64)))
(define-fun count () (_ BitVec 64) (bvsub w i))
(define-fun offset () (_ BitVec 64) (bvmul g (_ bv16 64)))
(check-sat)
(assert (not (and (bvult (bvadd i (_ bv3 64)) w) (= offset (bvmul i (_ bv4 64)))
  (= (bvadd offset (_ bv16 64)) (bvmul (bvadd i (_ bv4 64)) (_ bv4 64)))
  (= (bvsub count (_ bv4 64)) (bvsub w (bvadd i (_ bv4 64))))
  (= (= count (_ bv4 64)) (= (bvadd i (_ bv4 64)) w)))))
(check-sat)""", ["sat", "unsat"])


def check(old, service, z3):
    compare_helpers(old, service)
    divider_calls(service, z3)
    code = instructions(service, "11transformer4norm", "t")
    body(code)
    induction(z3)
    print("BF16 normalization value order and tensor accesses checked at widths 128 and 1024")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous", type=Path)
    cli.add_argument("service", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.previous, args.service, args.z3)
