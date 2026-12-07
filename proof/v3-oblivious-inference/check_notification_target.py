"""Check the padded native client's source of randomness, target and absolute wait."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_reply import solve
from check_fixed_checkpoint_record import predicate
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols
from development_profiles import PADDED_NOTIFICATION_CLIENT


def check_mask(z3):
    # ESI zero-extends the masked word, LEA returns the low 64 sum bits,
    # and SETAE compares that sum to the original deadline without a sign.
    header = """(set-logic QF_BV)
(declare-const deadline (_ BitVec 64))
(declare-const word (_ BitVec 32))
(define-fun wide () (_ BitVec 65) (bvadd ((_ zero_extend 1) deadline)
    ((_ zero_extend 38) ((_ extract 26 0) word))))
(define-fun fits () Bool (= ((_ extract 64 64) wide) #b0))"""
    def target_query(mask):
        return header + f"""
(define-fun sum64 () (_ BitVec 64) (bvadd deadline
    ((_ zero_extend 32) (bvand word #x{mask:08x}))))
(check-sat)
(assert (or (distinct (bvuge sum64 deadline) fits)
            (and fits (distinct sum64 ((_ extract 63 0) wide)))))
(check-sat)"""
    solve(z3, target_query(0x07ffffff), ["sat", "unsat"])
    solve(z3, target_query(0x07fffffe), ["sat", "sat"])


def check_timespec(z3):
    # The compiler's high-half multiply and two shifts compute floor(t / 1e9).
    # Its product fits in 128 bits and the resulting seconds fit in time_t.
    solve(z3, """(set-logic QF_LIA)
(declare-const q Int)
(declare-const h Int)
(declare-const low Int)
(assert (and (<= 0 q) (<= q 18446744073)
             (<= 0 h) (< h 1953125) (<= 0 low) (< low 512)))
(define-fun x () Int (+ (* 1953125 q) h))
(define-fun t () Int (+ (* 512 x) low))
(define-fun prod () Int (* x 19342813113834067))
(define-fun ns () Int (- t (* 1000000000 q)))
(check-sat)
(assert (not (and (<= (* q 37778931862957161709568) prod)
                  (< prod (* (+ q 1) 37778931862957161709568))
                  (<= 0 prod) (< prod 340282366920938463463374607431768211456)
                  (<= 0 ns) (< ns 1000000000))))
(check-sat)""", ["sat", "unsat"])


def check(client, z3):
    if hashlib.sha256(client.read_bytes()).hexdigest() != PADDED_NOTIFICATION_CLIENT:
        raise ValueError("different notification client")
    names, got = symbols(client), relocations(client)
    for slot, suffix in ((0x9e1a70, "11OpenOptions5__open"), (0x9e1c18, "clock_nanosleep"),
                         (0x9e1b18, "4Read4read"), (0x9e1c38, "12UnixDatagram4send"), (0x9e1bd8, "8Response4body")):
        if not names[got[slot]].endswith(suffix):
            raise ValueError("different notification helper")
    if "18default_read_exact" not in names[0x5b73d0]:
        raise ValueError("different entropy read helper")
    read = instructions(client, names[0x5b73d0], "t")
    block(read, 0x5b73e7, """mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%r15
mov 0x42a721(%rip),%r13
lea -0x5242ba(%rip),%r12
jmp 5b7439""")
    block(read, 0x5b7430, """test %rbx,%rbx
je 5b74c7
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *%r13
cmp $0x1,%rax
jne 5b7470""")
    block(read, 0x5b7470, """test %rdx,%rdx
je 5b74db
mov %rbx,%rax
sub %rdx,%rax
jb 5b74e4
add %rdx,%r14
mov %rax,%rbx
jmp 5b7430""")
    block(read, 0x5b74c7, """xor %edx,%edx
mov %rdx,%rax""")
    block(read, 0x5b74db, """lea 0x3b87ee(%rip),%rdx
jmp 5b74c9""")
    base, data = rodata(client)
    if data[0xae470-base:0xae470-base+12] != b"/dev/urandom":
        raise ValueError("different entropy device")
    record = instructions(client, "17client_checkpoint6record9qualifies", "t")
    if min(record) != 0x5b76a0 or predicate(record, z3) != 34:
        raise ValueError("different eligibility predicate")
    worker = instructions(client, names[0x5b9820], "t")
    block(worker, 0x5b989c, """cmpb $0x0,0x18(%rsp)
jne 5b9b75
mov %rsp,%rdi
call *0x428328(%rip)
cmp $0x10,%rdx
jne 5b9b75
mov %rax,%rdi
call 5b76a0
test %al,%al
je 5b9b75
mov 0x8(%r14),%rbx
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%rbx)""")
    delay = instructions(client, names[0x5bf320], "t")
    block(delay, 0x5bf320, """push %r14
push %rbx
sub $0x38,%rsp
mov %rdi,%rbx""")
    block(delay, 0x5bf34a, """lea -0x510ee1(%rip),%rdx
lea 0x28(%rsp),%rdi
lea 0x10(%rsp),%rsi
mov $0xc,%ecx
call *0x42270a(%rip)
cmpl $0x1,0x28(%rsp)
jne 5bf37a""")
    block(delay, 0x5bf37a, """mov 0x2c(%rsp),%eax
mov %eax,0xc(%rsp)
lea 0xc(%rsp),%rdi
lea 0x8(%rsp),%rsi
mov $0x4,%edx
call 5b73d0
mov %rax,%r14
mov 0xc(%rsp),%edi
call *0x42281d(%rip)
mov %r14,%rax
test %r14,%r14
jne 5bf372
mov 0x8(%rsp),%esi
mov %rbx,%rdi
call 5bf480
cmp $0x1,%rax
jne 5bf425""")
    target = instructions(client, names[0x5bf480], "t")
    block(target, min(target), """and $0x7ffffff,%esi
lea (%rsi,%rdi,1),%rdx
xor %eax,%eax
cmp %rdi,%rdx
setae %al
ret""")
    check_mask(z3)
    block(delay, 0x5bf3bd, """mov %rdx,%rax
shr $0x9,%rax
movabs $0x44b82fa09b5a53,%rcx
mov %rdx,%rsi
mul %rcx
shr $0xb,%rdx
imul $0x3b9aca00,%rdx,%rax
sub %rax,%rsi
mov %rdx,0x10(%rsp)
mov %rsi,0x18(%rsp)
lea 0x10(%rsp),%rbx
mov 0x422820(%rip),%r14
nopl 0x0(%rax,%rax,1)
mov $0x1,%edi
mov $0x1,%esi
mov %rbx,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je 5bf400
test %eax,%eax
jne 5bf444""")
    check_timespec(z3)
    timer = instructions(client, names[0x5b9de0], "t")
    block(timer, 0x5b9edd, """mov (%r14),%r15
mov %r15,%rax
shr $0x9,%rax
movabs $0x44b82fa09b5a53,%rcx
mul %rcx
shr $0xb,%rdx
imul $0x3b9aca00,%rdx,%rax
mov %r15,%rcx
sub %rax,%rcx
mov %rdx,0x80(%rsp)
mov %rcx,0x88(%rsp)
lea 0x80(%rsp),%r12
mov 0x427cf4(%rip),%r14""")
    block(timer, 0x5b9f30, """mov $0x1,%edi
mov $0x1,%esi
mov %r12,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je 5b9f30
test %eax,%eax
jne 5b9fe2
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,0x0(%r13)""")
    block(timer, 0x5ba0ed, """xor %eax,%eax
xchg %eax,0x0(%r13)
cmp $0x2,%eax
je 5ba3e0
mov %r15,%rdi
call 5bf320
mov 0x80(%rsp),%r13
test %rax,%rax
jne 5ba15a
cmp $0xffffffffffffffff,%r13
setne 0x40(%rsp)
lea 0x40(%rsp),%rsi
mov $0x1,%edx
mov %rbp,%rdi
call *0x427b0b(%rip)""")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.client, args.z3)
    print("verified fixed predicate, random target, normalized absolute wait and one-byte send")
