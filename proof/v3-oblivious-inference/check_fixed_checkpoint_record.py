"""Verify the measured checkpoint worker's fixed-address eligibility check."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_reply import parser, solve
from check_rounds import FAMILIES, width
from check_token import Lift, bv
from check_wipe import block
from compare_stack_wipe import relocations, symbols
from development_profiles import FIXED_RECORD_CLIENT


def predicate(code, z3):
    machine = Lift()
    fields = ["(%rdi)", "0x4(%rdi)", "0x8(%rdi)", "0xc(%rdi)"]
    reads = []
    for address, name in zip(fields, ("tag", "count", "first", "second")):
        word = machine.var(name, 32)
        parts = [f"((_ extract {i+7} {i}) {word})" for i in (0, 8, 16, 24)]
        machine.write(address, f"(concat {parts[0]} (concat {parts[1]} (concat {parts[2]} {parts[3]})))", 32)
    pc = min(code)
    while True:
        nxt, asm = code[pc]
        if asm == "ret" and pc == max(code):
            break
        op, _, arguments = asm.partition(" ")
        operands = arguments.split(",")
        src, dst = operands[0], operands[-1]
        if dst in fields and op != "cmpl":
            raise ValueError("unexpected memory destination")
        if dst.startswith("%") and FAMILIES[dst[1:]] == FAMILIES["rdi"]:
            raise ValueError("modified record address")
        for operand in operands:
            if "(" in operand:
                if operand not in fields:
                    raise ValueError("nonconstant record address")
                if not (op == "mov" and operand == src and width(dst) == 4 or
                        op == "cmpl" and operand == dst):
                    raise ValueError("unexpected record read width or instruction")
                reads.append(operand)
        if op in ("cmp", "test", "setb", "sete", "mov", "bswap"):
            machine.block(code, pc, nxt)
        elif op in ("or", "and", "xor"):
            machine.block(code, pc, nxt)
            n = 8 * width(dst)
            machine.flags = (f"(= {machine.read(dst,n)} {bv(0,n)})", "false")
        elif op == "cmpl":
            machine.flags = (f"(= {machine.read(dst,32)} {machine.read(src,32)})",
                             f"(bvult {machine.read(dst,32)} {machine.read(src,32)})")
        elif op == "add":
            n = 8 * width(dst)
            machine.write(dst, f"(bvadd {machine.read(src,n)} {machine.read(dst,n)})", n)
            machine.flags = None
        elif op == "cmove":
            n = 8 * width(dst)
            machine.write(dst, f"(ite {machine.flags[0]} {machine.read(src,n)} {machine.read(dst,n)})", n)
        else:
            raise ValueError(f"unexpected instruction {asm}")
        pc = nxt
    if reads != [fields[1], fields[2], fields[3], fields[0]]:
        raise ValueError("different record access schedule")
    eos = "(or (= first (_ bv151643 32)) (= first (_ bv151645 32)))"
    spec = f"""(and (= tag #x56334131)
        (or (= (bvor count (bvor first second)) #x00000000)
            (and (bvult first (_ bv151936 32)) (bvult second (_ bv151936 32))
                 (or (and (= count #x00000001) {eos} (= second #x00000000))
                     (and (= count #x00000002) (not {eos}))))))"""
    solve(z3, "\n".join(machine.lines + ["(check-sat)",
          f"(assert (distinct {machine.read('%al',8)} (ite {spec} #x01 #x00)))",
          "(check-sat)"]), ["sat", "unsat"])
    return len(code)


def check(client, z3):
    if hashlib.sha256(client.read_bytes()).hexdigest() != FIXED_RECORD_CLIENT:
        raise ValueError("different fixed-record client")
    names, slots = symbols(client), relocations(client)
    for slot, suffix in ((0x9e2858, "8Response4body"), (0x9e2968, "clock_gettime"),
                         (0x9e2788, "clock_nanosleep"), (0x9e27b0, "12UnixDatagram4send")):
        if not names[slots[slot]].endswith(suffix):
            raise ValueError(f"different checkpoint helper at {slot:#x}")
    entry = 0x5b96c0
    code = instructions(client, "17client_checkpoint6record9qualifies", "t")
    if min(code) != entry:
        raise ValueError("different eligibility call target")
    worker = instructions(client, names[0x5bcc00], "t")
    timer = instructions(client, names[0x5b6830], "t")
    block(worker, 0x5bcc7c, f"""cmpb $0x0,0x18(%rsp)
jne 5bcf55
mov %rsp,%rdi
call *0x425bc8(%rip)
cmp $0x10,%rdx
jne 5bcf55
mov %rax,%rdi
call {entry:x}
test %al,%al
je 5bcf55
mov 0x8(%r14),%rbx
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%rbx)""")
    block(worker, 0x5bcd2d, """lea 0x40(%rsp),%rsi
mov $0x1,%edi
call *0x425c2b(%rip)
test %eax,%eax
je 5bcea4""")
    block(worker, 0x5bcea4, """imul $0x3b9aca00,0x40(%rsp),%rax
add 0x48(%rsp),%rax
cmp %rax,(%r14)
jbe 5bcf36""")
    block(timer, 0x5b6963, """mov 0x42be1e(%rip),%r14
nopw 0x0(%rax,%rax,1)
mov $0x1,%edi
mov $0x1,%esi
mov %r15,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je 5b6970
test %eax,%eax
jne 5b6a1a""")
    block(timer, 0x5b6acf, """mov 0x60(%rsp),%r13
cmp $0xffffffffffffffff,%r13
setne 0x30(%rsp)
lea 0x30(%rsp),%rsi
mov $0x1,%edx
mov %rbp,%rdi
call *0x42bcc0(%rip)""")
    parser(instructions(client, "7v3_wire12decode_reply", "T"), z3)
    count = predicate(code, z3)
    for pc, change, expected in ((0x5b96c0, "mov (%rdi),%esi", "different record access schedule"),
                                  (0x5b971a, "cmpl $0x31413357,(%rdi)", "client reply proof failed")):
        bad = dict(code)
        bad[pc] = (bad[pc][0], change)
        try:
            predicate(bad, z3)
        except ValueError as error:
            if expected not in str(error):
                raise
        else:
            raise ValueError("record eligibility control passed")
    return count


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    print(f"{check(args.client, args.z3)} instructions, four fixed 32-bit reads, exact predicate")
