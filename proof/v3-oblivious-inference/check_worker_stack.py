"""Check the enrolled x86_64 worker's stack reservation and mailbox authorization."""
import argparse
import json
import socket
import subprocess
from pathlib import Path

from addressed_reference import WEIGHTS, digest
from mailbox_placement import FIXED_STACK_WORKER, locked_stack, verify_stack
from standby_worker import locked_bytes
from check_cache import instructions
from check_integer_worker import compare, DISPATCH_SERVICE, Image
from check_timed_poll import dominates
from check_wipe import block


def check(binary, service):
    image = Image(binary, FIXED_STACK_WORKER)
    compare(Image(service, DISPATCH_SERVICE), image)
    code = instructions(binary, image.names[0xaee0], "T")

    def indirect(pc, slot, symbol):
        end, asm = code[pc]
        if asm != f"call *{slot-end:#x}(%rip)" or not image.names[image.slots[slot]].endswith(symbol):
            raise ValueError(f"different call at {pc:x}")

    warmup = instructions(binary, image.names[0xbc90], "t")
    block(warmup, 0xbc90, """push %r15
push %r14
push %rbx
sub $0x210,%rsp
mov %rsi,%r15
mov %rdi,%r14
lea 0x10(%rsp),%rbx
mov $0x200,%edx
mov %rbx,%rdi
xor %esi,%esi
call *0x168029(%rip)
mov %rbx,0x8(%rsp)
lea 0x8(%rsp),%rax
test %r15,%r15
je bce2
lea 0xfff(%r14),%rax
cmp %rax,0x8(%rsp)
jbe bce2
dec %r15
mov %r14,%rdi
mov %r15,%rsi
call bc90
mov %rbx,0x8(%rsp)
lea 0x8(%rsp),%rax
add $0x210,%rsp
pop %rbx
pop %r14
pop %r15
ret""")
    if image.names[image.slots[0x173ce0]] != "memset":
        raise ValueError("different stack touch primitive")

    block(code, 0xb385, "call b840\ncmpl $0x1,0x58(%rsp)\njne b408")
    block(code, 0xb408, "mov 0x68(%rsp),%r14\ncmp $0x80000,%r14\njae b427")
    block(code, 0xb427, "mov 0x60(%rsp),%rax\nlea -0x80000(%r14),%r12")
    block(code, 0xb45a, "lea 0x20(%rsp),%rsi\nmov $0x3,%edi")
    indirect(0xb464, 0x173740, "getrlimit")
    block(code, 0xb46a, "test %eax,%eax\nje b53e")
    block(code, 0xb53e, """cmpq $0x80000,0x20(%rsp)
jb b5aa
cmpq $0x80000,0x28(%rsp)
jb b5aa
movq $0x80000,0x58(%rsp)
movq $0x80000,0x60(%rsp)
lea 0x58(%rsp),%rsi
mov $0x3,%edi""")
    indirect(0xb570, 0x173ad0, "setrlimit")
    block(code, 0xb576, "test %eax,%eax\nje b5cb")
    block(code, 0xb5cb, """mov $0x800,%esi
mov %r12,%rdi
call bc90
lea 0x58(%rsp),%rdi
call b840
cmpl $0x1,0x58(%rsp)
je b391
cmp %r12,0x60(%rsp)
jne b637
cmp %r14,0x68(%rsp)
jne b637
mov $0x1,%edi""")
    indirect(0xb600, 0x173fc8, "mlockall")
    block(code, 0xb606, "test %eax,%eax\nje b648")
    block(code, 0xb648, "lea 0x54656(%rip),%rsi\nlea 0xc(%rsp),%rdi\nmov $0x1,%edx")
    indirect(0xb659, 0x173e98, "12UnixDatagram4send")
    if image.data(".rodata", 0x5fca5, 1) != b"R":
        raise ValueError("different readiness token")
    indirect(0xb5c5, 0x173ed0, "18handle_alloc_error")
    for edge in ((0xb38f,0xb408), (0xb414,0xb427), (0xb43b,0xb43d), (0xb450,0xb452),
                 (0xb46c,0xb53e), (0xb547,0xb549), (0xb552,0xb554), (0xb578,0xb5cb),
                 (0xb5e7,0xb5ed), (0xb5f2,0xb5f4), (0xb5f9,0xb5fb), (0xb608,0xb648)):
        dominates(code, 0xb659, edge, noreturn=(0xb5c5,))

    indirect(0xb6c3, 0x173c60, "12UnixDatagram4recv")
    block(code, 0xb6bb, "mov $0x41d,%edx\nmov %rbx,%rsi")
    block(code, 0xb6e1, "lea 0x1e3d8(%rip),%r13")
    block(code, 0xb701, "mov $0x41d,%edx\nmov %r14,%rdi\nmov %r15,%rsi\ncall *%r13")
    block(code, 0xb716, """cmp $0x41c,%r12
jne b764
xorps %xmm0,%xmm0
movaps %xmm0,0x20(%rsp)
lea 0x110c0(%rsp),%rdi
lea 0x58(%rsp),%rdx
lea 0x20(%rsp),%rbx
mov 0x10(%rsp),%rsi
mov %rbx,%rcx
call ab40
lea 0xc(%rsp),%rdi
mov $0x10,%edx
mov %rbx,%rsi""")
    indirect(0xb753, 0x173e98, "12UnixDatagram4send")
    dominates(code, 0xb741, (0xb71d, 0xb71f))
    dominates(code, 0xb753, (0xb741, 0xb746))
    if [pc for pc, (_, asm) in code.items() if asm == "call ab40"] != [0xb741]:
        raise ValueError("different evaluation inventory")
    block(code, 0xb759, "mov %rax,%rdi\nmov %rdx,%rsi\ncall aac0\nlea 0x24965(%rip),%rbx\ncall *%rbx\njmp b76b")
    for pc, name in ((0xb840, "13stack_mapping"), (0xbc90, "13touch_down_to"),
                     (0x29ac0, "12UnixDatagram4recv"), (0xab40, "7v3_wire8evaluate"),
                     (0x300d0, "4park")):
        if name not in image.names[pc]:
            raise ValueError(f"different worker helper at {pc:x}")
    print("ready send requires stack cap, mapping recheck and successful lock; exact request width gates evaluation")


def measure(binary, weights, cpu, starts):
    if digest(weights) != WEIGHTS or starts < 1:
        raise ValueError("expected enrolled weights and at least one cold start")
    command = ["taskset", "-c", str(cpu), binary, weights]
    rows = []
    for _ in range(starts):
        local, child = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        with local, child, subprocess.Popen(command, stdin=child, env={"LANG": "C"}) as proc:
            try:
                local.settimeout(60)
                if local.recv(2) != b"R":
                    raise ValueError("reservation failed")
                stack = locked_stack(proc.pid)
                verify_stack(stack)
                rows.append(dict(stack=stack, locked_bytes=locked_bytes(proc.pid)))
            finally:
                proc.kill()
    local, child = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with local, child:
        run = subprocess.run(["prlimit", "--stack=262144:262144", "--", *command], stdin=child,
                             capture_output=True, env={"LANG": "C"}, timeout=60)
        if run.returncode == 0 or b"worker stack limit below reservation" not in run.stderr:
            raise ValueError("insufficient-limit control missed the reservation error")
        local.setblocking(False)
        try:
            local.recv(2)
        except BlockingIOError:
            pass
        else:
            raise ValueError("worker published despite insufficient limit")
    print(json.dumps(dict(ready=rows, insufficient_limit_withheld_ready=True), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("service", type=Path)
    parser.add_argument("--weights", type=Path, help="exercise cold starts and insufficient-limit refusal")
    parser.add_argument("--cpu", type=int, default=0)
    parser.add_argument("--starts", type=int, default=12)
    args = parser.parse_args()
    check(args.worker, args.service)
    if args.weights:
        measure(args.worker, args.weights, args.cpu, args.starts)
