"""Verify the linked trusted-client admission worker; optionally exercise its private socket."""
import argparse
import errno
import fcntl
import os
from pathlib import Path
import select
import socket
import stat
import struct
import subprocess
import sys
import tempfile
import time

from addressed_reference import WEIGHTS, digest
from mailbox_placement import CHECKPOINT_BYTES, WORKER, WORKER_BYTES, image_seals, launch_worker, ready_worker, sealed_image
from check_cache import instructions
from check_integer_worker import DISPATCH_SERVICE, DISPATCH_WORKER, Image, compare
from check_timed_poll import dominates
from check_wipe import block
from public_grant import GrantStopped, PublicGrant, check as check_grant, policy


def native(binary, service):
    worker = Image(binary, WORKER)
    compare(Image(service, DISPATCH_SERVICE), worker)
    code = instructions(binary, worker.names[0xac10], "T")
    for pc, slot, suffix in ((0xb24c, 0x172c68, "12UnixDatagram4recv"),
                             (0xb343, 0x172ea0, "12UnixDatagram4send")):
        end, asm = code[pc]
        if asm != f"call *{slot-end:#x}(%rip)" or not worker.names[worker.slots[slot]].endswith(suffix):
            raise ValueError("different datagram target")
    block(code, 0xb22a, """lea 0x58(%rsp),%rbx
mov $0x41d,%edx
mov %rbx,%rdi
xor %esi,%esi
call *0x167aa9(%rip)
lea 0x4(%rsp),%rdi
mov $0x41d,%edx
mov %rbx,%rsi
call *0x167a16(%rip)
cmp $0x1,%rax
jne b306""")
    if worker.names[worker.slots[0x172ce8]] != "memset":
        raise ValueError("different receive buffer initialization")
    block(code, 0xb263, "lea 0x4(%rsp),%r14\nlea 0x58(%rsp),%rbp")
    block(code, 0xb276, "mov $0x41d,%edx\nmov %r14,%rdi\nmov %rbp,%rsi\ncall *%r12")
    if code[0xb26d][1] != "lea 0x1df1c(%rip),%r12" or not worker.names[0x29190].endswith("12UnixDatagram4recv"):
        raise ValueError("different receive retry")
    block(code, 0xb306, """cmp $0x41c,%rdx
jne b354
xorps %xmm0,%xmm0
movaps %xmm0,0x20(%rsp)
lea 0x110c0(%rsp),%rdi
lea 0x58(%rsp),%rdx
lea 0x20(%rsp),%rbx
mov 0x10(%rsp),%rsi
mov %rbx,%rcx
call ab40
lea 0x4(%rsp),%rdi
mov $0x10,%edx
mov %rbx,%rsi
call *0x167b57(%rip)""")
    if [pc for pc, (_, asm) in code.items() if asm == "call ab40"] != [0xb331]:
        raise ValueError("different evaluator call inventory")
    block(code, 0xb288, "mov %edx,%ebx\nand $0x3,%ebx\nmovslq 0x0(%r13,%rbx,4),%rax\n"
          "add %r13,%rax\njmp *%rax")
    base = 0x5b000
    for pc in (0xb25c, 0xb2b9):
        end, asm = code[pc]
        if asm != f"lea {base-end:#x}(%rip),%r13":
            raise ValueError("different error dispatch table")
    offsets = struct.unpack("<4i", worker.data(".rodata", base, 16))
    jumps = {0xb295: [base + offset for offset in offsets]}
    dominates(code, 0xb331, (0xb30d, 0xb30f), jump_tables=jumps)
    # The wrapper sends a one-byte startup cue and a single sixteen-byte
    # reply. The latter uses the evaluator's output buffer in callee-saved
    # rbx. Every path to that send must return from the evaluator and set
    # the descriptor, length and pointer, even across error-table edges.
    sends = [pc for pc, (end, asm) in code.items()
             if asm == f"call *{0x172ea0-end:#x}(%rip)"]
    if sorted(sends) != [0xb133, 0xb343] or worker.data(".rodata", 0x5eca5, 1) != b"R":
        raise ValueError("different wrapper send inventory or startup cue")
    block(code, 0xb122, "lea 0x53b7c(%rip),%rsi\nlea 0x4(%rsp),%rdi\nmov $0x1,%edx")
    block(code, 0xb079, """mov $0x1,%edi
call *0x167f44(%rip)
test %eax,%eax
je b122""")
    if worker.names[worker.slots[0x172fc8]] != "mlockall":
        raise ValueError("different reservation syscall wrapper")
    lock = instructions(binary, "mlockall", "T")
    block(lock, 0x4f700, """sub $0x8,%rsp
movslq %edi,%rdi
mov $0x97,%eax
syscall
mov %rax,%rdi
call 4d5f5
add $0x8,%rsp
ret""")
    if worker.names[0x4d5f5] != "__syscall_ret":
        raise ValueError("different reservation return convention")
    result = instructions(binary, "__syscall_ret", "t")
    block(result, 0x4d5f5, """cmp $0xfffffffffffff000,%rdi
ja 4d602
mov %rdi,%rax
ret
sub $0x18,%rsp
mov %rdi,0x8(%rsp)
call 4d313
mov 0x8(%rsp),%rdi
neg %edi
mov %edi,(%rax)
mov $0xffffffffffffffff,%rax
add $0x18,%rsp
ret""")
    dominates(code, 0xb133, (0xb086, 0xb122), jump_tables=jumps)
    for pc in (0xb079, 0xb07e, 0xb084, 0xb122, 0xb129, 0xb12e):
        dominates(code, 0xb133, (pc, code[pc][0]), jump_tables=jumps)
    for pc in (0xb31f, 0xb324, 0xb329, 0xb32e, 0xb331, 0xb336, 0xb33b, 0xb340):
        dominates(code, 0xb343, (pc, code[pc][0]), jump_tables=jumps)
    bypass = dict(code)
    bypass[0xb256] = code[0xb256][0], "jne b30f"
    try:
        dominates(bypass, 0xb331, (0xb30d, 0xb30f), jump_tables=jumps)
    except ValueError as error:
        if "unguarded call" not in str(error):
            raise
    else:
        raise ValueError("width-check bypass survived control")
    block(code, 0xb349, "mov %rax,%rdi\nmov %rdx,%rsi\ncall aac0")
    if "9drop_glue" not in worker.names[0xaac0]:
        raise ValueError("different send result disposal")
    block(code, 0xb354, "lea 0x24445(%rip),%rbx\nnopl 0x0(%rax,%rax,1)\ncall *%rbx\njmp b360")
    if "7v3_wire8evaluate" not in worker.names[0xab40] or not worker.names[0x2f7a0].endswith("4park"):
        raise ValueError("different evaluator or retention target")
    evaluator = instructions(binary, worker.names[0xab40], "t")
    for pc, slot, name in ((0xab7d, 0x172c50, "14decode_request"),
                           (0xab9f, 0x172be0, "9v3_decode8generate"),
                           (0xabc7, 0x172e80, "12encode_reply")):
        end, asm = evaluator[pc]
        if asm != f"call *{slot-end:#x}(%rip)" or not worker.names[worker.slots[slot]].endswith(name):
            raise ValueError("different fixed evaluator")
    # decode_request returns accepted in edx. The SysV callee-saved rbp
    # carries it across generate and memset to encode_reply's second argument.
    selector = """call *0x1680cd(%rip)
mov %edx,%ebp
lea 0x4(%rsp),%r12
mov $0x25180,%r9d
mov %r12,%rdi
mov %r13,%rsi
mov %r14,%rdx
mov %rax,%rcx
mov %r15,%r8
call *0x16803b(%rip)
mov $0x414,%edx
mov %r14,%rdi
xor %esi,%esi
call *0x168133(%rip)
movzbl %bpl,%esi
and $0x1,%esi
mov $0x10,%ecx
mov %r12,%rdi
mov %rbx,%rdx
call *0x1682b3(%rip)"""
    block(evaluator, 0xab7d, selector)
    masked = dict(evaluator)
    masked[0xabb9] = evaluator[0xabb9][0], "xor %esi,%esi"
    try:
        block(masked, 0xab7d, selector)
    except ValueError:
        pass
    else:
        raise ValueError("forced rejection survived selector check")
    print("returned mailbox records use request validity without a cancellation mask")
    print("startup cue requires successful mlockall(MCL_CURRENT); ordinary send-result disposal enters park loop")
    print("exact-width receive gates evaluation; the record send requires its returned output buffer")


def check_checkpoint_handoff():
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "checkpoint"
        source.write_bytes(b"model")
        pin = digest(source)
        with sealed_image(source, 5, pin, "qwen-checkpoint") as fd:
            image = Path(f"/proc/self/fd/{fd}")
            seals = image_seals()
            if fcntl.fcntl(fd, fcntl.F_GET_SEALS) & seals != seals:
                raise AssertionError("missing checkpoint seal")
            source.write_bytes(b"other")
            source.unlink()
            source.write_bytes(b"third")
            for operation in (lambda: os.pwrite(fd, b"x", 0),
                              lambda: os.ftruncate(fd, 4), lambda: os.ftruncate(fd, 6)):
                try:
                    operation()
                except OSError as error:
                    if error.errno != errno.EPERM:
                        raise
                else:
                    raise AssertionError("sealed checkpoint changed")
            output = subprocess.check_output([sys.executable, "-c",
                "import sys; sys.stdout.buffer.write(open(sys.argv[1], 'rb').read())", image],
                pass_fds=(fd,))
            if output != b"model":
                raise AssertionError("child lost the verified snapshot")
        for data in (b"mode", b"model!", b"other"):
            source.write_bytes(data)
            try:
                with sealed_image(source, 5, pin, "qwen-checkpoint"):
                    raise AssertionError("accepted a different checkpoint")
            except ValueError:
                pass


def check_worker_rejection():
    with tempfile.TemporaryDirectory() as folder:
        substitute = Path(folder) / "worker"
        with substitute.open("wb") as stream:
            stream.truncate(WORKER_BYTES[WORKER])
        try:
            launch_worker(substitute, Path(folder) / "no-model", None, WORKER)
        except ValueError as error:
            if str(error) != "different v3_mailbox_worker digest":
                raise
        else:
            raise AssertionError("accepted different worker bytes of the enrolled size")


def check_stale_readiness():
    local, child = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with local, child, subprocess.Popen([sys.executable, "-c",
            "import os; os.write(0, b'R')"], stdin=child) as worker:
        # Keep the exited child waitable for pidfd_open, with its datagram queued.
        os.waitid(os.P_PID, worker.pid, os.WEXITED | os.WNOWAIT)
        try:
            with ready_worker(worker, local, {}):
                raise AssertionError("accepted readiness from an exited reservation")
        except ValueError as error:
            if str(error) != "worker exited during startup":
                raise


def check_worker_image(pid, expected_worker=WORKER):
    proc = Path("/proc") / str(pid)
    with (proc / "exe").open("rb") as executable:
        fd = executable.fileno()
        if fcntl.fcntl(fd, fcntl.F_GET_SEALS) & image_seals() != image_seals():
            raise ValueError("running worker executable is unsealed")
        if digest(Path(f"/proc/self/fd/{fd}")) != expected_worker:
            raise ValueError("running worker executable differs")
    if (proc / "cmdline").read_bytes() != b"v3_mailbox_worker\0/proc/self/fd/4\0":
        raise ValueError("worker arguments depend on supervisor descriptor allocation")
    # Linux x86-64 AT_EXECFN points into the initial stack.
    auxv = dict(struct.iter_unpack("<QQ", (proc / "auxv").read_bytes()))
    expected = b"/dev/fd/5\0"
    with (proc / "mem").open("rb", buffering=0) as memory:
        if os.pread(memory.fileno(), len(expected), auxv[31]) != expected:
            raise ValueError("kernel-recorded worker executable name differs")
    if (proc / "environ").read_bytes():
        raise ValueError("native worker inherited environment entries")
    for fd in (1, 2):
        device = (proc / "fd" / str(fd)).stat()
        if not stat.S_ISCHR(device.st_mode) or device.st_rdev != os.makedev(1, 3):
            raise ValueError("worker output can reach a supervisor endpoint")
    inherited = {int(fd.name) for fd in (proc / "fd").iterdir() if int(fd.name) > 2}
    if inherited != {3, 4} or (proc / "fd/3").readlink() != (proc / "fd/0").readlink():
        raise ValueError("unexpected descriptor in ready worker")
    image = proc / "fd" / "4"
    with image.open("rb") as stream:
        seals = fcntl.fcntl(stream.fileno(), fcntl.F_GET_SEALS)
        if seals & image_seals() != image_seals() or os.fstat(stream.fileno()).st_size != CHECKPOINT_BYTES:
            raise ValueError("worker checkpoint size or seals differ")
        if digest(Path(f"/proc/self/fd/{stream.fileno()}")) != WEIGHTS:
            raise ValueError("worker inherited different checkpoint bytes")


def exercise(binary, weights, encoder, mode):
    if digest(binary) != WORKER or digest(encoder) != DISPATCH_WORKER:
        raise ValueError("unexpected worker, model, or encoder")
    prompt = "Привет!".encode()
    envelope = subprocess.check_output([encoder, "encode-input"], input=prompt)
    if len(envelope) != 1052:
        raise ValueError("incomplete token envelope")
    local, child = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with local, child, launch_worker(binary, weights, child, WORKER) as proc:
        child.close()
        try:
            with ready_worker(proc, local, {"worker_sha256": WORKER}):
                check_worker_image(proc.pid)
            start = time.monotonic_ns()
            action = PublicGrant(policy("stop" if mode == "stop" else "grant", 10))
            payload = {"short": envelope[:-1], "oversize": envelope + b"x", "invalid": bytes(1052)}.get(mode, envelope)

            def publish(fd, events):
                if os.write(fd, payload) != len(payload):
                    raise ValueError("incomplete admission datagram")

            local.setblocking(False)
            try:
                if mode in ("grant", "stop", "invalid"):
                    action.admit(local, payload)
                else:
                    action.run(local.fileno(), {}, publish)
            except GrantStopped:
                if mode != "stop":
                    raise
            outcome = check_grant(action.record(), start)["outcome"]
            if outcome != ("stop" if mode == "stop" else "accepted"):
                raise ValueError("different admission outcome")
            if mode == "short":
                # A subsequent datagram cannot complete the first packet.
                local.send(b"x")
            if mode in ("grant", "invalid"):
                local.settimeout(300)
                record = local.recv(17)
                if len(record) != 16 or record[:4] != b"V3A1":
                    raise ValueError("incorrect private record framing")
                if mode == "invalid":
                    if record[4:8] != bytes(4):
                        raise ValueError("invalid envelope produced a positive token count")
                elif subprocess.check_output([encoder, "open"], input=record) != "Прив".encode():
                    raise ValueError("incorrect private Qwen answer")
            elif select.select([local], [], [], 0.1)[0]:
                raise ValueError("unexpected response before retirement")
            if proc.poll() is not None:
                raise ValueError("reservation exited before retirement")
            print(f"{mode}: {outcome}, reservation alive at test retirement")
        finally:
            proc.kill()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("service", type=Path)
    parser.add_argument("--exercise", choices=("grant", "stop", "short", "oversize", "invalid"))
    parser.add_argument("--weights", type=Path)
    parser.add_argument("--encoder", type=Path)
    args = parser.parse_args()
    check_checkpoint_handoff()
    check_worker_rejection()
    check_stale_readiness()
    native(args.worker, args.service)
    if args.exercise:
        if args.weights is None or args.encoder is None:
            parser.error("--exercise requires --weights and --encoder")
        exercise(args.worker, args.weights, args.encoder, args.exercise)
