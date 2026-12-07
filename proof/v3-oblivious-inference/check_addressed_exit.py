"""Check the pinned addressed sidecar's decoder, direct output syscall and exit."""
import argparse
import os
import select
import signal
from pathlib import Path
import struct
import socket
import subprocess
import sys
import tempfile
import time
import re

from addressed_reference import ADDRESSED_EXIT, GATED_EXIT, DispatchReceiptReference, REFUSED_EXIT_RECORD, digest, open_exit_helper, sealed_exit_helper
from checkpoint_observer import PUBLICATION_DELAY_NS, ReceiptPublication
from check_sqrt import disassemble
from check_wipe import block
from sidecar_writer_cost import DECODER_COST, FULL_WRITE_SUFFIX, INTERRUPTED_WRITE_COST, SHORT_WRITE_COST


def normalized(body):
    return {pc:(end," ".join(asm.split(" <")[0].split())) for pc,(end,asm) in body.items()}


def check_caller(binary, caller, after, *, gated=False):
    # delivery_call found this return PC by resolving the decode_for_delivery relocation.
    prefix = "17v3_addressed_gate" if gated else "17v3_addressed_exit"
    writer, _, body = disassemble(binary,prefix+"14write_and_exit",kind_expected="t")
    main = normalized(caller)
    b = min(main)
    if gated:
        from check_sidecar_gate import check_caller_frame
        check_caller_frame(binary, main, after)
    else:
        assert after == b+0x113
        block(main,b+0xf9,"lea 0x10(%rsp),%rdi\nlea 0x8(%rsp),%rsi\nlea 0x20(%rsp),%rdx\nmov $0x100,%ecx")
    caller_end = block(main,after,f"""cmp $0x101,%rax
jae {b+(0x14f if gated else 0x134):x}
xor %ecx,%ecx
test %dl,%dl
mov $0x41,%edx
cmove %ecx,%edx
lea {0x40 if gated else 0x20:#x}(%rsp),%rdi
mov %rax,%rsi
call {writer:x}""")
    loop, success, exit_pc = writer+0x10, writer+0x3b, writer+0x3e
    block(normalized(body),writer,f"""mov %edx,%r8d
mov %rsi,%rdx
mov %rdi,%rsi
nopl 0x0(%rax)
mov $0x1,%eax
mov $0x1,%edi
syscall
cmp %rax,%rdx
je {success:x}
cmp $0xfffffffffffffffc,%rax
je {loop:x}
mov $0x4a,%edi
test %rax,%rax
jle {exit_pc:x}
sub %rax,%rdx
jb {exit_pc:x}
add %rax,%rsi
jmp {loop:x}
mov %r8d,%edi
mov $0xe7,%eax
syscall
ud2""")

    # Count from the decoder's return PC to the loop head, then one trip
    # through each audited conditional edge. Linux exit_group does not return.
    def span(start, end):
        return sum(start <= pc < end for pc in body)

    prefix = sum(after <= pc < caller_end for pc in main) + span(writer, loop)
    exit_tail = span(exit_pc, writer + 0x45)
    costs = (
        prefix,
        span(loop, writer + 0x21) + span(success, exit_pc) + exit_tail,
        span(loop, writer + 0x27),
        span(loop, success),
        span(loop, writer + 0x31) + exit_tail,
        span(loop, writer + 0x36) + exit_tail,
    )
    if costs != (13, 8, INTERRUPTED_WRITE_COST, SHORT_WRITE_COST, 12, 14) or sum(costs[:2]) != FULL_WRITE_SUFFIX:
        raise ValueError(f"different sidecar prefix or syscall route counts {costs}")


def check_kernel(path, *, receipt_gate=False):
    # strace's synthetic short result skips the first write. Only its suffix
    # can appear on stdout; the trace binds both attempted buffer lengths.
    for words, injection, counts, status, output in (
            ((0,0,0), None, [0], 65, b""),
            ((1,151643,0), None, [0], 0, b""),
            ((2,0,1), None, [2], 0, b'!"'),
            ((2,0,1), "error=EINTR", [2,2], 0, b'!"'),
            ((2,0,1), "retval=1", [2,1], 0, b'"'),
            ((2,0,1), "retval=0", [2], 74, b""),
            ((0,0,0), "error=EIO", [0], 74, b"")):
        with tempfile.TemporaryDirectory() as tmp:
            trace = Path(tmp)/"syscalls"
            inject = ["-e", f"inject=write:{injection}:when=1"] if injection else []
            result = subprocess.run(["strace","-qq","-o",trace,"-e","trace=write,exit_group",*inject,path],
                                    input=(b"\x01" if receipt_gate else b"")+struct.pack(">4sIII",b"V3A1",*words),
                                    capture_output=True,timeout=15)
            rows = trace.read_text().splitlines()
            widths = [int(re.fullmatch(r'write\(1, .*?, (\d+)\)\s+= .*', row)[1]) for row in rows[:-1]]
            if (widths != counts or not re.fullmatch(rf"exit_group\({status}\)\s+= \?",rows[-1])
                    or (result.returncode,result.stdout,result.stderr) != (status,output,b"")):
                raise ValueError(f"different addressed syscall result for {words} with {injection}")


def check_pending_write(path, stage_bit=None):
    # Delay return to userspace after a real write. Only the enrolled helper
    # opens the FIFO for writing, so its death supplies the final close.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        fifo = root / "output"
        os.mkfifo(fifo)
        with open(root / "input", "w+b") as source, os.fdopen(
                os.open(fifo, os.O_RDONLY | os.O_NONBLOCK), "rb", buffering=0) as reader:
            source.write(struct.pack(">4sIII", b"V3A1", 2, 0, 1))
            source.seek(0)
            cmd = ["strace", "-ff", "-o", str(root / "trace"), "-e", "trace=write,exit_group",
                   "-e", "inject=write:delay_exit=2s:when=1", "sh", "-c",
                   'exec "$1" > "$2"', "sidecar", str(path.resolve()), str(fifo)]
            with subprocess.Popen(cmd, stdin=source, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE) as proc:
                poll = select.poll()
                poll.register(reader, select.POLLIN)
                if poll.poll(5000) != [(reader.fileno(), select.POLLIN)]:
                    raise ValueError("missing live sidecar prefix before writer close")
                if stage_bit is None and reader.read(1) != b"!":
                    raise ValueError("different sidecar prefix before final close")
                trace, = root.glob("trace.*")
                pid = int(trace.suffix[1:])
                handle = os.pidfd_open(pid)
                try:
                    if not Path(f"/proc/{pid}/exe").samefile(path):
                        raise ValueError("live writer differs from enrolled helper")
                    signal.pidfd_send_signal(handle, signal.SIGKILL)
                    proc.wait(timeout=6)
                finally:
                    os.close(handle)
            if stage_bit is None:
                if reader.read(1) != b'"' or reader.read(1) != b"":
                    raise ValueError("sidecar death changed the accepted suffix or EOF")
            else:
                from staged_dispatch import StagedDispatch
                receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                receipt.publish(bytes([stage_bit]), time.monotonic_ns() - PUBLICATION_DELAY_NS)
                with StagedDispatch(time.monotonic_ns() - 2 * 10**9, reader, receipt=receipt,
                                    receipt_deadline=time.monotonic() + 5, read_after_close=True) as stage:
                    if stage_bit:
                        _, events = stage.finish()
                        if events["bytes"] != 2 or stage.reader.read() != b'!"':
                            raise ValueError("staged output lost the pending write")
                    else:
                        try:
                            stage.finish()
                        except ValueError as exc:
                            if str(exc) != "positive staged bytes require a positive receipt":
                                raise
                        else:
                            raise ValueError("unqualified staged output after writer death")
                        if stage.reader.read() != b"":
                            raise ValueError("unqualified bytes after writer death")
            rows = trace.read_text().splitlines()
            if (not any(re.fullmatch(r'write\(1, .*?, 2\)\s+= 2 \(DELAYED\)', row) for row in rows)
                    or any(row.startswith("exit_group(") for row in rows)
                    or "+++ killed by SIGKILL +++" not in rows):
                raise ValueError(f"unexpected stopped sidecar trace {rows}")


def check_slot_handoff(path, *, gated=False):
    pin = GATED_EXIT if gated else ADDRESSED_EXIT
    sender = """
import socket, sys
bit = sys.stdin.buffer.read(1)
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as port:
    port.sendto(bit, sys.argv[1])
sys.exit(int(bit == bytes(1)))
"""
    for words, expected in [((0,0,0),None), ((2,151669,0),None), ((1,151643,0),b""),
                            ((2,0,1),b'!"'), ((2,56940,56940),b" "*256)]:
        record = struct.pack(">4sIII", b"V3A1", *words)
        for positive in (False, True):
            with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as output, open_exit_helper(path,output,pin=pin) as child:
                observer = DispatchReceiptReference(Path(tmp)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
                try:
                    observer.addressed_exit_pin = pin
                    observer.decoder_child = child
                    observer.addressed_exit_helper = path
                    observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
                    observer.use_sender_exit_read_set(both_receipts=True)
                    observer.receipt = "ab"*32
                    observer.forwarded_or_closed.set()
                    observer.ready_record = observer.sidecar_snapshot = record
                    observer.authorized = int(positive)
                    with subprocess.Popen([sys.executable, "-c", sender, str(observer.path)],
                                          stdin=observer.client_end) as client:
                        # The client waits for the fixture bit on its enrolled stdin.
                        observer.child = client
                        try:
                            observer.enroll_client(client.pid)
                            observer.port.sendall(bytes([positive]))
                            observer.receive()
                        finally:
                            observer.port.shutdown(socket.SHUT_WR)
                    observer.consume_announced()
                    assert observer.joined_slot is None and observer.sidecar_slot_times is not None
                    output.seek(0)
                    present = positive and expected is not None
                    assert observer.private_text_present == present
                    assert output.read() == (expected if present else b"")
                    assert child.returncode == (0 if present else 65)
                    completion = observer.sidecar_completion
                    assert completion.positive == positive and completion.status == child.returncode
                    assert completion.record is (record if positive or gated else REFUSED_EXIT_RECORD)
                    assert completion.taken <= completion.begin <= completion.end
                finally:
                    observer.decoder_child = None
                    observer.__exit__(None,None,None)


def check(path):
    from check_reply_output import check as check_reply
    if digest(path) != ADDRESSED_EXIT:
        raise ValueError("different addressed exit helper")
    steps = check_reply(path)
    if steps != DECODER_COST:
        raise ValueError("different addressed decoder instruction count")
    check_slot_handoff(path)
    # After setup, launching either outcome needs only the sealed descriptor.
    with tempfile.TemporaryDirectory() as tmp, sealed_exit_helper(path) as fd:
        missing = Path(tmp)/"removed-image"
        for record, output, status in [(REFUSED_EXIT_RECORD, b"", 65),
                                       (struct.pack(">4sIII", b"V3A1", 2, 0, 1), b'!"', 0)]:
            with open_exit_helper(missing, sealed_fd=fd) as child:
                assert child.communicate(record, timeout=15) == (output, b"") and child.returncode == status
    with open_exit_helper(path) as child:
        assert child.communicate(b"short", timeout=15) == (b"",b"") and child.returncode == 74
    check_kernel(path)
    for stage_bit in (None, 0, 1):
        check_pending_write(path, stage_bit)
    return steps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper",type=Path)
    steps = check(parser.parse_args().helper)
    print(f"{steps:,} decoder instructions, {steps + FULL_WRITE_SUFFIX:,} through exit on one complete write")
