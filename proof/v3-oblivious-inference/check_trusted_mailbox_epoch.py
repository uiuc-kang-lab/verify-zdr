"""Check the linked local admission cue, receipt latch, and an archived epoch."""
import argparse
import errno
from datetime import datetime
import json
import os
import select
import threading
from pathlib import Path
import subprocess
import socket
import signal
import time
from contextlib import ExitStack
from tempfile import TemporaryDirectory
from unittest.mock import patch

from addressed_reference import WEIGHTS, digest
from capture_mailbox_transport import capture, check_completed_retirement, forward_grant, retire_after_eof, retirement_commands
from public_grant import PublicGrant, policy, stopped_offer
from check_cache import instructions
from check_client_receipt import transfer
from check_timed_poll import dominates
from check_wipe import block
from compare_response_decoder import Image
from development_profiles import DISPATCH_REAL, SEPARATE_DEADLINES_POLICY
from mailbox_shadow import await_grant, public_hello_request, shadow_envelope, shadow_record
from public_grant import check as grant
from replay_session import NAMES, VERIFIER, WIDTHS, read_frames
from scheduled_retirement import OFFSET_NS
from standby_worker import DISPATCH_WORKER
from trusted_mailbox_epoch import CLIENT, FIXED_INPUT_CLIENTS, FIXED_STACK_WORKER, PREPARED_CLIENT, PROMPT_ENCODER, SHARED_CLIENT, SHARED_ENCODERS, WORKER, ReceiptSlot, retirement, collect, start_encoder, write_answer


def cue(client):
    image = Image(client, CLIENT)
    code = instructions(client, image.names[0x5bdb40], "t")
    block(code, 0x5bdd92, "call 5bb2d0\ncmp $0xff,%al\nje 5be353")
    block(code, 0x5be353, """call *0x424337(%rip)
movl $0x0,0x218(%rsp)
lea 0xe0(%rsp),%rdi
lea 0x218(%rsp),%rsi
call *0x42431e(%rip)
cmpl $0x1,0xe0(%rsp)
jne 5be458""")
    block(code, 0x5be458, """mov 0xe4(%rsp),%eax
mov %eax,0x5d0(%rsp)
lea -0x510a3d(%rip),%rsi
lea 0x5d0(%rsp),%rdi
mov $0x1,%edx
call 5bf150""")
    for slot, suffix in ((0x9e2690, "5stdin"), (0x9e2698, "18try_clone_to_owned")):
        if not image.names[image.slots[slot]].endswith(suffix):
            raise ValueError("different epoch descriptor")
    if ("11write_frame" not in image.names[0x5bb2d0] or "5Write9write_all" not in image.names[0x5bf150]
            or image.data(".rodata", code[0x5be466][0]-0x510a3d, 1) != b"A"):
        raise ValueError("different frame writer or admission cue")
    dominates(code, 0x5be47a, (0x5bdd99, 0x5be353))
    dominates(code, 0x5be47a, (0x5be382, 0x5be458))
    print("client cue requires request-frame success and local descriptor acquisition")


def request_transfer(client, z3):
    image = Image(client, CLIENT)
    code = instructions(client, image.names[0x5bdb40], "t")
    block(code, 0x5bdd7b, """add $0x1d,%rbx
mov (%rsp),%rsi
add $0x4,%rsi
lea 0x68(%rsp),%rdi
mov %rbx,%rdx
mov %rbx,%rcx
call 5bb2d0""")
    frame_writer(image, z3, 0x5bb2d0, 0x427436, 0x427427, (1081,))


def frame_writer(image, z3, entry, write_disp, step_disp, body_lengths):
    writer = instructions(image.path, image.names[entry], "t")
    write_slot = entry + 0x4a + write_disp
    step_slot = entry + 0x51 + step_disp
    block(writer, entry + 0xe, f"""mov %rsi,0x10(%rsp)
lea -0x1(%rdx),%rax
cmp %rcx,%rax
setae %al
mov %rdx,%rcx
shr $0x20,%rcx
setne %cl
or %al,%cl
mov $0x4,%bpl
jne {entry + 0xee:x}
mov %rdx,%rbx
mov %ebx,%eax
bswap %eax
mov %eax,0xc(%rsp)
mov (%rdi),%r15
xor %r14d,%r14d
mov {write_disp:#x}(%rip),%r12
mov {step_disp:#x}(%rip),%r13
mov $0x3,%bpl
jmp {entry + 0x70:x}""")
    if ("9TcpStream" not in image.names[image.slots[write_slot]] or
            "5Write5write" not in image.names[image.slots[write_slot]] or
            not image.names[image.slots[step_slot]].endswith("7io_step")):
        raise ValueError("different TCP write adapter")
    block(writer, entry + 0xa2, f"test %rbx,%rbx\nje {entry + 0xeb:x}\nxor %r14d,%r14d\njmp {entry + 0xbb:x}")
    block(writer, entry + 0xeb, """mov $0xff,%bpl
mov %ebp,%eax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    calls = "call *%r12\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13"
    transfer(writer, z3, 4, entry + 0x70, entry + 0x83, entry + 0x60, entry + 0xa2, entry + 0xee,
             "%r14", {"%r15": "stream", "%rsp": "base"}, calls, base_offset=12)
    for length in body_lengths:
        transfer(writer, z3, length, entry + 0xbb, entry + 0xcd, entry + 0xb0, entry + 0xeb, entry + 0xee,
                 "%r14", {"%r15": "stream", "0x10(%rsp)": "base", "%rbx": "size"}, calls)
        print(f"verified the four-byte frame header and {length}-byte body cursor")


def receipt_transfer(client, z3):
    image = Image(client, CLIENT)
    receipt = instructions(client, image.names[0x5bb7c0], "t")
    body = instructions(client, image.names[0x5b6120], "t")
    block(receipt, 0x5bb948, """lea 0x28(%rsp),%rdi
mov 0x10(%rsp),%rsi
mov %rbx,%rdx
call *0x426ebd(%rip)
movl $0x20000000,0x1c(%rsp)
mov 0x20(%rsp),%rax
mov (%rax),%r15
xor %r12d,%r12d
mov 0x426ddb(%rip),%r13
mov 0x426dcc(%rip),%rbp
jmp 5bb98e""")
    if not image.names[image.slots[0x9e2818]].endswith("6sha256"):
        raise ValueError("different receipt hash")
    transfer(receipt, z3, 4, 0x5bb98e, 0x5bb9a1, 0x5bb97e, 0x5bb9bf, 0x5bba32,
             "%r12", {"%r15": "stream", "%rsp": "base"},
             "call *%r13\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%rbp", base_offset=0x1c)
    block(receipt, 0x5bb9bf, """lea 0x28(%rsp),%rsi
mov $0x20,%edx
mov 0x20(%rsp),%rdi
call 5b6120
test %al,%al
je 5bba32
mov $0x1,%eax
jmp 5bba20""")
    block(body, 0x5b6132, """mov %rdx,%r14
mov %rsi,%r15
mov (%rdi),%r12
xor %r13d,%r13d
mov 0x42c60b(%rip),%rbp
mov 0x42c5fc(%rip),%rbx
jmp 5b615b""")
    transfer(body, z3, 32, 0x5b615b, 0x5b6168, 0x5b6150, 0x5b6184, 0x5b6188,
             "%r13", {"%r12": "stream", "%r15": "base", "%r14": "size"},
             "call *%rbp\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%rbx")
    block(body, 0x5b6184, "mov $0x1,%al\njmp 5b618a\nxor %eax,%eax")
    print("receipt success requires the full four-byte header and 32-byte digest")


def check_owner_cut(owner):
    """Replay the protected slot projection on a completed, registered epoch."""
    cut = owner["deadline_ns"]
    registered = owner["registered_sample_ns"]
    query = owner["cutoff_query_ns"]
    if not (owner["request_cue_ns"] <= registered < cut <= query <= owner["joined_ns"]):
        raise ValueError("record registration or cutoff query outside the owner epoch")
    # Only occupancy enters this projection. The digest and signed offer are
    # validated separately by the enclosing replay.
    marker = b"V3A1" + bytes(12)
    slot = ReceiptSlot(cut)
    if not slot.register(marker, registered):
        raise ValueError("recorded owner registration rejected by slot")
    ticket = owner["ticket"]
    if type(ticket) is not int or ticket not in (0,1):
        raise ValueError("invalid local ticket")
    reply = slot.cutoff(bytes([ticket]),query)
    selected = slot.take_joined_record(owner["client_exit"]) is not None
    if owner["bit"] != reply[0] or owner["selected"] is not selected:
        raise ValueError("owner cutoff or private selection differs from recorded registration")
    return cut-registered


def controls():
    record = b"V3A1" + bytes(12)
    for registered in (99, 100, 101):
        for ticket in (0, 1):
            for status in (0, 1):
                slot = ReceiptSlot(100)
                slot.register(record, registered)
                expected = int(ticket == 1 and registered < 100)
                assert slot.cutoff(bytes([ticket]), 100) == bytes([expected])
                assert slot.take_joined_record(status) == (record if expected and status == 0 else None)
                assert slot.take_joined_record(0) is None
                try:
                    slot.cutoff(b"\x01", 101)
                except ValueError:
                    pass
                else:
                    raise AssertionError("repeated cutoff")
    # A rejected early query must leave the genuine on-time opportunity open.
    early = ReceiptSlot(100)
    early.register(record, 99)
    try:
        early.cutoff(b"\x00", 99)
    except ValueError:
        pass
    else:
        raise AssertionError("premature cutoff")
    assert early.cutoff(b"\x01", 100) == b"\x01"
    early.register(b"V3A1" + bytes([1]) * 12, 101)
    assert early.take_joined_record(0) == record
    missed = ReceiptSlot(100)
    assert missed.cutoff(b"\x01", 100) == b"\x00"
    missed.register(record, 101)
    assert missed.take_joined_record(0) is None
    print("strict cutoff, matching ticket, final miss and successful join checked")


def recipient_writes():
    from unittest.mock import Mock

    body = "Прив".encode()
    for ends in ((1, 3, len(body)), (len(body),), ()):
        answer = body if ends else b""
        stream = Mock()
        offsets = (0,) + ends
        stream.write.side_effect = [InterruptedError()] + [
            end - start for start, end in zip(offsets, ends)]
        write_answer(stream, answer)
        attempted = [bytes(call.args[0]) for call in stream.write.call_args_list]
        assert attempted == ([answer] + [answer[start:] for start in offsets[:-1]] if ends else [])
        stream.flush.assert_called_once_with()

    for terminal in (0, None, BrokenPipeError()):
        stream = Mock()
        stream.write.side_effect = [3, terminal]
        try:
            write_answer(stream, body)
        except OSError:
            pass
        else:
            raise AssertionError("incomplete recipient write reported success")
        assert bytes(stream.write.call_args_list[-1].args[0]) == body[3:]
        stream.flush.assert_not_called()
    stream = Mock()
    stream.write.return_value = len(body)
    stream.flush.side_effect = BrokenPipeError()
    try:
        write_answer(stream, body)
    except BrokenPipeError:
        pass
    else:
        raise AssertionError("recipient flush failure reported success")
    stream.write.assert_called_once()
    print("ordered recipient writes, interruptions, zero progress, empty answer and flush failure checked")


def recipient_pipe():
    from check_private_pipe import check_metadata, check_read
    body = bytes(range(256)) * 4
    for size in range(len(body) + 1):
        reader, writer = os.pipe2(os.O_NONBLOCK)
        with os.fdopen(reader, "rb", buffering=0), os.fdopen(writer, "wb", buffering=0) as stream:
            assert os.fpathconf(writer, "PC_PIPE_BUF") >= len(body)
            check_read(reader, 1, None)
            write_answer(stream, body[:size])
            check_metadata(reader, size, False)
            split = size // 2
            check_read(reader, split, body[:split])
            stream.close()
            check_metadata(reader, size - split, True)
            check_read(reader, 1024, body[split:size])
            check_read(reader, 1, b"")
    reader, writer = os.pipe2(os.O_NONBLOCK)
    with os.fdopen(reader, "rb", buffering=0), os.fdopen(writer, "wb", buffering=0) as stream:
        count = 0
        while True:
            try:
                count += os.write(writer, bytes(4096))
            except BlockingIOError:
                break
        try:
            write_answer(stream, body)
        except OSError:
            pass
        else:
            raise AssertionError("full pipe accepted an answer")
        check_metadata(reader, count, False)
    print("raw recipient pipe reads, byte counts and hangup checked for all widths 0 through 1024")


def recipient_before_write_return():
    from unittest.mock import Mock
    from check_private_pipe import check_metadata, check_read

    body = bytes(range(256)) * 4
    for size in (1, 2, 8, len(body)):
        answer = body[:size]
        reader, writer = os.pipe2(os.O_NONBLOCK)
        with os.fdopen(reader, "rb", buffering=0), os.fdopen(writer, "wb", buffering=0) as output:
            assert os.fpathconf(writer, "PC_PIPE_BUF") >= size
            stream = Mock(wraps=output)

            def observed_write(data):
                check_metadata(reader, 0, False)
                check_read(reader, 1, None)
                n = output.write(data)
                check_metadata(reader, size, False)
                check_read(reader, 0, b"")
                first = max(1, size // 2)
                check_read(reader, first, answer[:first])
                check_metadata(reader, size - first, False)
                if first < size:
                    check_read(reader, size, answer[first:])
                check_read(reader, 1, None)
                return n

            stream.write.side_effect = observed_write
            write_answer(stream, answer)
            stream.write.assert_called_once()
            stream.flush.assert_called_once_with()
    print("recipient probes before the application writer recovered the kernel byte count checked")


def relay_grant_control():
    for stopped in (False, True):
        read_fd, command = os.pipe()
        with os.fdopen(command, "wb", buffering=0) as channel:
            observation = PublicGrant(policy("grant", 0))
            times = {}
            request = time.monotonic_ns()
            if stopped:
                os.close(read_fd)
                try:
                    forward_grant(channel.fileno(), times, observation)
                except BrokenPipeError:
                    pass
                else:
                    raise AssertionError("closed grant peer accepted a command")
            else:
                with os.fdopen(read_fd, "rb", buffering=0) as peer:
                    forward_grant(channel.fileno(), times, observation)
                    assert peer.read(1) == b"\x01"
            record = observation.record()
            result = grant(record, request)
            assert result["outcome"] == ("write_error" if stopped else "accepted")
            if stopped:
                assert record["host"][-1]["value"] == errno.EPIPE
            assert record["host"][0]["at_ns"] <= times["grant_write_ns"] <= record["host"][-1]["at_ns"]


def relay_retirement_control():
    # Drive the ordinary pre-request EOF path and both post-EOF failure cases.
    for mode in ("stalled shutdown", "failed shutdown", "closed retirement pipe", "truncated frame"):
        with ExitStack() as stack:
            folder = Path(stack.enter_context(TemporaryDirectory()))
            read_fd, command = os.pipe2(os.O_NONBLOCK)
            if mode == "closed retirement pipe":
                os.close(read_fd)
            else:
                stack.callback(os.close, read_fd)
            stack.callback(os.close, command)

            class RelaySocket(socket.socket):
                def shutdown(self, how):
                    if mode == "failed shutdown":
                        raise ConnectionResetError("relay closed after public EOF")
                    if mode == "closed retirement pipe":
                        return super().shutdown(how)
                    if not select.select([read_fd], [], [], 5)[0]:
                        raise AssertionError("relay shutdown held up retirement")
                    super().shutdown(how)

            listener = stack.enter_context(socket.socket())
            listener.bind(("127.0.0.1", 0))
            listener.listen(1)
            client = stack.enter_context(socket.create_connection(listener.getsockname()))
            relay, peer = socket.socketpair()
            stack.enter_context(peer)
            wrapped = stack.enter_context(RelaySocket(fileno=relay.detach()))
            for i, (size, _) in enumerate(WIDTHS[:4]):
                source = peer if i % 2 else client
                source.sendall(size.to_bytes(4, "big") + bytes(size))
            if mode == "truncated frame":
                client.sendall(b"x")
            client.shutdown(socket.SHUT_WR)
            with patch("capture_mailbox_transport.socket.create_connection", return_value=wrapped):
                try:
                    capture(listener, None, command, folder, allow_pre_request_eof=True)
                except BrokenPipeError:
                    assert mode == "closed retirement pipe"
                except ConnectionResetError:
                    assert mode == "failed shutdown"
                except EOFError:
                    assert mode == "truncated frame"
                else:
                    assert mode == "stalled shutdown"
            trace = json.loads((folder / "transport.json").read_bytes())
            assert not retirement_commands({k: v for k, v in trace.items() if k != "retire_return"})
            commands = retirement_commands(trace)
            if mode == "closed retirement pipe":
                assert not commands and trace["retire_return"]["errno"] == errno.EPIPE
            elif mode == "truncated frame":
                assert not commands and "retire_return" not in trace
                assert "public_eof_ns" not in trace and "retire_write_ns" not in trace
                assert not select.select([read_fd], [], [], 0)[0]
            else:
                assert commands == [dict(kind="retirement_accepted", observed_ns=trace["retire_return"]["observed_ns"])]
                assert os.read(read_fd, 3) == b"\x03\x02"
                assert trace["retire_write_ns"] >= trace["public_eof_ns"] + OFFSET_NS
    print("public EOF retirement survived stalled and failed relay shutdown")


def retirement_pending_return():
    # The supervisor receives the first byte while the collector is held
    # before publishing its return. The normal kill must wait for confirmation.
    read_fd, command = os.pipe()
    with os.fdopen(read_fd, "rb", buffering=0) as reader, os.fdopen(command, "wb", buffering=0) as writer:
        resume = threading.Event()
        prepared = threading.Event()
        write = os.write
        read = os.read

        def held_write(fd, body):
            count = write(fd, body)
            if body == b"\x03" and not resume.wait(5):
                raise TimeoutError("retirement return observation stalled")
            return count

        def observed_read(fd, n):
            result = read(fd, n)
            if fd == reader.fileno() and result == b"\x03":
                prepared.set()
            return result

        trace = {"public_eof_ns": time.monotonic_ns()}
        events = {}
        with subprocess.Popen(["sleep", "60"]) as worker:
            with patch("trusted_mailbox_epoch.os.read", observed_read), retirement(worker, reader.fileno(), events, require_confirmation=True):
                with patch("capture_mailbox_transport.os.write", held_write), retire_after_eof(writer.fileno(), trace) as anchor:
                    anchor.set_result(trace["public_eof_ns"])
                    try:
                        assert prepared.wait(5) and not retirement_commands(trace)
                        assert worker.poll() is None and "retirement_entry_ns" not in events
                    finally:
                        resume.set()
        check_completed_retirement(trace, require_return=True)
        assert events["worker_exit_status"] == -signal.SIGKILL
        assert trace["retire_return"]["observed_ns"] <= trace["confirm_write_ns"] <= events["retirement_entry_ns"]


def retirement_byte_order():
    # At the next read entry the supervisor has already processed all the
    # supplied invalid bytes. No timeout or inferred scheduling order is used.
    prefix = bytes([2, 3, 0, 2, 255, 2])
    read_fd, command = os.pipe()
    waiting = threading.Event()
    reads = 0
    read = os.read
    def observe(fd, count):
        nonlocal reads
        if fd == read_fd:
            if reads == len(prefix):
                waiting.set()
            reads += 1
        return read(fd, count)

    events = {}
    with os.fdopen(read_fd, "rb") as reader, os.fdopen(command, "wb", buffering=0) as writer:
        with subprocess.Popen(["sleep", "60"]) as worker:
            with patch("trusted_mailbox_epoch.os.read", observe), retirement(
                    worker, reader.fileno(), events, require_confirmation=True):
                try:
                    writer.write(prefix)
                    assert waiting.wait(5) and worker.poll() is None
                    assert "retirement_entry_ns" not in events
                    writer.write(b"\x03\x02")
                finally:
                    writer.close()
        assert events["worker_exit_status"] == -signal.SIGKILL and "retirement_command_ns" in events


def retirement_confirmation_loss():
    read_fd, command = os.pipe()
    events = {}
    with os.fdopen(read_fd, "rb", buffering=0) as reader, subprocess.Popen(["sleep", "60"]) as worker:
        try:
            with retirement(worker, reader.fileno(), events, require_confirmation=True):
                with os.fdopen(command, "wb", buffering=0) as writer:
                    writer.write(b"\x03")
        except ValueError as error:
            assert str(error) == "missing public retirement command"
        else:
            raise AssertionError("control loss authorized normal retirement")
        assert "retirement_command_ns" not in events
        assert events["worker_exit_status"] == -signal.SIGKILL
        assert (events["retirement_prepare_seen_ns"] <= events["retirement_channel_end_ns"]
                <= events["emergency_entry_ns"] <= events["emergency_signal_return_ns"] <= events["worker_exit_seen_ns"])


def retirement_lost_after_exit():
    read_fd, write_fd = os.pipe()
    os.close(write_fd)
    events = {}
    with os.fdopen(read_fd, "rb") as reader, subprocess.Popen(["true"]) as worker:
        with os.fdopen(os.pidfd_open(worker.pid), "rb") as handle:
            assert worker.wait(timeout=5) == 0
            try:
                with retirement(worker, reader.fileno(), events, require_confirmation=True, worker_pidfd=handle.fileno()):
                    pass
            except ValueError as error:
                assert str(error) == "missing public retirement command"
            else:
                raise AssertionError("channel loss without a command succeeded")
    assert (events["retirement_channel_end_ns"] <= events["emergency_entry_ns"]
            <= events["emergency_signal_missing_ns"] <= events["worker_exit_seen_ns"])
    assert events["worker_exit_status"] == 0
    assert {"emergency_signal_return_ns", "retirement_command_ns", "retirement_entry_ns"}.isdisjoint(events)


def retirement_after_exit():
    # Reap only after pinning the identity. A successful Popen.kill() return
    # here used to look identical to an accepted signal against a live worker.
    events = {}
    read_fd, write_fd = os.pipe()
    with os.fdopen(read_fd, "rb") as reader, os.fdopen(write_fd, "wb", buffering=0) as writer:
        with subprocess.Popen(["true"]) as worker, os.fdopen(os.pidfd_open(worker.pid), "rb") as handle:
            assert worker.wait(timeout=5) == 0
            with retirement(worker, reader.fileno(), events, require_confirmation=True, worker_pidfd=handle.fileno()):
                writer.write(b"\x03\x02")
    assert "retirement_command_ns" not in events and events["worker_exit_status"] == 0
    assert events["retirement_entry_ns"] <= events["retirement_signal_missing_ns"] <= events["worker_exit_seen_ns"]


def retirement_after_unreaped_exit():
    # Linux can accept a signal for an exited, unreaped process. Its
    # independently observed wait status must retain its original cause.
    events = {}
    read_fd, write_fd = os.pipe()
    with os.fdopen(read_fd, "rb") as reader, os.fdopen(write_fd, "wb", buffering=0) as writer:
        with subprocess.Popen(["true"]) as worker, os.fdopen(os.pidfd_open(worker.pid), "rb") as handle:
            assert select.select([handle], [], [], 5)[0]
            with retirement(worker, reader.fileno(), events, require_confirmation=True, worker_pidfd=handle.fileno()):
                writer.write(b"\x03\x02")
    assert "retirement_command_ns" in events and events["worker_exit_status"] == 0
    assert "retirement_signal_missing_ns" not in events


def retirement_recovery_control():
    for fail_fallback in (False, True):
        events = {}
        read_fd, write_fd = os.pipe()
        with os.fdopen(read_fd, "rb") as reader, os.fdopen(write_fd, "wb", buffering=0) as writer:
            with subprocess.Popen(["sleep", "60"]) as worker:
                first = OSError(errno.EINVAL, "injected pidfd failure")
                second = PermissionError(errno.EPERM, "injected fallback failure")
                try:
                    with patch("trusted_mailbox_epoch.signal.pidfd_send_signal", side_effect=first) as send:
                        with patch.object(worker, "kill", side_effect=second if fail_fallback else worker.kill) as kill:
                            try:
                                with retirement(worker, reader.fileno(), events, require_confirmation=True):
                                    writer.write(b"\x03\x02")
                            except OSError as error:
                                if fail_fallback:
                                    assert error is second and error.__cause__ is first
                                else:
                                    assert error is first
                            else:
                                raise AssertionError("signal failure did not reach the caller")
                            assert send.call_count == kill.call_count == 1
                    assert events["retirement_signal_error"]["errno"] == errno.EINVAL
                    assert events["retirement_signal_error"]["observed_ns"] <= events["retirement_recovery_entry_ns"]
                    if fail_fallback:
                        assert events["retirement_recovery_error"]["errno"] == errno.EPERM
                        assert "worker_exit_seen_ns" not in events and worker.poll() is None
                    else:
                        assert events["retirement_recovery_return_ns"] <= events["worker_exit_seen_ns"]
                        assert events["worker_exit_status"] == -signal.SIGKILL
                finally:
                    worker.kill()


def retirement_control():
    # Hold the retirement writer open while private delivery fails. Cleanup
    # must still use the public command, and reap only its own reservation.
    read_fd, command = os.pipe()
    failed, finished = threading.Event(), threading.Event()
    with subprocess.Popen(["sleep", "60"]) as process:
        events = {}

        def private_failure():
            try:
                with retirement(process, read_fd, events):
                    failed.set()
                    raise RuntimeError("test private failure")
            except RuntimeError:
                finished.set()

        thread = threading.Thread(target=private_failure)
        thread.start()
        try:
            assert failed.wait(5)
            assert not finished.wait(0.05) and process.poll() is None
            os.write(command, b"\x02")
            assert finished.wait(5)
            assert process.wait(timeout=5) == events["worker_exit_status"] == -signal.SIGKILL
            assert events["retirement_command_ns"] <= events["worker_exit_seen_ns"]
        finally:
            os.close(command)
            thread.join()
            os.close(read_fd)
            process.kill()
    print("private failure retained the reservation through the public command")


def shadow_exit_control():
    body = b"V3A1" + bytes(12)
    for queued, exited in ((True, False), (True, True), (False, True)):
        with ExitStack() as stack:
            owner, sender = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
            stack.enter_context(owner)
            stack.enter_context(sender)
            child = stack.enter_context(subprocess.Popen(["sleep", "5"], stdin=sender))
            stack.callback(child.kill)
            pidfd = os.pidfd_open(child.pid)
            stack.callback(os.close, pidfd)
            if queued:
                sender.send(body)
            sender.close()
            if exited:
                child.kill()
                child.wait()
            assert shadow_record(owner, pidfd) == (body if queued else None)
    print("shadow owner preserves queued records and completes an empty mailbox on worker exit")


def prepared_shadow_controls():
    body = public_hello_request()
    for command, exited in ((b"", False), (b"\x00", False), (b"\x01", True), (b"\x01", False)):
        with ExitStack() as stack:
            mailbox, worker = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)]
            host, peer = [stack.enter_context(s) for s in socket.socketpair()]
            exit_fd, retirement = [stack.enter_context(s) for s in socket.socketpair()]
            if command:
                peer.sendall(command)
            peer.shutdown(socket.SHUT_WR)
            if exited:
                retirement.sendall(b"X")
            if command == b"\x01" and not exited:
                worker.send(b"V3A1" + bytes(12))
            events = {}
            # Any attempted encoder launch fails the control.
            await_grant(mailbox,host.fileno(),exit_fd.fileno(),"/absent/v3-encoder",body,events)
            if command == b"\x01" and not exited:
                assert worker.recv(1053,socket.MSG_DONTWAIT) == body
                assert grant(events["public_grant"],events["host_decision_ns"])["outcome"] == "accepted"
                assert "record_seen_ns" in events
            else:
                assert "public_grant" not in events and events.get("host_granted",False) is False
            assert not select.select([worker],[],[],0)[0]
    # Backpressure can defeat a locally received host grant. The owner records
    # the send error and the peer can drain only the pre-existing packets.
    with ExitStack() as stack:
        mailbox, worker = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)]
        host, peer = [stack.enter_context(s) for s in socket.socketpair()]
        exit_fd, _ = [stack.enter_context(s) for s in socket.socketpair()]
        queued = 0
        filler = bytes(len(body))
        while True:
            try:
                mailbox.send(filler, socket.MSG_DONTWAIT)
            except BlockingIOError:
                break
            queued += 1
        assert queued > 0
        peer.sendall(b"\x01")
        events = {}
        await_grant(mailbox,host.fileno(),exit_fd.fileno(),"/absent/v3-encoder",body,events)
        record = events["public_grant"]
        assert events["host_granted"] and "record_seen_ns" not in events
        assert grant(record,events["host_decision_ns"])["outcome"] == "write_error"
        assert record["host"][-1]["value"] in (errno.EAGAIN, errno.EWOULDBLOCK)
        for _ in range(queued):
            assert worker.recv(1053,socket.MSG_DONTWAIT) == filler
        assert not select.select([worker],[],[],0)[0]
    print("prepared request controls passed for grant, refusal, EOF, observed worker exit and mailbox backpressure")


def two_cues(encoder, first, decision, stalled=False, full=False, retire=False):
    with ExitStack() as stack:
        own, ticket = [stack.enter_context(s) for s in socket.socketpair()]
        mailbox, worker = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)]
        if full:
            mailbox.setblocking(False)
            while True:
                try:
                    mailbox.send(bytes(1052))
                except BlockingIOError:
                    break
            mailbox.settimeout(60)  # Startup configuration in run_epoch.
        grant_fd, control = os.pipe()
        stack.callback(os.close, grant_fd)
        stack.callback(os.close, control)
        read_fd, writer = os.pipe()
        source = stack.enter_context(os.fdopen(read_fd, "rb"))
        if stalled:
            stack.callback(os.close, writer)
        else:
            with os.fdopen(writer, "wb") as f:
                f.write(b"hello")
        child = stack.enter_context(subprocess.Popen(["sleep", "60"]))
        deadline = time.monotonic_ns() + 1_000_000_000
        slot, events, errors = ReceiptSlot(deadline), {}, []
        worker_exit_fd = None
        if retire:
            from unittest.mock import patch
            reserved = stack.enter_context(subprocess.Popen(["sleep", "60"]))
            stack.callback(reserved.kill)
            worker_exit_fd = os.pidfd_open(reserved.pid)
            stack.callback(os.close, worker_exit_fd)
            started = threading.Event()
            encoders = []

            def observed_start(*args):
                process = start_encoder(*args)
                encoders.append(process)
                started.set()
                return process

            stack.enter_context(patch("trusted_mailbox_epoch.start_encoder", observed_start))

        def run():
            try:
                collect(child, own, mailbox, encoder, source, grant_fd, slot, events, worker_exit_fd)
            except BaseException as exc:
                errors.append(exc)

        thread = threading.Thread(target=run)
        thread.start()
        try:
            if decision != b"\x01" or full or stalled:
                worker.send(b"V3A1" + bytes(12))
            if first == "client":
                ticket.sendall(b"A")
            else:
                os.write(control, decision)
            if full:
                time.sleep(0.05)  # Keep the receive queue full.
            else:
                worker.settimeout(0.05)
                try:
                    worker.recv(1053)
                except socket.timeout:
                    pass
                else:
                    raise AssertionError("one cue authorized work")
            if first == "client":
                os.write(control, decision)
            else:
                ticket.sendall(b"A")
            ready = decision == b"\x01" and not stalled and not full
            if ready:
                worker.settimeout(0.8)
                assert len(worker.recv(1053)) == 1052
                worker.send(b"V3A1" + bytes(12))
            if retire:
                assert started.wait(1)
                reserved.kill()
                if stalled:
                    assert encoders[0].wait(timeout=1) == -signal.SIGKILL
            time.sleep(max(0, deadline - time.monotonic_ns()) / 1e9)
            ticket.sendall(b"\x01")
            ticket.settimeout(2)
            assert ticket.recv(1) == bytes([int(ready)])
        finally:
            child.kill()
            thread.join(5)
        assert not errors and not thread.is_alive()
        if ready:
            published = events["public_grant"]["host"][0]["at_ns"]
            assert max(events["request_cue_ns"], events["host_decision_ns"]) <= published
        else:
            assert slot.record is None and "registered_sample_ns" not in events
        if full:
            result = events["public_grant"]["host"][-1]
            assert result["kind"] == "write_error" and result["value"] == errno.EAGAIN
            assert result["at_ns"] < events["cutoff_query_ns"]
        elif not ready:
            assert "public_grant" not in events


def prepared_encoder_native(encoder):
    image = Image(encoder, DISPATCH_WORKER)
    code = instructions(encoder, image.names[0xbee0], "T")
    block(code, 0xbf4f, """lea -0x1(%rbp),%rax
cmp $0x4,%rax
ja c2ec
lea 0x5b48c(%rip),%rcx
movslq (%rcx,%rax,4),%rax
add %rcx,%rax
jmp *%rax""")
    table = 0x673f0
    if table + int.from_bytes(image.data(".rodata", table, 4), "little", signed=True) != 0xbf6d:
        raise ValueError("different single-operation dispatch")
    block(code, 0xbf6d, """mov 0x10(%r14),%rax
cmp $0x4,%rax
je c2dc
cmp $0xc,%rax
jne c2ec
mov 0x8(%r14),%rax
movabs $0x692d65646f636e65,%rcx
xor (%rax),%rcx
mov 0x8(%rax),%eax
xor $0x7475706e,%rax
or %rcx,%rax
jne c2ec
movq $0x0,0x48(%rsp)
movq $0x1,0x50(%rsp)
movq $0x0,0x58(%rsp)
call *0x559a2f(%rip)
mov %rax,0xe8(%rsp)
movq $0x41,0xf0(%rsp)
movq $0x41,0xf8(%rsp)
lea 0xe8(%rsp),%rdi
lea 0x48(%rsp),%rsi
xor %edx,%edx
call e360
cmp $0x1,%rax
jne c5fa""")
    block(code, 0xc5fa, """lea 0x11570(%rsp),%rdi
lea 0x51639(%rip),%r15
mov $0x414,%edx
xor %esi,%esi
call *%r15
lea 0x500(%rsp),%rdi
mov $0x41c,%edx
xor %esi,%esi
call *%r15
mov 0x50(%rsp),%rsi
mov 0x58(%rsp),%rdx
lea 0xe8(%rsp),%rdi
call *0x559873(%rip)
cmpl $0x1,0xe8(%rsp)
je c694
mov 0xf0(%rsp),%rsi
mov 0xf8(%rsp),%rdx
lea 0xe8(%rsp),%rdi
lea 0x11570(%rsp),%rcx
call *0x559553(%rip)
cmpb $0x1,0xe8(%rsp)
je c694
mov 0xf0(%rsp),%esi
lea 0x11570(%rsp),%rdi
lea 0x500(%rsp),%rdx
call *0x559524(%rip)
call *0x5596a6(%rip)
mov %rax,0xb0(%rsp)
lea 0xb0(%rsp),%rdi
lea 0x500(%rsp),%rsi
mov $0x41c,%edx
call *0x5598cb(%rip)""")
    for slot, target in ((0x5659f8, "5stdin"), (0x565eb0, "9from_utf8"),
                         (0x565bc0, "9v3_prompt7prepare"), (0x565bb8, "7v3_wire14encode_request"),
                         (0x565d40, "6stdout"), (0x565f88, "5Write9write_all")):
        if not image.names[image.slots[slot]].endswith(target):
            raise ValueError("different private preparation helper")
    if image.names[0x5dc42] != "memset" or "read_to_end" not in image.names[0xe360]:
        raise ValueError("different encoder initialization or reader")
    print("pinned encoder checks UTF-8 and prompt preparation before filling its fixed output")


def prepared_controls(encoder):
    # The host can grant before the authenticated client asks for input.
    # Keep the private pipe open to exercise a genuinely pending read.
    full = "\U0001d160".encode() * 16
    for prompt, failure in ((b"", None), ("Привет!".encode(), None), (full, None),
                            (bytes(65), None), (b"\xff", None),
                            (b"valid", "launch"), (b"valid", "read")):
        with ExitStack() as stack:
            own, client = [stack.enter_context(s) for s in socket.socketpair()]
            mailbox, worker = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)]
            source_fd, writer = os.pipe()
            source = stack.enter_context(os.fdopen(source_fd, "rb"))
            input_pipe = stack.enter_context(os.fdopen(writer, "wb", buffering=0))
            # A write-only stdin makes the real helper's first read fail.
            helper_source = input_pipe if failure == "read" else source
            helper = Path(encoder) / "missing" if failure == "launch" else encoder
            grant_fd, control = os.pipe()
            stack.callback(os.close, grant_fd)
            stack.callback(os.close, control)
            child = stack.enter_context(subprocess.Popen(["sleep", "10"]))
            slot = ReceiptSlot(time.monotonic_ns() + 5_000_000_000)
            events, errors = {}, []
            def run():
                try:
                    collect(child, own, mailbox, helper, helper_source, grant_fd, slot, events, prepared_mailbox=True)
                except BaseException as exc:
                    errors.append(exc)
            thread = threading.Thread(target=run)
            thread.start()
            try:
                os.write(control, b"\x01")
                client.sendall(b"P")
                if failure is None:
                    assert not select.select([client, worker], [], [], 0.05)[0]
                    input_pipe.write(prompt)
                    if len(prompt) <= 64:
                        assert not select.select([client, worker], [], [], 0.05)[0]
                    input_pipe.close()
                expected = subprocess.check_output([encoder, "encode-input"], input=prompt)
                valid = prompt not in (bytes(65), b"\xff")
                assert len(expected) == 1052 and expected.startswith(b"V3Q1") == valid
                accepted = valid and failure is None
                client.settimeout(2)
                assert client.recv(1) == bytes([accepted])
                assert not select.select([worker], [], [], 0.05)[0]
                if accepted:
                    client.sendall(b"A")
                    worker.settimeout(2)
                    assert worker.recv(1053) == expected
            finally:
                child.kill()
                thread.join(3)
            assert not errors and not thread.is_alive()
            assert events["prompt_accepted"] is accepted
            assert ("public_grant" in events) == accepted
    print("pending, bounded EOF, invalid input, read failure and helper launch failure checked")


def check_take(e):
    # Completed fixture only. The simulator needs the dispatcher's join
    # result at the corresponding observation. Slot consumption and the
    # recipient callback return are separate trusted-side measurements.
    eligible = e["notification"] == "01" and e["client_exit"] == 0
    if (e["notification"] not in ("00", "01") or e["selected"] is not eligible
            or not e["joined_ns"] <= e["take_seen_ns"]):
        raise ValueError("different joined selection or take observation order")
    if "delivery_return_ns" in e and (not eligible or e["delivery_return_ns"] < e["take_seen_ns"]):
        raise ValueError("recipient callback returned without a prior selected record")


def replay_stop(folder, verifier, stop_relay):
    policy_file = folder / "policy.json"
    if digest(policy_file) != SEPARATE_DEADLINES_POLICY or digest(verifier) != VERIFIER:
        raise ValueError("different stopped-epoch policy or verifier")
    launch = json.loads((folder / "result.json").read_bytes())
    if (not launch["passed"] or launch["remaining_enclaves"] or
            launch["final_small_hugepages"] != launch["initial_small_hugepages"]):
        raise ValueError("incomplete stopped-epoch cleanup")
    offer, widths = stopped_offer(folder, verifier, policy_file, launch)
    trace = json.loads((folder / "transport.json").read_bytes())
    expected = {f"{name}_forwarded_ns" for name in widths}
    if stop_relay:
        expected.update(("relay_stop_issue_ns", "relay_stop_accepted_ns"))
    if (offer["max_request_bytes"] != 1052 or offer["max_response_bytes"] != 16 or
            set(trace) != expected):
        raise ValueError("unexpected public transport prefix at stop")
    times = [trace[f"{name}_forwarded_ns"] for name in widths]
    record = json.loads((folder / "relay-grant.json").read_bytes())
    if times != sorted(times) or grant(record, times[-1])["outcome"] != "stop":
        raise ValueError("missing ordered public stop")
    if stop_relay:
        issue = trace["relay_stop_issue_ns"]
        if (not record["host"][-1]["at_ns"] <= issue <= trace["relay_stop_accepted_ns"] or
                launch["relay_exit"] != -signal.SIGKILL or issue > launch["relay_exit_seen_ns"]):
            raise ValueError("missing independent exit observation for the stopped relay")
    owner = json.loads((folder / "owner.json").read_bytes())
    if (owner["host_granted"] is not False or owner["retirement_channel_closed"] is not True or
            not owner["start_ns"] <= owner["request_cue_ns"] <= record["host"][-1]["at_ns"]
            <= owner["host_decision_ns"] < owner["deadline_ns"] <= owner["cutoff_query_ns"] <= owner["joined_ns"]
            or owner["ticket"] != 0 or owner["bit"] != 0 or owner["client_exit"] == 0 or
            owner["notification"] != "00" or owner["private_input_calls"] != 0 or
            {"public_grant", "registered_sample_ns", "retirement_command_ns"}.intersection(owner)):
        raise ValueError("unexpected grant, release, or scheduled retirement in stopped epoch")
    if stop_relay and (owner["worker_exit_status"] != -signal.SIGKILL or not
                       record["host"][-1]["at_ns"] <= owner["retirement_channel_end_ns"]
                       <= owner["worker_exit_seen_ns"]):
        raise ValueError("missing private worker exit observation on control loss")
    print("verified signed request prefix, relay stop, withheld grant, zero latch and forced cleanup")


def signed_epoch(folder, verifier):
    frames = read_frames((folder/"public-frames.bin").read_bytes())
    policy = folder/"policy.json"
    if digest(policy) != SEPARATE_DEADLINES_POLICY or digest(verifier) != VERIFIER:
        raise ValueError("different policy or verifier")
    launch = json.loads((folder/"result.json").read_bytes())
    at = int(datetime.fromisoformat(launch["finished_utc"]).timestamp())
    offer = json.loads(subprocess.check_output(
        [verifier, policy, frames["challenge"].hex(), str(at)], input=frames["offer"]))
    if (not launch["passed"] or launch["remaining_enclaves"] or
            launch["initial_small_hugepages"] != launch["final_small_hugepages"] or
            offer["max_request_bytes"] != 1052 or offer["max_response_bytes"] != 16):
        raise ValueError("different offer or incomplete cleanup")
    return frames


def replay(folder, verifier, require_host_grant):
    signed_epoch(folder, verifier)
    e = json.loads((folder/"owner.json").read_bytes())
    if not (e["offer_forwarded_ns"] < e["request_cue_ns"] <= e["registered_sample_ns"] < e["deadline_ns"]
            <= e["cutoff_query_ns"] < e["joined_ns"] and e["bit"] == e["ticket"] == 1
            and e["notification"] == "01" and e["client_exit"] == 0 and e["answer"] == "Прив"):
        raise ValueError("different local admission, receipt or delivery")
    transport = folder / "transport.json"
    if require_host_grant and (not transport.exists() or e.get("host_granted") is not True):
        raise ValueError("host grant requires independent collector evidence")
    if transport.exists():
        trace = json.loads(transport.read_bytes())
        check_completed_retirement(trace)
        for field in ("challenge_forwarded_ns", "offer_forwarded_ns", "first_forwarded_ns",
                      "second_forwarded_ns", "request_forwarded_ns", "response_forwarded_ns",
                      "receipt_forwarded_ns", "public_eof_ns", "retire_write_ns"):
            if trace[field] != e[field]:
                raise ValueError("owner and separate public collector evidence disagree")
        if "grant_write_ns" in trace or "host_granted" in e:
            if (e.get("host_granted") is not True or not
                    trace["request_forwarded_ns"] <= trace["grant_write_ns"] <= e["host_decision_ns"]
                    <= e["public_grant"]["host"][0]["at_ns"] <= e["public_grant"]["host"][-1]["at_ns"]
                    <= e["registered_sample_ns"]):
                raise ValueError("publication preceded the addressed public grant")
    relay_grant = folder / "relay-grant.json"
    if relay_grant.exists():
        record = json.loads(relay_grant.read_bytes())
        if (grant(record, e["request_forwarded_ns"])["outcome"] != "accepted" or
                not record["host"][0]["at_ns"] <= e["grant_write_ns"] <= record["host"][-1]["at_ns"]):
            raise ValueError("different public relay grant outcome")
    if (grant(e["public_grant"], e["request_cue_ns"])["outcome"] != "accepted" or
            not e["receipt_forwarded_ns"] <= e["public_eof_ns"] <=
            e["retire_write_ns"] - 100_000_000 or e["retirement_command_ns"] < e["retire_write_ns"]):
        raise ValueError("different public grant or retirement")
    print("verified signed offer, public receipt, local cutoff, private answer and EOF retirement")


def replay_stalled_encoder(folder, verifier):
    signed_epoch(folder, verifier)
    owner = json.loads((folder / "owner.json").read_bytes())
    transport = json.loads((folder / "transport.json").read_bytes())
    for field, value in transport.items():
        if value != owner[field]:
            raise ValueError("owner and public collector observations differ")
    command = json.loads((folder / "relay-grant.json").read_bytes())
    request = transport["request_forwarded_ns"]
    grant_write = transport["grant_write_ns"]
    if (command["policy"] != policy("grant", 0) or grant(command, request)["outcome"] != "accepted"
            or not command["host"][0]["at_ns"] <= grant_write <= command["host"][-1]["at_ns"]
            or owner["host_granted"] is not True):
        raise ValueError("missing accepted public grant")
    cutoff = owner["deadline_ns"]
    messages = [transport[f"{name}_forwarded_ns"] for name in NAMES]
    if (messages != sorted(messages) or
            not grant_write <= owner["host_decision_ns"] <= owner["encoder_start_seen_ns"] or
            not owner["request_cue_ns"] <= owner["encoder_start_seen_ns"] <= transport["public_eof_ns"] or
            not transport["receipt_forwarded_ns"] <= transport["public_eof_ns"] <=
            transport["retire_write_ns"] - 100_000_000 or
            not transport["retire_write_ns"] <= owner["retirement_entry_ns"] <=
            owner["retirement_command_ns"] <= owner["worker_exit_seen_ns"] < cutoff or
            not owner["retirement_entry_ns"] <= owner["encoder_exit_seen_ns"] < cutoff):
        raise ValueError("different encoder, transport or exit order")
    check_take(owner)
    if (cutoff - owner["start_ns"] != 210_000_000_000 or
            not cutoff <= owner["cutoff_query_ns"] <= owner["joined_ns"] or
            owner["worker_exit_status"] != -signal.SIGKILL or
            owner["ticket"] != 1 or owner["bit"] != 0 or owner["notification"] != "00" or
            owner["answer"] is not None or owner["selected"] or
            any(k in owner for k in ("public_grant", "registered_sample_ns", "delivery_return_ns"))):
        raise ValueError("different stalled encoder cutoff or delivery")
    print("verified accepted grant and receipt ticket, encoder exit before cutoff and final miss")


def rejection_clock(image, arm_pc, wait_pc, gettime_offset, sleep_offset):
    arm = instructions(image.path, image.names[arm_pc], "t")
    wait = instructions(image.path, image.names[wait_pc], "t")
    block(arm, arm_pc, f"""push %r14
push %rbx
sub $0x18,%rsp
mov %rdi,%rbx
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%rsi
mov $0x1,%edi
call *{gettime_offset:#x}(%rip)
test %eax,%eax
je {arm_pc + 0x55:x}""")
    block(arm, arm_pc + 0x55, f"""mov (%rsp),%rax
inc %rax
jo {arm_pc + 0x8a:x}
mov 0x8(%rsp),%rcx
mov %rax,0x8(%rbx)
mov %rcx,0x10(%rbx)
xor %eax,%eax
mov %rax,(%rbx)
mov %rbx,%rax
add $0x18,%rsp
pop %rbx
pop %r14
ret""")
    block(wait, wait_pc, f"""push %r14
push %rbx
push %rax
mov %rdi,%rbx
mov {sleep_offset:#x}(%rip),%r14
xchg %ax,%ax
mov $0x1,%edi
mov $0x1,%esi
mov %rbx,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je {wait_pc + 0x10:x}
test %eax,%eax
jne {wait_pc + 0x35:x}
xor %eax,%eax
add $0x8,%rsp
pop %rbx
pop %r14
ret""")
    symbols = {tuple(row.split()) for row in subprocess.check_output(
        ["nm", "-n", image.path], text=True).splitlines()}
    for slot, name in ((arm_pc + 0x1f + gettime_offset, "clock_gettime"),
                       (wait_pc + 0xe + sleep_offset, "clock_nanosleep")):
        if not any((f"{image.slots[slot]:016x}", kind, name) in symbols for kind in ("W", "T")):
            raise ValueError("different prompt release clock target")


def prepared_prompt_gate(client):
    image = Image(client, PREPARED_CLIENT)
    main = instructions(client, "12nitro_client4main", "t")
    prepare = instructions(client, image.names[0x5bfe30], "t")
    rejection_clock(image, 0x5b4400, 0x5b44b0, 0x42e259, 0x42e1da)
    block(main, 0x5c087d, """lea 0x110(%rsp),%rdi
call 5b4400
cmpl $0x1,0x110(%rsp)
jne 5c08be""")
    block(main, 0x5c08be, "movups 0x118(%rsp),%xmm0\nmovaps %xmm0,0x50(%rsp)")
    for edge in ((0x5c0892, 0x5c08be), (0x5c0903, 0x5c0948)):
        dominates(main, 0x5c094b, edge, noreturn=(0x5c0942,))
    block(main, 0x5c07e5, """call 5bc8f0
movzbl 0x233(%rsp),%ebp
mov 0x110(%rsp),%r12
cmp $0x2,%bpl
jne 5c0834""")
    block(main, 0x5c08e6, """call 5bfe30
mov %rax,%rbp
mov %rdx,%r12
lea 0x50(%rsp),%rdi
call 5b44b0
mov %rax,0x20(%rsp)
test %rax,%rax
je 5c0948""")
    block(main, 0x5c0948, "test %rbp,%rbp\nje 5c098d")
    block(main, 0x5c09d7, "call 5bf340")
    block(main, 0x5c0942, "call *0x421cd8(%rip)")
    if (not image.names[image.slots[0x9e2620]].endswith("18handle_alloc_error") or
            "13connect_nitro" not in image.names[0x5bc8f0] or
            "17client_checkpoint7request" not in image.names[0x5bf340]):
        raise ValueError("unexpected authentication, allocation or checkpoint target")
    dominates(main, 0x5c08e6, (0x5c07fe, 0x5c0834), noreturn=(0x5c0942,))
    for edge in ((0x5c08e6, 0x5c08eb), (0x5c0903, 0x5c0948), (0x5c094b, 0x5c098d)):
        dominates(main, 0x5c09d7, edge, noreturn=(0x5c0942,))
    block(prepare, 0x5bfeaa, """lea -0x51210d(%rip),%rsi
lea 0x4(%rsp),%rdi
mov $0x1,%edx
call 5c0c20
test %rax,%rax
je 5bfef9""")
    block(prepare, 0x5bfef9, """movb $0x0,0x3(%rsp)
lea 0x4(%rsp),%rdi
lea 0x3(%rsp),%rsi
mov $0x1,%edx
call 5bf640
test %rax,%rax
je 5bff48""")
    block(prepare, 0x5bff48, "cmpb $0x1,0x3(%rsp)\njne 5c0245")
    if (image.data(".rodata", prepare[0x5bfeaa][0] - 0x51210d, 1) != b"P" or
            "write_all" not in image.names[0x5c0c20] or "read_exact" not in image.names[0x5bf640] or
            "14encode_request" not in image.names[image.slots[0x9e2908]]):
        raise ValueError("different preparation query, decision reader or fixed request encoder")
    for edge in ((0x5bfec3, 0x5bfef9), (0x5bff15, 0x5bff48), (0x5bff4d, 0x5bff53)):
        dominates(prepare, 0x5c038e, edge)
    request = instructions(client, image.names[0x5bcb30], "t")
    block(request, 0x5bcd56, "call 5bb310\ncmp $0xff,%al\nje 5bcfff")
    block(request, 0x5bd06e, """lea -0x50f6f9(%rip),%rsi
lea 0x480(%rsp),%rdi
mov $0x1,%edx
call 5c0c20""")
    if ("11write_frame" not in image.names[0x5bb310] or
            image.data(".rodata", request[0x5bd06e][0] - 0x50f6f9, 1) != b"A"):
        raise ValueError("different prepared-client frame writer or admission cue")
    dominates(request, 0x5bd082, (0x5bcd5d, 0x5bcfff))
    print("prepared cover checks authentication, positive owner reply and preparation before its checkpoint request")


def prepared_fixture(folder, verifier, *, preloaded=False, shared=False, shared_pin=SHARED_CLIENT):
    owner = json.loads((folder / "owner.json").read_bytes())
    trace = json.loads((folder / "transport.json").read_bytes())
    if shared and (shared_pin not in SHARED_ENCODERS or owner.get("trusted_role") != "cover"
                   or owner.get("prompt_encoder_sha256") != SHARED_ENCODERS[shared_pin]):
        raise ValueError("different shared cover role or prompt reader")
    if (owner["client_sha256"] != (shared_pin if shared else PREPARED_CLIENT) or
            not owner["start_ns"] <= owner["prompt_query_ns"] <= owner["prompt_decision_ns"]):
        raise ValueError("different private preparation")
    if preloaded:
        if not owner["input_ready_ns"] <= owner["start_ns"]:
            raise ValueError("private input arrived after epoch start")
    elif not owner["prompt_query_ns"] + 3_000_000_000 <= owner["input_write_begin_ns"] <= owner["prompt_decision_ns"]:
        raise ValueError("different held input interval")
    if owner["prompt_accepted"] is True:
        replay(folder, verifier, True)
        check_take(owner)
        if (owner["prompt_decision_ns"] > min(owner["request_cue_ns"], trace["request_forwarded_ns"])
                or owner.get("delivery_return_ns") is None):
            raise ValueError("public request preceded observed private acceptance or delivery was incomplete")
    elif owner["prompt_accepted"] is False:
        policy_file = folder / "policy.json"
        launch = json.loads((folder / "result.json").read_bytes())
        if (digest(policy_file) != SEPARATE_DEADLINES_POLICY or digest(verifier) != VERIFIER or
                not launch["passed"] or launch["remaining_enclaves"] or
                launch["initial_small_hugepages"] != launch["final_small_hugepages"]):
            raise ValueError("different rejected epoch profile or cleanup")
        offer, widths = stopped_offer(folder, verifier, policy_file, launch, before_request=True)
        check_completed_retirement(trace)
        if (offer["max_request_bytes"] != 1052 or offer["max_response_bytes"] != 16 or
                set(trace) - {"retire_return", "confirm_write_ns", "confirm_return"} != {*(name + "_forwarded_ns" for name in widths), "public_eof_ns", "retire_write_ns"} or
                not owner["prompt_decision_ns"] <= trace["public_eof_ns"] <= trace["retire_write_ns"] - 100_000_000 or
                not trace["retire_write_ns"] <= owner["retirement_command_ns"] <= owner["worker_exit_seen_ns"] or
                owner["worker_exit_status"] != -signal.SIGKILL or owner["client_exit"] != 1 or
                owner["selected"] or owner["answer"] is not None or owner["notification"] is not None or
                any(k in owner for k in ("request_cue_ns", "ticket", "bit", "public_grant", "registered_sample_ns"))):
            raise ValueError("rejection failed to stop before request and checkpoint")
    else:
        raise ValueError("invalid private decision")
    print("verified private input ordering and the corresponding authenticated public frame prefix")


def genuine_prompt_gate(client):
    image = Image(client, DISPATCH_REAL)
    main = instructions(client, "12nitro_client4main", "t")
    rejection_clock(image, 0x5ba080, 0x5ba130, 0x429f21, 0x429eaa)
    block(main, 0x5b501a, """lea 0x168(%rsp),%rdi
call 5ba080
cmpl $0x1,0x168(%rsp)
jne 5b5056""")
    block(main, 0x5b5056, "movups 0x170(%rsp),%xmm0\nmovaps %xmm0,0x80(%rsp)")
    for edge in ((0x5b502f, 0x5b5056), (0x5b50a1, 0x5b50e1)):
        dominates(main, 0x5b50e4, edge, noreturn=(0x5b50db,))
    block(main, 0x5b5081, """call 5b43e0
mov %rax,%rbp
mov %rdx,%r12
lea 0x80(%rsp),%rdi
call 5ba130
mov %rax,0x20(%rsp)
test %rax,%rax
je 5b50e1""")
    block(main, 0x5b50e1, "test %rbp,%rbp\nje 5b5126")
    block(main, 0x5b5178, "call 5b9490")
    block(main, 0x5b50db, "call *0x42ed2f(%rip)")
    if not image.names[image.slots[0x9e3e10]].endswith("18handle_alloc_error"):
        raise ValueError("different allocation failure target")
    for edge in ((0x5b5081, 0x5b5086), (0x5b50a1, 0x5b50e1), (0x5b50e4, 0x5b5126)):
        dominates(main, 0x5b5178, edge, noreturn=(0x5b50db,))
    prepare = instructions(client, image.names[0x5b43e0], "t")
    block(prepare, 0x5b43f4, """call *0x42fa46(%rip)
movl $0x0,0x424(%rsp)
lea 0x10(%rsp),%rdi
lea 0x424(%rsp),%rsi
call *0x42f900(%rip)""")
    block(prepare, 0x5b448c, """mov $0x41,%edx
sub %r12,%rdx
lea (%rbx,%r12,1),%r15
mov %r13,%rdi
mov %r15,%rsi
call 5b54e0""")
    if (not image.names[0x5b43e0].endswith("15prepare_request") or
            "17client_checkpoint7request" not in image.names[0x5b9490] or
            not image.names[image.slots[0x9e3e40]].endswith("5stdin") or
            not image.names[image.slots[0x9e3d18]].endswith("18try_clone_to_owned") or
            "6prompt6Source4read" not in image.names[0x5b54e0]):
        raise ValueError("different genuine prompt source or request entry")
    block(prepare, 0x5b44a3, """test %rax,%rax
jne 5b4480
test %rdx,%rdx
je 5b4737
add %rdx,%r12
cmp $0x41,%r12
jb 5b448c""")
    block(prepare, 0x5b4756, """lea 0x10(%rsp),%rdi
mov %rbx,%rsi
mov %r12,%rdx
call *0x42f6e1(%rip)
mov 0x18(%rsp),%rbp
mov 0x20(%rsp),%r13
cmpl $0x1,0x10(%rsp)
jne 5b47a7""")
    block(prepare, 0x5b47a7, """mov %rsp,%rdi
lea 0x424(%rsp),%rcx
mov %rbp,%rsi
mov %r13,%rdx
call *0x42f692(%rip)
cmpb $0x1,(%rsp)
jne 5b4999""")
    block(prepare, 0x5b4b1e, """lea 0x424(%rsp),%rdi
mov %r13d,%esi
mov %r14,%rdx
call *0x42f32e(%rip)""")
    for slot, target in ((0x9e3e48, "9from_utf8"), (0x9e3e50, "9v3_prompt7prepare"),
                         (0x9e3e60, "7v3_wire14encode_request")):
        if not image.names[image.slots[slot]].endswith(target):
            raise ValueError("different genuine preparation helper")
    for edge in ((0x5b44ab, 0x5b4737), (0x5b4776, 0x5b47a7), (0x5b47c2, 0x5b4999)):
        dominates(prepare, 0x5b4b2c, edge)
    print("genuine checkpoint request requires private preparation to return successfully")


def genuine_close(client):
    image = Image(client, DISPATCH_REAL)
    code = instructions(client, image.names[0x5b9990], "t")
    end = block(code, 0x5b99b8, """lea 0x180(%rsp),%rsi
lea 0x20(%r14),%rdx
mov 0x40(%rsp),%rcx
mov 0x48(%rsp),%r8
lea 0x20(%rsp),%rdi
call 5b1da0
mov 0x180(%rsp),%edi
call *0x42a353(%rip)""")
    request = image.names[0x5b1da0]
    if ("8protocol7request" not in request or "9TcpStream" not in request or
            image.names[image.slots[end + 0x42a353]] not in ("close", "__close", "__libc_close")):
        raise ValueError("different genuine TCP request or descriptor close")
    print("genuine worker calls close on the request socket immediately on ordinary return")


def worker_samples(events, record_seen, trace, relay_acceptance):
    check_completed_retirement(trace, supervisor=events)
    decision = events["host_decision_ns"]
    published = events["public_grant"]
    if (published["policy"] != policy("grant", 0) or
            ("host_granted" in events and events["host_granted"] is not True) or
            grant(published, decision)["outcome"] != "accepted" or
            not trace["grant_write_ns"] <= decision <= published["host"][-1]["at_ns"] <= record_seen or
            not record_seen <= trace["retire_write_ns"] <= events["retirement_entry_ns"]
            <= events["retirement_command_ns"] <= events["worker_exit_seen_ns"] or
            events["worker_exit_status"] != -signal.SIGKILL):
        raise ValueError("different mailbox admission, record or retirement history")
    # Acceptance precedes both the public write return and the independent
    # positive read. Neither sample gives an exact kernel timestamp.
    issue = trace["grant_write_ns"]
    request = trace["request_forwarded_ns"]
    upper = min(decision, relay_acceptance) if events.get("host_granted") is True else relay_acceptance
    return dict(grant_acceptance_after_request_ns=[issue - request, upper - request],
                owner_decision_to_mailbox_issue_ns=published["host"][0]["at_ns"] - decision,
                owner_decision_to_mailbox_return_ns=published["host"][-1]["at_ns"] - decision,
                grant_write_to_record_seen_ns=record_seen - issue,
                retirement_write_to_wait_seen_ns=events["worker_exit_seen_ns"] - trace["retire_write_ns"])


def check_capture_clock(report, receiver_clock):
    origin = report["start_ns"]
    if ("receiver_ready_seen_ns" in report) != receiver_clock:
        raise ValueError("different public clock origin between the two arms")
    if receiver_clock:
        origin = report["receiver_ready_seen_ns"]
        if (type(origin) is not int or not 0 < origin <= report["input_ready_ns"] <= report["start_ns"]
                or "receiver" not in report):
            raise ValueError("receiver clock was not established before input and worker setup")
    if report["deadline_ns"] != origin + 210_000_000_000:
        raise ValueError("different scheduled cutoff from public clock origin")


def compare_real(cover, real, verifier, require_shadow=False, *, shared=False, require_confirmation=False, require_receiver=False,
                 preloaded=False, shared_pin=SHARED_CLIENT):
    # The caller has replayed the mailbox owner. Use the separate transport
    # collector's measurements in both arms, never the owner's join as EOF.
    real_frames = signed_epoch(real, verifier)
    cover_frames = read_frames((cover / "public-frames.bin").read_bytes())
    genuine = json.loads((real / "summary.json").read_bytes())
    owner = json.loads((cover / "owner.json").read_bytes())
    if shared and (shared_pin not in SHARED_ENCODERS or owner["client_sha256"] != shared_pin
                   or owner.get("trusted_role") != "cover"
                   or genuine.get("trusted_role") != "genuine"):
        raise ValueError("different shared client or trusted role")
    if (genuine["client_sha256"] != (shared_pin if shared else DISPATCH_REAL) or genuine["policy_sha256"] != SEPARATE_DEADLINES_POLICY or
            genuine["answer"] != owner["answer"] or genuine["notification"] != owner["notification"]
            or genuine["client_exit"] != 0 or not genuine["receipt_matches_observed_response"]
            or not genuine["deadline_ns"] + 100_000_000 <= genuine["observed_ns"] <= genuine["joined_ns"]):
        raise ValueError("different genuine client, checkpoint or recipient result")
    if preloaded:
        for report in (owner, genuine):
            ready = report.get("input_ready_ns")
            if type(ready) is not int or not 0 < ready <= report["start_ns"]:
                raise ValueError("accepted prompt missing before epoch startup")
    paired_receiver = require_receiver or "receiver" in genuine or "receiver" in owner
    measurements = {}
    for label, folder, report, frames in (("real", real, genuine, real_frames),
                                          ("mailbox", cover, owner, cover_frames)):
        trace = json.loads((folder / "transport.json").read_bytes())
        check_completed_retirement(trace, require_confirmation=require_confirmation)
        cmd = json.loads((folder / "relay-grant.json").read_bytes())
        times = [trace[f"{name}_forwarded_ns"] for name in NAMES]
        request = trace["request_forwarded_ns"]
        response = trace["response_forwarded_ns"]
        receipt = trace["receipt_forwarded_ns"]
        eof = trace["public_eof_ns"]
        chronology = [report["start_ns"], *times, eof]
        check_capture_clock(report,"receiver_ready_seen_ns" in genuine)
        if (cmd["policy"] != policy("grant", 0) or grant(cmd, request)["outcome"] != "accepted"
                or not cmd["host"][0]["at_ns"] <= trace["grant_write_ns"] <= cmd["host"][-1]["at_ns"] <= response
                or chronology != sorted(chronology)
                or trace["retire_write_ns"] < eof + 100_000_000):
            raise ValueError("different public collector policy, clock or forwarding order")
        measurements[label] = dict(offer_bytes=len(frames["offer"]),
                                   request_to_response_ns=response - request,
                                   receipt_to_eof_ns=eof - receipt,
                                   eof_minus_cutoff_ns=eof - report["deadline_ns"])
        if paired_receiver:
            from notification_receiver import validate
            event = report.get("receiver")
            validate(event,report.get("client_pid"),report["deadline_ns"])
            if event["byte"] != report["notification"] or (label == "real" and
                    event["returned_ns"] != report["observed_ns"]):
                raise ValueError("notification reporting disagrees with the receiver")
            measurements[label]["receiver_after_gate_ns"] = event["returned_ns"] - report["deadline_ns"] - 100_000_000
            measurements[label]["receiver_minus_join_ns"] = event["returned_ns"] - report["joined_ns"]
        if require_shadow:
            if label == "real":
                evidence = real / "shadow.json"
                if not evidence.is_file():
                    raise ValueError("genuine fixture lacks a prestarted worker observation")
                shadow = json.loads(evidence.read_bytes())
                pin = owner.get("worker_sha256", WORKER)
                if (pin not in ((WORKER, FIXED_STACK_WORKER) if shared else (WORKER,)) or
                        shadow["worker_sha256"] != pin or shadow["weights_sha256"] != WEIGHTS or
                        shadow["encoder_sha256"] != DISPATCH_WORKER or shadow["ready_ns"] > report["start_ns"]):
                    raise ValueError("different genuine worker reservation")
                samples = worker_samples(shadow, shadow["record_seen_ns"], trace, cmd["host"][-1]["at_ns"])
            else:
                samples = worker_samples(owner, owner["registered_sample_ns"], trace, cmd["host"][-1]["at_ns"])
                if owner.get("client_sha256") in FIXED_INPUT_CLIENTS:
                    samples["record_registered_before_cutoff_ns"] = check_owner_cut(owner)
            measurements[label].update(samples)
    print(json.dumps(measurements, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--z3", type=Path, help="prove native request write and receipt transfer cursors")
    parser.add_argument("--encoder", type=Path, help="exercise the two-cue event loop")
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--verifier", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--require-host-grant", action="store_true")
    mode.add_argument("--require-host-stop", action="store_true")
    mode.add_argument("--require-stalled-encoder", action="store_true")
    mode.add_argument("--require-relay-stop", action="store_true")
    parser.add_argument("--require-take", action="store_true", help="require the trusted slot consumption sample")
    parser.add_argument("--real-peer", type=Path, help="compare a genuine epoch from the same relay collector")
    parser.add_argument("--genuine-client", type=Path, help="verify the genuine request worker's socket close")
    parser.add_argument("--require-shadow", action="store_true", help="require paired worker grant and retirement evidence")
    args = parser.parse_args()
    if args.require_shadow and not args.real_peer:
        parser.error("--require-shadow requires a genuine peer fixture")
    if args.genuine_client:
        genuine_prompt_gate(args.genuine_client)
        genuine_close(args.genuine_client)
    if args.real_peer and not (args.require_host_grant and args.fixture):
        parser.error("--real-peer requires --require-host-grant and a mailbox fixture")
    if (args.require_host_grant or args.require_host_stop or args.require_relay_stop or args.require_take or args.require_stalled_encoder) and not args.fixture:
        parser.error("host outcome requires --fixture")
    prepared_client = digest(args.client) == PREPARED_CLIENT
    if prepared_client:
        if (args.z3 or args.require_host_grant or args.require_host_stop or args.require_relay_stop or
                args.require_stalled_encoder or args.require_take or args.real_peer):
            parser.error("use the prepared client with --fixture and --verifier for its held-input replay")
        prepared_prompt_gate(args.client)
    else:
        cue(args.client)
    if args.z3:
        request_transfer(args.client, args.z3)
        receipt_transfer(args.client, args.z3)
    controls()
    recipient_writes()
    recipient_pipe()
    recipient_before_write_return()
    retirement_lost_after_exit()
    retirement_after_exit()
    retirement_after_unreaped_exit()
    retirement_recovery_control()
    retirement_control()
    relay_retirement_control()
    retirement_pending_return()
    retirement_confirmation_loss()
    retirement_byte_order()
    shadow_exit_control()
    prepared_shadow_controls()
    relay_grant_control()
    if args.encoder:
        if prepared_client:
            prepared_encoder_native(args.encoder)
        prepared_controls(args.encoder)
        for first in ("host", "client"):
            for decision in (b"\x00", b"\x01"):
                two_cues(args.encoder, first, decision)
        two_cues(args.encoder, "client", b"\x01", stalled=True)
        two_cues(args.encoder, "client", b"\x01", stalled=True, retire=True)
        two_cues(args.encoder, "client", b"\x01", retire=True)
        with ExitStack() as stack:
            reserved = stack.enter_context(subprocess.Popen(["sleep", "60"]))
            stack.callback(reserved.kill)
            exit_fd = os.pidfd_open(reserved.pid)
            stack.callback(os.close, exit_fd)
            assert len(shadow_envelope(args.encoder, exit_fd, lambda: b"hello")) == 1052
            read_fd, writer = os.pipe()
            stack.callback(os.close, writer)
            source = stack.enter_context(os.fdopen(read_fd, "rb"))
            reserved.kill()
            reserved.wait()
            assert shadow_envelope(args.encoder, exit_fd, source) is None
        two_cues(args.encoder, "client", b"\x01", full=True)
        print("both cue orders, host refusal, blocked private input and a full mailbox checked")
    if args.fixture:
        if args.verifier is None:
            parser.error("--fixture requires --verifier")
        if args.require_take:
            evidence = json.loads((args.fixture / "owner.json").read_bytes())
            check_take(evidence)
            if evidence.get("answer") is not None and "delivery_return_ns" not in evidence:
                raise ValueError("addressed answer lacks a callback return sample")
        if prepared_client:
            prepared_fixture(args.fixture, args.verifier)
        elif args.require_stalled_encoder:
            replay_stalled_encoder(args.fixture, args.verifier)
        elif args.require_host_stop or args.require_relay_stop:
            replay_stop(args.fixture, args.verifier, args.require_relay_stop)
        else:
            replay(args.fixture, args.verifier, args.require_host_grant)
            if args.real_peer:
                compare_real(args.fixture, args.real_peer, args.verifier, args.require_shadow)
