"""Run one addressed V3 cover epoch on the trusted client's Linux machine."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
import os
from pathlib import Path
import selectors
import signal
import socket
import struct
import subprocess
import sys
import threading
import time

from addressed_reference import decode_record, digest, private_input
from development_profiles import FIXTURE_CASES, SEPARATE_DEADLINES_POLICY
from mailbox_placement import FIXED_STACK_WORKER, WORKER, launch_worker, ready_worker, select_worker_pin
from public_grant import PublicGrant, policy
from notification_receiver import readiness_byte
from standby_worker import DISPATCH_WORKER

CLIENT = "939f093029e2a1bfb41913672aa92750fd2229dfcf20d1df557666d756a502da"
SHARED_CLIENT = "b45c78bf797ab9210364fc6b80ffe594764fc0780af4a500f4cd3226ecd0116d"
PREPARED_CLIENT = "392425ca68c75cb01065161bc04a4dad741b24d83abfd40d9dad4ce32402f68c"
PROMPT_ENCODER = "ab9decec6ea73ee59df438390dd33d21a188fe3a000de2165ea0749dc943e436"
ALIGNED_CLIENT = "0581977aa96969b7385d25391fdbd9776755c08431d257b439b4e474726547bb"
ALIGNED_ENCODER = "41b36ebacc38d8f8896d155846f16ed7dc771f6e7ad09b885402c6370611494c"
CONTIGUOUS_CLIENT = "a11b1681fc126c6cc18e392bc1822c20f3ecd21f3f3c60aae4040d7bb8730044"
PAD_REJECTIONS_CLIENT = "962eedab89aeecbab0b0e6a4fd3d7c7e82a942b899b2c4c12dd4f159ccaf76e0"
PAD_REJECTIONS_ENCODER = "73f52a0ef855fe10ec4236b863a79f897b8387c6455013847351b6abe69be539"
FIXED_INIT_CLIENT = "0e266f107f77c0c739da86837086aa6d27bff0f12c154c8d7506c727da0c10ef"
FIXED_INIT_ENCODER = "9028c6ba0660c3045d1e8eeb53253166b8e64b3c9d3a5190b5b836ff607b4afb"
PAIRED_BPE_CLIENT = "a1156b3bc997545bbeee8c3adfffed4696dc54d754707dff1f6df27aec378239"
PAIRED_BPE_ENCODER = "a4068545a3a5d3520492b19eb7358e20b07c4a67a6303bf2e600eecd6bfbb335"
FULL_OUTPUT_CLIENT = "c0b1c63eb69a28047bee7005dee7396312d929ee078c8111f4c92243e4b2bb60"
FULL_OUTPUT_ENCODER = "beebc8b2c460535ed7e09650a09fd56025c5894d419f630092ec3bbfa5ae8266"
RECORD_MERGES_CLIENT = "3b41d7ac46e25a86c4161a9fa50ac64cd6809abb3e39578f9b0b8fe59302b83e"
RECORD_MERGES_ENCODER = "ea87f9383b3fc76cdafe0b45e644b4da8ac0c219a7b66e88fd2159960c52b402"
ORDERED_PACK_CLIENT = "4a3d10c340d516061d35d3c0b93151ae456440b003f962cef5d6c493688d3905"
ORDERED_PACK_ENCODER = "9cef7c6e14f17000365c47f4a024023b7c46e22602a15b5586f88ee868d38bfb"
CANONICAL_CLIENT = "b82316efeef778e0a3b4a14fbf5d9b35e71305f4568c185c2b707f47aa4e8fcd"
CANONICAL_ENCODER = "a4f53e05a4e0249612f4d7be92e9506fd095673c11508824ee085124718d0ca2"
CONTIGUOUS_RECEIPT_CLIENT = "b0532dadf67054db1deb1f4db30720eaddb232e8d29257cf14420b39ae371d44"
CONTIGUOUS_RECEIPT_ENCODER = "a4f53e05a4e0249612f4d7be92e9506fd095673c11508824ee085124718d0ca2"
ATOMIC_RELEASE_CLIENT = "3595235161473353b67a4c887f17c31fe6d888016d45d7200a2b6c7217f13bd8"
PUBLIC_NOTIFICATION_CLIENT = "78876550d4a6c98e28d3eb068f6d058eaa7a4b3217ac95c45bd3a97724a84f0b"
PLACED_NOTIFICATION_CLIENT = "e7cc9324ce0caf0bcae386ff70e52d676f71c076bb04cb05ea44b7365605d4f3"
ISOLATED_LATCH_CLIENT = "79166efdc705e4f2412ac623a7c1c8550caacfcf8cf7c028f89ccf212edf2d4c"
STACK_LATCH_CLIENT = "0a96b76b2c51dfe6f17f91c4e9ab939e723e14992e0f724933660c87762c1669"
PRELOADED_CLIENT = "f411bcf661e0e7318a39d1cbd11ee775714378322360c6496ff8dc81862e04f8"
EARLY_CUTOFF_CLIENT = "c9b93d4f9bda1563886e9c7cce3343d780a69422947c05042a63e48c3ab68c74"
FIXED_INPUT_CLIENTS = (PRELOADED_CLIENT, EARLY_CUTOFF_CLIENT)
PLACED_CLIENTS = (*FIXED_INPUT_CLIENTS, PLACED_NOTIFICATION_CLIENT, ISOLATED_LATCH_CLIENT, STACK_LATCH_CLIENT)
PREPARED_HELLO_CLIENTS = (*PLACED_CLIENTS, PUBLIC_NOTIFICATION_CLIENT, ATOMIC_RELEASE_CLIENT, CONTIGUOUS_RECEIPT_CLIENT, CANONICAL_CLIENT, ORDERED_PACK_CLIENT, RECORD_MERGES_CLIENT, FULL_OUTPUT_CLIENT, PAD_REJECTIONS_CLIENT, FIXED_INIT_CLIENT, PAIRED_BPE_CLIENT)
SHARED_ENCODERS = {EARLY_CUTOFF_CLIENT: CANONICAL_ENCODER, PRELOADED_CLIENT: CANONICAL_ENCODER, STACK_LATCH_CLIENT: CANONICAL_ENCODER, ISOLATED_LATCH_CLIENT: CANONICAL_ENCODER, PLACED_NOTIFICATION_CLIENT: CANONICAL_ENCODER, PUBLIC_NOTIFICATION_CLIENT: CANONICAL_ENCODER, ATOMIC_RELEASE_CLIENT: CANONICAL_ENCODER, CONTIGUOUS_RECEIPT_CLIENT: CONTIGUOUS_RECEIPT_ENCODER, CANONICAL_CLIENT: CANONICAL_ENCODER, ORDERED_PACK_CLIENT: ORDERED_PACK_ENCODER, RECORD_MERGES_CLIENT: RECORD_MERGES_ENCODER, FULL_OUTPUT_CLIENT: FULL_OUTPUT_ENCODER, PAIRED_BPE_CLIENT: PAIRED_BPE_ENCODER,
                   FIXED_INIT_CLIENT: FIXED_INIT_ENCODER, SHARED_CLIENT: PROMPT_ENCODER, ALIGNED_CLIENT: ALIGNED_ENCODER,
                   CONTIGUOUS_CLIENT: ALIGNED_ENCODER, PAD_REJECTIONS_CLIENT: PAD_REJECTIONS_ENCODER}


class ReceiptSlot:
    """Owned by one event loop, with dedicated worker and client endpoints."""
    def __init__(self, deadline):
        self.deadline = deadline
        self.record = None
        self.bit = None

    def register(self, record, now):
        if len(record) != 16 or record[:4] != b"V3A1":
            raise ValueError("invalid private worker record")
        if self.bit is None and self.record is None and now < self.deadline:
            self.record = bytes(record)
            return True
        return False

    def cutoff(self, ticket, now):
        if now < self.deadline or self.bit is not None or not readiness_byte(ticket):
            raise ValueError("invalid epoch receipt query")
        self.bit = ticket[0] & int(self.record is not None)
        return bytes([self.bit])

    def take_joined_record(self, status):
        record, self.record = self.record, None
        return record if self.bit == 1 and status == 0 else None


@contextmanager
def retirement(worker, fd, events, *, require_confirmation=False, worker_pidfd=None):
    # A blocked private writer or client join cannot hold up this command.
    def supervise():
        error = None
        try:
            command = os.read(fd, 1)
            if require_confirmation:
                prepared = False
                while command:
                    if prepared and command == b"\x02":
                        break
                    prepared = command == b"\x03"
                    if prepared:
                        events["retirement_prepare_seen_ns"] = time.monotonic_ns()
                    command = os.read(fd, 1)
            elif command == b"\x03":
                events["retirement_prepare_seen_ns"] = time.monotonic_ns()
                command = os.read(fd, 1)
            if command != b"\x02":
                events["retirement_channel_end_ns"] = time.monotonic_ns()
                raise ValueError("missing public retirement command")
        except Exception as exc:
            error = exc
        emergency = error is not None
        events["retirement_worker_pid"] = worker.pid
        events["retirement_issuer_tid"] = threading.get_native_id()
        entry = "emergency_entry_ns" if emergency else "retirement_entry_ns"
        events[entry] = time.monotonic_ns()
        try:
            signal.pidfd_send_signal(worker_pidfd, signal.SIGKILL)
        except ProcessLookupError:
            field = "emergency_signal_missing_ns" if emergency else "retirement_signal_missing_ns"
            events[field] = time.monotonic_ns()
        except OSError as exc:
            # Retain the existing best-effort recovery on syscall failure.
            events["retirement_signal_error"] = dict(errno=exc.errno, observed_ns=time.monotonic_ns())
            exc.__cause__ = error
            error = exc
            events["retirement_recovery_entry_ns"] = time.monotonic_ns()
            try:
                worker.kill()
            except OSError as recovery:
                events["retirement_recovery_error"] = dict(errno=recovery.errno, observed_ns=time.monotonic_ns())
                raise recovery from exc
            events["retirement_recovery_return_ns"] = time.monotonic_ns()
        else:
            field = "emergency_signal_return_ns" if emergency else "retirement_command_ns"
            events[field] = time.monotonic_ns()
        # This is the trusted supervisor's wait observation. The relay
        # never joins the worker and may already have stopped observing.
        events["worker_exit_status"] = worker.wait()
        events["worker_exit_seen_ns"] = time.monotonic_ns()
        if error is not None:
            raise error

    with ExitStack() as handles:
        if worker_pidfd is None:
            worker_pidfd = os.pidfd_open(worker.pid)
            handles.callback(os.close, worker_pidfd)
        executor = handles.enter_context(ThreadPoolExecutor(max_workers=1))
        result = executor.submit(supervise)
        try:
            yield
        finally:
            # Even a private decode or delivery failure retains its reservation
            # through the external retirement command (or loss of that channel).
            result.result()


def encoder_pipe(stack, data):
    read_fd, write_fd = os.pipe()
    with os.fdopen(write_fd, "wb") as writer:
        source = stack.enter_context(os.fdopen(read_fd, "rb"))
        writer.write(data)
    return source


def start_encoder(stack, encoder, prompt, *, pass_fds=(), candidate_profile=None, admission_only=False):
    # The CLI passes its private stdin directly. A stalled input reader cannot
    # block the receipt query or the public retirement consumer.
    if callable(prompt):
        from canonical_candidate_profile import UNIFORM_DECODE_PROFILES
        data = private_input(prompt(), candidate_profile)
        if candidate_profile in UNIFORM_DECODE_PROFILES:
            data = preloaded_record(data)
        source = encoder_pipe(stack, data)
    else:
        source = prompt
    proc = stack.enter_context(subprocess.Popen([encoder] if admission_only else [encoder, "encode-input"], stdin=source,
                                                stdout=subprocess.PIPE, pass_fds=pass_fds))
    stack.callback(proc.kill)
    return proc


def encoded_body(encoding):
    return encoding.stdout.read(1053) if encoding.wait() == 0 else b""


def prepared_body(body):
    return len(body) == 1052 and body[:4] == b"V3Q1"


def collect(child, owner, mailbox, encoder, prompt, grant_fd, slot, events, worker_exit_fd=None, *, prepared_mailbox=False):
    # Avoid Python's positive-timeout readiness check before nonblocking sends.
    mailbox.setblocking(False)
    host_granted = grant_fd is None
    client_sent = False
    encoding = None
    pending_body = None
    preparation_started = False
    accepted = False
    with ExitStack() as stack, selectors.DefaultSelector() as selector:
        def watch(fd, name):
            selector.register(fd, selectors.EVENT_READ, name)

        def watch_exit(proc, name):
            pid = stack.enter_context(os.fdopen(os.pidfd_open(proc.pid), "rb", buffering=0))
            watch(pid, name)

        watch(owner, "client")
        watch_exit(child, "exit")
        if grant_fd is not None:
            watch(grant_fd, "host")
        worker_exited = False
        if worker_exit_fd is not None:
            watch(worker_exit_fd, "worker_exit")
        while child.poll() is None:
            batch = selector.select()
            if any(key.data == "worker_exit" for key, _ in batch):
                worker_exited = True
                selector.unregister(worker_exit_fd)
                if encoding is not None and not prepared_mailbox:
                    encoding.kill()
            for key, _ in batch:
                if key.data == "worker_exit":
                    continue
                if key.data == "exit":
                    break
                if key.data == "record":
                    record = mailbox.recv(17)
                    now = time.monotonic_ns()
                    if slot.register(record, now):
                        events["registered_sample_ns"] = now
                    selector.unregister(mailbox)
                elif key.data == "encoded":
                    selector.unregister(key.fileobj)
                    body = encoded_body(encoding)
                    if prepared_mailbox:
                        accepted = prepared_body(body)
                        owner.sendall(bytes([accepted]))
                        events["prompt_accepted"] = accepted
                        events["prompt_decision_ns"] = time.monotonic_ns()
                        if accepted:
                            pending_body = body
                    elif len(body) == 1052:
                        pending_body = body
                    del body
                elif key.data == "host":
                    command = os.read(grant_fd, 1)
                    selector.unregister(grant_fd)
                    if command not in (b"", b"\x00", b"\x01"):
                        raise ValueError("invalid public grant command")
                    host_granted = command == b"\x01"
                    events.update(host_granted=host_granted, host_decision_ns=time.monotonic_ns())
                else:
                    try:
                        cue = owner.recv(1)
                    except ConnectionResetError:
                        if events.get("client_sha256") != EARLY_CUTOFF_CLIENT or preparation_started:
                            raise
                        # A skipped, unread preload can reset the stream on client exit.
                        events["owner_reset_ns"] = time.monotonic_ns()
                        selector.unregister(owner)
                        continue
                    if prepared_mailbox and cue == b"P":
                        if preparation_started:
                            raise ValueError("duplicate prompt preparation")
                        preparation_started = True
                        events["prompt_query_ns"] = time.monotonic_ns()
                        try:
                            encoding = start_encoder(stack, encoder, prompt)
                        except (OSError, ValueError):
                            owner.sendall(b"\x00")
                            events.update(prompt_accepted=False, prompt_decision_ns=time.monotonic_ns())
                        else:
                            watch_exit(encoding, "encoded")
                    elif cue == b"A":
                        if prepared_mailbox and not accepted:
                            raise ValueError("request cue before private prompt acceptance")
                        if client_sent:
                            raise ValueError("duplicate authenticated request cue")
                        client_sent = True
                        events["request_cue_ns"] = time.monotonic_ns()
                    elif cue:
                        now = time.monotonic_ns()
                        owner.sendall(slot.cutoff(cue, now))
                        events.update(ticket=cue[0], cutoff_query_ns=now, bit=slot.bit)
                    else:
                        selector.unregister(owner)
                if (pending_body is not None and client_sent and host_granted):
                    if not worker_exited and slot.bit is None and time.monotonic_ns() < slot.deadline:
                        action = PublicGrant(policy("grant", 0))
                        try:
                            action.admit(mailbox, pending_body)
                        except OSError:
                            pass
                        else:
                            watch(mailbox, "record")
                        events["public_grant"] = action.record()
                    pending_body = None
                if (not prepared_mailbox and not worker_exited and client_sent and host_granted and encoding is None
                        and slot.bit is None and time.monotonic_ns() < slot.deadline):
                    encoding = start_encoder(stack, encoder, prompt)
                    watch_exit(encoding, "encoded")
    return child.wait()


_PROMPT_RECORD = struct.Struct("=B64s")


def preloaded_record(prompt):
    # Pack the length and padded field into one fixed-size result. A length
    # of 65 represents refusal even though only the first 64 bytes are kept.
    return _PROMPT_RECORD.pack(min(len(prompt), 65), prompt)


# Prepare the entire public fixture inventory once. Choosing a fixture for a
# measured capture only selects an already frozen 65-byte input.
FIXTURE_PROMPT_RECORDS = {name: preloaded_record(prompt.encode()) for name, (prompt, _) in FIXTURE_CASES.items()}


def read_preloaded_record(stream):
    # The final scratch byte receives the overlength probe and is discarded.
    # Buffered binary input preserves short-stream and EOF semantics of read(65).
    scratch = bytearray(66)
    view = memoryview(scratch)
    count = stream.readinto(view[1:])
    if count is None:
        raise BlockingIOError("private prompt input would block")
    scratch[0] = count
    return bytes(view[:65])


def read_fixed_prompt_file(path):
    # EOF is part of the file framing, independent of the encoded prompt length.
    with path.open("rb") as stream:
        record = stream.read(66)
    if len(record) != 65:
        raise ValueError("private prompt file must contain exactly one 65-byte record")
    return record


def preload_client_input(owner, prompt):
    owner.sendall(preloaded_record(prompt))


def run_epoch(client, policy_file, address, notification, seconds, worker, weights,
              encoder, prompt, retire_fd, deliver, events, *, grant_fd=None, record_client_pid=False, public_deadline_ns=None,
              on_launch=None):
    if seconds <= 0:
        raise ValueError("invalid public checkpoint interval")
    if public_deadline_ns is not None and (type(public_deadline_ns) is not int or public_deadline_ns<=0):
        raise ValueError("invalid absolute public checkpoint")
    client_pin = digest(client)
    shared = client_pin in SHARED_ENCODERS
    prepared = shared or client_pin == PREPARED_CLIENT
    if not prepared and client_pin != CLIENT:
        raise ValueError("different epoch client")
    worker_pin = select_worker_pin(worker, (WORKER, FIXED_STACK_WORKER) if shared else (WORKER,))
    events["worker_sha256"] = worker_pin
    for path, expected in ((policy_file, SEPARATE_DEADLINES_POLICY),
                           (encoder, DISPATCH_WORKER)):
        if digest(path) != expected:
            raise ValueError(f"different epoch asset: {path.name}")
    prompt_encoder = encoder
    if prepared:
        prompt_encoder = client.with_name("mailbox-encode")
        expected = SHARED_ENCODERS.get(client_pin, PROMPT_ENCODER)
        if digest(prompt_encoder) != expected:
            raise ValueError("different prepared prompt reader")
        events["prompt_encoder_sha256"] = expected
    mailbox, worker_end = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    owner, client_end = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
    with mailbox, worker_end, owner, client_end, launch_worker(worker, weights, worker_end, worker_pin) as reserved:
        worker_end.close()
        try:
            if client_pin in FIXED_INPUT_CLIENTS:
                preload_client_input(owner, b"hello")
            with ready_worker(reserved, mailbox, events) as worker_exit, retirement(
                    reserved, retire_fd, events, require_confirmation=shared,
                    worker_pidfd=worker_exit.fileno()):
                start = time.monotonic_ns()
                slot = ReceiptSlot(public_deadline_ns if public_deadline_ns is not None else start + seconds * 10**9)
                events.update(start_ns=start, deadline_ns=slot.deadline, client_sha256=client_pin)
                env = dict(os.environ, V3_CHECKPOINT_MONOTONIC_NS=str(slot.deadline),
                           V3_CHECKPOINT_SOCKET=str(notification))
                if shared:
                    env["V3_TRUSTED_CLIENT_ROLE"] = "cover"
                    events["trusted_role"] = "cover"
                command = [client, policy_file, address, "2"]
                # The stack-latch cover client sends its control traffic on fd 0.
                # Give fd 1 the same pipe type as the genuine addressed output.
                output = subprocess.DEVNULL
                if client_pin in FIXED_INPUT_CLIENTS or (client_pin == STACK_LATCH_CLIENT and public_deadline_ns is not None):
                    output = subprocess.PIPE
                with subprocess.Popen(command, env=env, stdin=client_end, stdout=output) as child:
                    if record_client_pid:
                        events["client_pid"] = child.pid
                    client_end.close()
                    try:
                        if on_launch is not None:
                            on_launch(child.pid, env)
                        code = collect(child, owner, mailbox, prompt_encoder, prompt, grant_fd, slot, events, worker_exit,
                                       prepared_mailbox=prepared)
                        events.update(client_exit=code, joined_ns=time.monotonic_ns())
                        record = slot.take_joined_record(code)
                        events.update(take_seen_ns=time.monotonic_ns(), selected=record is not None)
                        if record is not None:
                            answer = decode_record(encoder, record)
                            if answer is not None:
                                deliver(answer)
                                events["delivery_return_ns"] = time.monotonic_ns()
                        return code
                    finally:
                        child.kill()
        finally:
            reserved.kill()


def write_answer(stream, answer):
    remaining = memoryview(answer)
    while remaining:
        try:
            count = stream.write(remaining)
        except InterruptedError:
            continue
        if count is None or not 0 < count <= len(remaining):
            raise OSError("incomplete addressed answer write")
        remaining = remaining[count:]
    stream.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "policy_file", "worker", "weights", "encoder", "notification"):
        parser.add_argument(name, type=Path)
    parser.add_argument("address")
    parser.add_argument("--seconds", type=int, required=True)
    parser.add_argument("--retire-fd", type=int, required=True)
    parser.add_argument("--grant-fd", type=int, help="per-epoch descriptor for the host grant or refusal")
    a = parser.parse_args()

    # Give the bounded answer directly to the descriptor. On a Linux pipe
    # this puts the entire answer in one atomic write; other descriptor
    # types can return short counts and use the same suffix loop.
    with os.fdopen(sys.stdout.fileno(), "wb", buffering=0, closefd=False) as output:
        sys.exit(run_epoch(a.client, a.policy_file, a.address, a.notification, a.seconds,
                           a.worker, a.weights, a.encoder, sys.stdin.buffer,
                           a.retire_fd, lambda answer: write_answer(output, answer), {},
                           grant_fd=a.grant_fd))
