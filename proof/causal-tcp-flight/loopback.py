"""Deliver fragments from a responder that first receives this native client's actual flight."""
from contextlib import ExitStack
from dataclasses import dataclass
import hashlib
import os
import re
import select
import socket
import subprocess

from second_flight_ingress_vectors import BASE, NAME, digest, exchange, flight, hkdf, invoke, receive
from tcp_reader import HEADER, Material, Reader, queued, require, sha, tcp_pair


OWNERS = (1, 3)


def word(owner, purpose):
    return hashlib.sha256(f"fv-zdr/causal-tcp/v1/{owner}/{purpose}".encode()).digest()


@dataclass(frozen=True)
class Setup:
    secret: bytes
    remote: bytes
    response_coin: bytes
    binding: bytes

    @classmethod
    def public_fixture(cls, owner):
        secret = word(owner, "service")
        return cls(secret, exchange(secret, BASE), word(owner, "response"), word(owner, "binding"))


def send_rows(log, fd):
    # QEMU prints arbitrary guest send buffers in quotes. Their printable bytes
    # can include commas and embedded quote marks. Read the fixed syscall tail.
    rows = []
    prefix = re.compile(rf"^\d+ sendto\({fd},")
    tail = re.compile(r",([0-9]+),MSG_NOSIGNAL,NULL,0\) = (-?[0-9]+)$")
    for line in log.splitlines():
        if prefix.match(line):
            match = tail.search(line)
            require(match is not None, "unexpected native sendto return or argument shape")
            rows.append(tuple(map(int, match.groups())))
    return rows


class ObservedReader(Reader):
    def rows(self, log, operation):
        if operation == "sendto":
            return send_rows(log, self.fd)
        return super().rows(log, operation)


class Generated:
    """Only the responder setup, addressed first packet and current output demand cross this pipe."""

    def __init__(self, stack, binary, setup):
        self.program = stack.enter_context(subprocess.Popen(
            [binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1))
        stack.callback(self.close)
        for owner, s in setup.items():
            result = self.ask("BEGIN", owner, s.secret.hex(), s.response_coin.hex(), s.binding.hex())
            require(result == f"BOUND {owner}", "could not install public responder")

    def close(self):
        self.program.stdin.close()
        try:
            status = self.program.wait(timeout=4)
        except subprocess.TimeoutExpired:
            self.program.kill()
            self.program.wait()
            raise
        require(status == 0, "public responder process failed")

    def ask(self, verb, owner, *args):
        command = " ".join(map(str, (verb, owner, *args)))
        self.program.stdin.write(command + "\n")
        self.program.stdin.flush()
        require(select.select([self.program.stdout], [], [], 10)[0], "public responder stalled")
        answer = self.program.stdout.readline()
        require(answer.endswith("\n"), "public responder ended early")
        return answer.rstrip("\n")

    def accept(self, owner, first):
        require(self.ask("FIRST", owner, first.hex()) == f"READY {owner}", "source rejected the actual first flight")

    def take(self, owner, size):
        line = self.ask("TAKE", owner, size).split()
        require(len(line) == 3 and line[:2] == ["DATA", str(owner)], "source returned a different owner or action")
        output = bytes.fromhex(line[2])
        require(len(output) == size, "source returned a different fragment size")
        return output

    def stop(self, owner):
        require(self.ask("STOP", owner) == f"STOPPED {owner}", "source stop failed")


class Native:
    def __init__(self, qemu, cpu, server, setup):
        self.qemu, self.cpu, self.server, self.setup = qemu, cpu, server, setup
        self.flight, self.offset = {}, {}

    def accept(self, owner, first):
        s = self.setup[owner]
        require(owner not in self.flight and first[:4] == HEADER and len(first) == 52, "native first frame")
        returned = invoke(self.qemu, self.cpu, self.server, s.secret+s.remote+s.binding+s.response_coin+first[4:])
        require(len(returned) == 113 and returned[0] == 1, "native responder did not return a channel")
        self.flight[owner] = HEADER + returned[1:49]
        self.offset[owner] = 0

    def take(self, owner, size):
        start = self.offset[owner]
        out = self.flight[owner][start:start+size]
        require(len(out) == size, "native selection exceeded the generated frame")
        self.offset[owner] += size
        return out

    def stop(self, owner):
        self.flight.pop(owner)
        self.offset.pop(owner)


def expected(owner, s, initiator, first):
    """Independent arithmetic used only by the observer after the client has sent its first flight."""
    ck, h, msg = flight(NAME, digest(digest(NAME+s.binding)+s.remote), initiator, s.remote)
    require(first == HEADER+msg, "selected client first flight differs from independent computation")
    ck, h, reply = flight(ck, h, s.response_coin, exchange(initiator, BASE))
    tx, rx = hkdf(ck, b"")
    return Material(str(owner), initiator+s.remote+s.binding, first, HEADER+reply, tx+rx, s.remote, s.binding, h)


def choose_size(offset, stop, public_history):
    # A length is chosen only after the preceding receiver return is visible.
    frame_remaining = (4 if offset < 4 else 52) - offset
    count = 1 if not public_history else 1 + (public_history[-1] % 19)
    return min(count, frame_remaining, stop-offset)


def exercise(stack, guest, qemu, cpu, responder, setup, coins, stops):
    listener = stack.enter_context(socket.socket(socket.AF_INET, socket.SOCK_STREAM))
    listener.bind(("127.0.0.1", 0))
    listener.listen(len(OWNERS))
    listener.settimeout(15)
    readers = {}
    events = []
    for o in OWNERS:
        s = setup[o]
        # Empty first, second and keys by construction. Reader's prequeue length is zero.
        blank = Material(str(o),coins[o]+s.remote+s.binding,b"",b"",b"",s.remote,s.binding,b"")
        readers[o] = ObservedReader(stack,guest,qemu,cpu,tcp_pair(stack,listener),blank,0)
        require(queued(readers[o].endpoint) == 0 and not readers[o].committed, "nonempty initial socket")
    require(readers[1].fd != readers[3].fd and readers[1].endpoint.getsockname() != readers[3].endpoint.getsockname(),
            "addresses alias the same TCP connection")
    for reader in readers.values():
        reader.start(stack)
    for o, r in readers.items():
        r.sent = receive(r.peer, 52)
        require(r.pending() == [0, 4], "first read was not pending on the empty addressed queue")
        events.append([o, "first", r.sent.hex()])
        responder.accept(o, r.sent)
        events.append([o, "ready"])
        r.material = expected(o, setup[o], coins[o], r.sent)
    reports = {}
    history = b""
    while len(reports) < len(OWNERS):
        order = OWNERS[::-1] if history and history[-1] & 1 else OWNERS
        for o in order:
            if str(o) in reports:
                continue
            r, cut = readers[o], stops[o]
            offset = len(r.committed)
            if offset < cut:
                demand = r.pending()[1]
                take = choose_size(offset,cut,history)
                block = responder.take(o,take)
                r.peer.sendall(block)
                r.committed += block
                if len(r.committed) < 52:
                    r.pending()
                else:
                    r.child.wait(timeout=18)
                rows = r.rows(r.log(), "recvfrom")
                require(rows and rows[-1] == (demand,take)
                        and sum(n for _,n in rows) == len(r.committed),
                        "fragment did not give the observed addressed syscall return")
                events.append([o,"read",demand,block.hex()])
                history += block
            if len(r.committed) == cut:
                responder.stop(o)
                r.seal()
                try:
                    reports[str(o)] = r.finish()
                except ValueError as error:
                    raise ValueError(f"owner {o} fd {r.fd} cut {cut}, original QEMU trace:\n{r.log()}") from error
                require(r.committed == r.material.second[:cut], "actual emitted bytes differ from the independent Noise reference")
                events.append([o, reports[str(o)]["kind"], cut])
    return {"events":events, "client_returns":reports}


def controls(binary, setup):
    with ExitStack() as stack:
        participant = Generated(stack,binary,setup)
        require(participant.ask("TAKE", 1, 4) == "ERROR 1", "early emission accepted")
        require(participant.ask("FIRST", 1, (HEADER+bytes(48)).hex()) == "REJECTED 1", "unauthenticated input advanced")
        require(participant.ask("TAKE", 1, 4) == "ERROR 1", "failed authentication emitted bytes")
        participant.stop(3)
        require(participant.ask("TAKE", 3, 4) == "STOPPED 3", "stopped owner emitted bytes")
    return ["take_before_first", "unauthenticated_first", "take_after_failed_first", "take_after_stop"]


def compare(guest, qemu, cpu, server, binary, stops, *, fresh=False):
    setup = {o:Setup.public_fixture(o) for o in OWNERS}
    with ExitStack() as generators:
        # The source is bound before drawing the fresh initiator inputs, which are never sent down its pipe.
        generator = Generated(generators,binary,setup)
        coins = {o:(os.urandom(32) if fresh else word(o, "initiator")) for o in OWNERS}
        with ExitStack() as reference:
            native = exercise(reference,guest,qemu,cpu,Native(qemu,cpu,server,setup),setup,coins,stops)
        with ExitStack() as candidate:
            generated = exercise(candidate,guest,qemu,cpu,generator,setup,coins,stops)
        require(native == generated, "causal public histories or terminal native client observations differ")
        return generated
