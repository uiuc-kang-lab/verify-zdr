import hashlib
import os
import socket
from pathlib import Path
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest.mock import patch

import host_relay_io as io
from recipient_pair_host import proxy
from replay_session import read_frames
from test_host_exchange_envelope import ARCHIVE, inputs


class Dialogue:
    """Deliver the next flight only when the previous flight has actually been forwarded."""

    def __init__(self, frames, chunk):
        self.frames = frames
        self.chunk = chunk
        self.phase = self.read = self.sent = 0
        self.condition = threading.Condition()
        self.receives = [0] * len(frames)
        self.sends = [0] * len(frames)
        self.buffers = {}
        self.eof = [0, 0]

    def recv(self, side, n):
        with self.condition:
            def ready():
                return (self.phase == len(self.frames) or
                        (self.phase % 2 == side and self.read < len(self.frames[self.phase])))
            if not self.condition.wait_for(ready, timeout=5):
                raise RuntimeError("stalled exchange")
            if self.phase == len(self.frames):
                self.eof[side] += 1
                return b""
            n = min(n, self.chunk) if self.phase >= 2 else n
            data = self.frames[self.phase][self.read:self.read + n]
            self.read += len(data)
            self.receives[self.phase] += 1
            return data

    def sendall(self, dest, data):
        with self.condition:
            current = self.frames[self.phase]
            end = self.sent + len(data)
            if (self.phase % 2 == dest or end > self.read or current[self.sent:end] != data):
                raise ValueError("invalid forwarding")
            self.sent = end
            self.sends[self.phase] += 1
            if end == len(current):
                self.phase += 1
                self.read = self.sent = 0
            self.condition.notify_all()


class Endpoint:
    def __init__(self, dialogue, side):
        self.dialogue, self.side = dialogue, side

    def recv(self, n):
        return self.dialogue.recv(self.side, n)

    def recv_into(self, buf):
        previous = self.dialogue.buffers.setdefault(self.side, buf)
        if buf is not previous or len(buf) != 1:
            raise ValueError("copy worker changed its one-byte buffer")
        data = self.recv(len(buf))
        buf[:len(data)] = data
        return len(data)

    def sendall(self, data):
        source_buf = self.dialogue.buffers.get(1 - self.side)
        if source_buf is not None and source_buf is not data:
            raise ValueError("copy worker replaced its forwarding buffer")
        self.dialogue.sendall(self.side, data)

    def settimeout(self, timeout):
        pass

    def shutdown(self, how):
        pass

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        pass


class RelayIO(unittest.TestCase):
    def test_matched_widths(self):
        arms = {}
        for arm in ("admitted", "refused"):
            path = ARCHIVE / ("counted-" + arm)
            arms[arm] = io.analyze(path, io.envelope.analyze(*inputs(arm)))
            self.assertEqual(list(arms[arm]["wire_bytes"].values()), [36, 4673, 52, 52, 1085, 50, 36])
            self.assertEqual((arms[arm]["post_offer_up"], arms[arm]["post_offer_down"]), (1173, 102))
        self.assertEqual([a["control_completion_bytes"] for a in arms.values()], [4496, 4497])
        self.assertEqual(io.compare(**arms), dict(proxy=-1000, workers=3012, total=2012))
        arms["refused"]["wire_bytes"]["request"] += 1
        with self.assertRaisesRegex(ValueError, "widths differ"):
            io.compare(**arms)

    def test_same_widths_fixed_copy_loop_work(self):
        path = ARCHIVE / "counted-admitted"
        bodies = [(path / name).read_bytes() for name in ("service-challenge.bin", "service-offer.bin")]
        bodies += [bytes(n) for n in (48, 48, 1081, 46)]
        bodies.append(hashlib.sha256(bodies[-1]).digest())
        frames = [len(body).to_bytes(4, "big") + body for body in bodies]
        read_frames(b"".join(frames))
        positive = [len(frame) for frame in frames[2:]]
        for chunk in (65536, 1):
            dialogue = Dialogue(frames, chunk)
            peer, service = (Endpoint(dialogue, side) for side in (0, 1))
            with tempfile.TemporaryDirectory() as tmp, patch("recipient_pair_host.connect", return_value=service):
                class Listener:
                    def accept(self):
                        return peer, (14, 5110)
                proxy(Listener(), 12, 14, time.monotonic() + 10, Path(tmp), {})
                self.assertEqual((Path(tmp) / "service-offer.bin").read_bytes(), bodies[1])
            self.assertEqual(dialogue.receives, [2, 2] + positive)
            self.assertEqual(dialogue.sends, [1, 1] + positive)
            self.assertEqual(dialogue.eof, [1, 1])
            self.assertEqual(set(dialogue.buffers), {0, 1})
            self.assertIsNot(dialogue.buffers[0], dialogue.buffers[1])

    def check_late_upstream(self, *, close_destination):
        # An arbitrary service tail and early EOF must not prevent later client bytes.
        from recipient_pair_host import exact, frame
        client, peer = socket.socketpair()
        service, upstream = socket.socketpair()
        with client, peer, service, upstream, tempfile.TemporaryDirectory() as tmp:
            for sock in (client, peer, service, upstream):
                sock.settimeout(5)
            class Listener:
                def accept(self):
                    return peer, (14, 5110)
            with patch("recipient_pair_host.connect", return_value=upstream), ThreadPoolExecutor(1) as worker:
                task = worker.submit(proxy, Listener(), 12, 14, time.monotonic() + 5, Path(tmp), {})
                challenge, offer = bytes(range(32)), bytes(177)
                client.sendall(len(challenge).to_bytes(4, "big") + challenge)
                self.assertEqual(frame(service, 32, 32), challenge)
                service.sendall(len(offer).to_bytes(4, "big") + offer + b"early reply")
                service.shutdown(socket.SHUT_WR)
                self.assertEqual(frame(client, 177, 177), offer)
                self.assertEqual(exact(client, 11), b"early reply")
                self.assertEqual(client.recv(1), b"")
                if close_destination:
                    service.close()
                    client.sendall(b"x")
                    with self.assertRaises(BrokenPipeError):
                        task.result(timeout=5)
                    return
                client.sendall(b"late" + bytes(range(256)))
                client.shutdown(socket.SHUT_WR)
                self.assertEqual(exact(service, 260), b"late" + bytes(range(256)))
                self.assertEqual(service.recv(1), b"")
                task.result(timeout=5)

    def test_service_half_close_preserves_late_upstream_bytes(self):
        self.check_late_upstream(close_destination=False)

    def test_write_to_closed_service_propagates(self):
        self.check_late_upstream(close_destination=True)

    @unittest.skipUnless(os.getenv("V3_BOUND_RECIPIENT_VERIFIER") and os.getenv("V3_OFFER_VERIFIER"),
                         "set both pinned verifiers for signed epochs")
    def test_signed(self):
        result = io.certified(ARCHIVE, ARCHIVE / "guest-image.json",
                              Path(os.environ["V3_BOUND_RECIPIENT_VERIFIER"]), Path(os.environ["V3_OFFER_VERIFIER"]))
        self.assertEqual(result["refused_minus_admitted"], dict(proxy=-1000, workers=3012, total=2012))
