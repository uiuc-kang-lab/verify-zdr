"""Use a sealed ptraced fixture and actual loopback sockets through serial capture."""
import hashlib
import json
import os
from contextlib import nullcontext
from pathlib import Path
import queue
import runpy
import signal
import socket
import stat
import subprocess
import sys
import tempfile
from threading import Event, Thread
import time
import unittest
from unittest.mock import patch

import capture

STOCK = capture.BASE_PATH.with_name("check.py")
FIXTURE = runpy.run_path(str(STOCK))
POLICY = (FIXTURE["ARCHIVE"] / "policy.json").read_bytes()
PROFILE = "fixture-serial-capture"
ADDRESS = FIXTURE["ENROLLED"]


def private_program(port, notices):
    import socket
    frames = FIXTURE["frames"]()
    with socket.create_connection(("127.0.0.1", port), timeout=10) as connection:
        for index, frame in enumerate(frames):
            if index % 2:
                FIXTURE["consume"](connection, frame)
            else:
                connection.sendall(frame)
            if index == 3:
                prompt = sys.stdin.buffer.read(16385)
                allowed = len(prompt) <= 16384
                os.write(notices, b"p" if allowed else b"r")
                if not allowed:
                    return
            if index == 6:
                os.write(notices, b"c")
    sys.stdout.buffer.write(b"fixture private reply marker")


def private_supervise(port, prompt, completion):
    collector = FIXTURE["collector"]
    linux = FIXTURE["linux"]
    binary = Path(sys.executable).read_bytes()
    executable = collector.snapshot("private-serial-fixture", binary)
    read_fd, write_fd = os.pipe()
    child = os.fork()
    if child == 0:
        try:
            os.close(read_fd)
            os.close(prompt)
            os.close(completion)
            os.set_inheritable(write_fd, True)
            linux.ptrace(linux.TRACEME, 0)
            os.kill(os.getpid(), signal.SIGSTOP)
            os.execve(executable, [sys.executable, "-B", __file__, "program", str(port), str(write_fd)], {})
        finally:
            os._exit(127)
    os.close(write_fd)
    descriptor = os.pidfd_open(child)
    try:
        linux.begin_exec(child)
        linux.ptrace(linux.CONT, child)
        ready = os.read(read_fd, 1)
        if ready not in (b"p", b"r"):
            raise ValueError("missing fixture prompt cut")
        collector.publish(collector.PromptNotice(ADDRESS, ready == b"p"), prompt, completion)
        if ready == b"p":
            if os.read(read_fd, 1) != b"c":
                raise ValueError("missing fixture completion")
            collector.publish(collector.LocalCompletion(ADDRESS), prompt, completion)
        if linux.exit_status(linux.wait(child)) != 0:
            raise ValueError("fixture client failed")
    finally:
        linux.terminate(child, descriptor)
        os.close(descriptor)
        os.close(read_fd)
        os.close(executable)


def refusal_relay(listener, errors):
    try:
        listener.settimeout(5)
        peer, _ = listener.accept()
        with peer:
            peer.settimeout(5)
            for index, frame in enumerate(FIXTURE["frames"]()[:4]):
                if index % 2:
                    peer.sendall(frame)
                else:
                    FIXTURE["consume"](peer, frame)
            if peer.recv(1) != b"":
                raise ValueError("unexpected request after refusal")
    except BaseException as error:
        errors.put(error)


def guarded_relay(listener_fd, rejected, route_fd=-1):
    route = nullcontext() if route_fd < 0 else socket.socket(fileno=route_fd)
    with route as inspectable, socket.socket(fileno=listener_fd) as listener, (
            nullcontext() if inspectable is None else inspectable.dup()):
        listener.settimeout(10)
        time.sleep(0.2)
        peer, _ = listener.accept()
        with peer:
            peer.setblocking(False)
            try:
                peer.recv(1)
            except BlockingIOError:
                pass
            else:
                raise ValueError("forwarding began before the relay was ready")
            peer.settimeout(10)
            with peer.dup():
                if rejected:
                    if peer.recv(1) != b"":
                        raise ValueError("bytes forwarded after a rejected custody check")
                    return
                for index, frame in enumerate(FIXTURE["frames"]()):
                    if index % 2:
                        peer.sendall(frame)
                    else:
                        FIXTURE["consume"](peer, frame)


def blocked_relay(listener, errors):
    try:
        listener.settimeout(5)
        peer, _ = listener.accept()
        with peer:
            peer.settimeout(5)
            FIXTURE["consume"](peer, FIXTURE["frames"]()[0])
            if peer.recv(1) != b"":
                raise ValueError("retired serial capture sent extra bytes")
    except BaseException as error:
        errors.put(error)


def cut_relay(frame_index, response_prefix, first_chunk_seen=None, eof=False):
    def relay(listener, errors):
        try:
            listener.settimeout(10)
            peer, _ = listener.accept()
            with peer:
                peer.settimeout(10)
                frames = FIXTURE["frames"]()
                for index, frame in enumerate(frames[:frame_index]):
                    if index % 2:
                        peer.sendall(frame)
                    else:
                        FIXTURE["consume"](peer, frame)
                peer.sendall(frames[frame_index][:response_prefix])
                if first_chunk_seen is not None:
                    if not first_chunk_seen.wait(5):
                        raise ValueError("the first response body receive was not reached")
                    peer.sendall(frames[frame_index][response_prefix:])
                if eof:
                    peer.shutdown(socket.SHUT_WR)
                if peer.recv(1) != b"":
                    raise ValueError("an extra forward operation crossed the selected cut")
        except BaseException as error:
            errors.put(error)
    return relay


class CaptureTest(unittest.TestCase):
    def fixture(self, relay, should_complete, timeout, stop_outstanding=False, private_prompt=None,
                guarded=False, reject_guard=False, route_peer=None, stop_after_response=None, stop_error=None,
                stop_on_complete_response=False, first_chunk_seen=None):
        work = tempfile.TemporaryDirectory(prefix="serial-capture-test-")
        self.addCleanup(work.cleanup)
        output = Path(work.name) / "session"
        output.mkdir()
        protected = output.with_name("protected.json")
        binary = Path(sys.executable).read_bytes()
        calls = []
        errors = queue.Queue()
        admitted = Event()
        owner = []
        prompt_fd = None
        if private_prompt is not None:
            protected_prompt = tempfile.TemporaryFile()
            self.addCleanup(protected_prompt.close)
            protected_prompt.write(private_prompt)
            protected_prompt.seek(0)
            prompt_fd = protected_prompt.fileno()

        class CountedGate(capture.SerialSockets):
            def recv(self, leg, demand):
                calls.append((leg.value, "recv", demand))
                part = super().recv(leg, demand)
                if first_chunk_seen is not None and leg is capture.Leg.RELAY and demand == 61470:
                    first_chunk_seen.set()
                return part

            def send(self, leg, part):
                calls.append((leg.value, "send", len(part)))
                return super().send(leg, part)

            def _invoke(self, leg, method, demand, callback):
                if stop_outstanding and leg is capture.Leg.RELAY and method is capture.Method.RECEIVE:
                    def reached():
                        admitted.set()
                        return callback()
                    return super()._invoke(leg, method, demand, reached)
                return super()._invoke(leg, method, demand, callback)

        def register_stop(stop):
            def controller():
                if admitted.wait(5):
                    stop()
                else:
                    errors.put(ValueError("the fixture did not reach its enrolled operation"))
            owner.append(Thread(target=controller))
            owner[0].start()

        with FIXTURE["listener"]() as local, FIXTURE["listener"]() as remote:
            guard = {}
            route_mock = nullcontext()
            if guarded:
                route_fd = -1
                pass_fds = (remote.fileno(),)
                if route_peer is not None:
                    fixture_socket, fixture_peer = socket.socketpair()
                    self.addCleanup(fixture_socket.close)
                    self.addCleanup(fixture_peer.close)
                    route_fd = fixture_socket.fileno()
                    pass_fds += (route_fd,)
                    inode = os.fstat(route_fd).st_ino
                    sample_globals = capture.VSOCK["sample_peer"].__globals__
                    read_socket = sample_globals["read_connected"]

                    def fixture_vsock(stream):
                        info = os.fstat(stream.fileno())
                        if info.st_ino != inode:
                            return read_socket(stream)
                        return capture.VSOCK["SocketSample"](
                            (info.st_dev, inode), capture.VSOCK["cookie"](stream.fileno()), (3, 47777), route_peer)

                    route_mock = patch.dict(sample_globals, {"read_connected": fixture_vsock})
                server = subprocess.Popen([sys.executable, "-B", __file__, "guarded-relay", str(remote.fileno()),
                                           str(int(reject_guard)), str(route_fd)], pass_fds=pass_fds)
                self.addCleanup(server.wait)
                self.addCleanup(lambda: server.kill() if server.poll() is None else None)
                pidfd = os.pidfd_open(server.pid)
                self.addCleanup(os.close, pidfd)
                ticks = int(Path(f"/proc/{server.pid}/stat").read_text().rpartition(") ")[2].split()[19])
                guard = {"relay_authorization": {"pid": server.pid, "start_ticks": ticks,
                                                  "executable_sha256": capture.sha(binary)},
                         "relay_pidfd": pidfd}
                if route_peer is not None:
                    guard["relay_authorization"].update(enclave_cid=34, guest_port=5000)
            else:
                server = Thread(target=relay, args=(remote, errors))
                server.start()
            pipes = capture.BASE["open_session"](ADDRESS)
            _, p, c = pipes
            program = STOCK if private_prompt is None else __file__
            command = [sys.executable, "-B", program, "supervise", str(local.getsockname()[1]), str(p), str(c)]
            args = (command, pipes, ADDRESS, local, remote.getsockname()[1], capture.sha(binary),
                    len(binary), POLICY, output, protected, PROFILE, time.monotonic() + timeout)
            try:
                with patch.object(capture, "SerialSockets", CountedGate), route_mock:
                    if stop_after_response is not None or stop_on_complete_response:
                        with (nullcontext() if stop_error is None else self.assertRaisesRegex(ValueError, stop_error)):
                            capture.run_capture(*args, stop_after_response=stop_after_response,
                                                stop_on_complete_response=stop_on_complete_response)
                    elif private_prompt is not None:
                        capture.run_capture(*args, prompt_input_fd=prompt_fd)
                    elif reject_guard:
                        with patch.object(capture.RelaySamples, "check",
                                          side_effect=ValueError("fixture custody lost")):
                            with self.assertRaisesRegex(ValueError, "fixture custody lost"):
                                capture.run_capture(*args, **guard)
                    elif should_complete:
                        capture.run_capture(*args, **guard)
                    elif stop_outstanding:
                        with self.assertRaises(capture.ScheduleStopped):
                            capture.run_capture(*args, register_stop=register_stop)
                    else:
                        with self.assertRaises(TimeoutError):
                            capture.run_capture(*args)
            finally:
                if guarded:
                    self.assertEqual(server.wait(timeout=6), 0)
                else:
                    server.join(timeout=6)
                for thread in owner:
                    thread.join(timeout=6)
                    self.assertFalse(thread.is_alive())
            if not guarded:
                self.assertFalse(server.is_alive())
            if not errors.empty():
                raise errors.get()
        raw = (output / "socket-returns.json").read_bytes()
        timed = json.loads(raw)
        journal = json.loads(protected.read_bytes())
        rows = journal["serial"]["returned"]
        if journal["serial"]["outstanding"] is not None:
            rows = [*rows, journal["serial"]["outstanding"]]
        self.assertEqual(calls, [(row["leg"], row["method"], row["demand"]) for row in rows])
        committed = [row for row in journal["serial"]["returned"] if row["ending"] is None]
        tcp = capture.RECORDER["tcp"]
        digest = hashlib.sha256(tcp.DOMAIN)
        for serial, row in zip(committed, timed["calls"], strict=True):
            part = bytes.fromhex(serial["transferred_hex"])
            self.assertEqual((serial["leg"], serial["method"], serial["demand"], len(part)), tuple(row[:4]))
            tcp.add_bytes(digest, *row[:3], part, *row[4:])
        self.assertEqual(digest.hexdigest(), timed["calls_and_public_bytes_sha256"])
        self.assertEqual(journal["socket_returns_sha256"], capture.sha(raw))
        self.assertEqual(journal["serial"]["epoch"], PROFILE)
        self.assertEqual(journal["serial"]["address"], ADDRESS)
        self.assertLessEqual(journal["stop_before_ns"], journal["stop_after_ns"])
        self.assertTrue(all(row[5] <= journal["stop_before_ns"] for row in timed["calls"]))
        self.assertEqual(stat.S_IMODE(protected.stat().st_mode), 0o600)
        self.assertEqual(journal["completed_fixture"], should_complete)
        self.assertEqual(journal["challenge"], FIXTURE["frames"]()[0][4:].hex())
        return output, journal

    def test_complete_original_forwarder_is_mediated(self):
        output, journal = self.fixture(FIXTURE["relay"], True, 10)
        self.assertEqual((output / "public-frames.bin").read_bytes(),
                         (FIXTURE["ARCHIVE"] / "public-frames.bin").read_bytes())
        self.assertEqual(journal["ownership_checks"], ["offer", "second", "response"])
        self.assertEqual([row["event"] for row in journal["observations"]], ["prompt", "local_completion"])
        self.assertEqual(journal["serial"]["ending"], "stopped")
        self.assertEqual(journal["serial"]["returned"][-1]["transferred_hex"], "")

    def test_timeout_retains_challenge_and_original_prefix(self):
        _, journal = self.fixture(blocked_relay, False, 1)
        self.assertEqual(journal["observations"], [])
        self.assertEqual(journal["ownership_checks"], [])
        self.assertEqual(journal["serial"]["ending"], "timeout")
        self.assertIsNone(journal["serial"]["outstanding"])
        self.assertEqual(journal["serial"]["returned"][-1], {
            "ordinal": len(journal["serial"]["returned"]) - 1,
            "leg": "upstream_relay", "method": "recv", "demand": 4,
            "transferred_hex": None, "ending": "timeout",
        })

    def test_controller_stops_an_outstanding_relay_receive(self):
        _, journal = self.fixture(blocked_relay, False, 10, stop_outstanding=True)
        self.assertEqual(journal["observations"], [])
        self.assertEqual(journal["serial"]["ending"], "stopped")
        self.assertEqual(journal["serial"]["outstanding"], {
            "ordinal": len(journal["serial"]["returned"]), "leg": "upstream_relay", "method": "recv", "demand": 4,
        })

    def response_before_forward(self, ordinal, demand, offered, part):
        nomination = {"address": ADDRESS, "ordinal": ordinal, "leg": "upstream_relay", "method": "recv", "demand": demand}
        output, journal = self.fixture(cut_relay(5, offered), False, 10, stop_after_response=nomination)
        self.assertEqual((output / "public-frames.bin").read_bytes(), b"".join(FIXTURE["frames"]()[:5]))
        self.assertEqual(journal["ownership_checks"], ["offer", "second"])
        self.assertEqual([row["event"] for row in journal["observations"]], ["prompt"])
        self.assertEqual(journal["serial"]["ending"], "stopped")
        self.assertIsNone(journal["serial"]["outstanding"])
        last = journal["serial"]["returned"][-1]
        self.assertEqual(last, {**{k: nomination[k] for k in ("ordinal", "leg", "method", "demand")},
                                "ending": None, "transferred_hex": part.hex()})
        source = runpy.run_path(str(capture.PROOF / "padded-native-v2-serial-return-source/project.py"))
        returned = source["project"](
            (output / "socket-returns.json").read_bytes(), output.with_name("protected.json").read_bytes(),
            frame=FIXTURE["frames"]()[5], request=nomination, authorized_request=nomination,
            address=ADDRESS, launch_id=PROFILE, challenge=journal["challenge"], client_sha256=journal["client_sha256"],
            policy_sha256=journal["policy_sha256"], profile_sha256=capture.profile(), platform=journal["platform"])
        self.assertEqual(returned["observation"]["returned"]["bytes"], last["transferred_hex"])

    def test_nominated_response_cut_keeps_returned_header_before_any_forward(self):
        self.response_before_forward(15, 4, 4, FIXTURE["frames"]()[5][:4])

    def test_nominated_response_cut_keeps_short_body_before_any_forward(self):
        self.response_before_forward(16, 61470, 20, FIXTURE["frames"]()[5][4:20])

    def test_matching_relay_receive_on_offer_does_not_become_a_response(self):
        nomination = {"address": ADDRESS, "ordinal": 3, "leg": "upstream_relay", "method": "recv", "demand": 4}
        output, journal = self.fixture(cut_relay(1, 4), False, 10, stop_after_response=nomination,
                                       stop_error="original response frontier")
        self.assertEqual((output / "public-frames.bin").read_bytes(), FIXTURE["frames"]()[0])
        self.assertEqual(journal["serial"]["returned"][-1]["transferred_hex"], FIXTURE["frames"]()[1][:4].hex())
        self.assertIsNone(journal["serial"]["outstanding"])

    def test_complete_response_stop_resolves_the_actual_last_chunk_and_full_frame(self):
        first_chunk_seen = Event()
        relay = cut_relay(5, 15, first_chunk_seen=first_chunk_seen)
        output, journal = self.fixture(relay, False, 10, stop_on_complete_response=True,
                                       first_chunk_seen=first_chunk_seen)
        source_frame = output / "complete-response-frame.bin"
        source_request = output / "complete-response-request.json"
        for path in (source_frame, source_request):
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
        frame = source_frame.read_bytes()
        self.assertEqual(frame, FIXTURE["frames"]()[5])
        self.assertEqual((output / "public-frames.bin").read_bytes(), b"".join(FIXTURE["frames"]()[:5]))
        self.assertEqual(journal["ownership_checks"], ["offer", "second"])
        self.assertEqual([row["event"] for row in journal["observations"]], ["prompt"])
        last = journal["serial"]["returned"][-1]
        nomination = json.loads(source_request.read_bytes())
        self.assertEqual(nomination, {"address": ADDRESS, **{k: last[k] for k in ("ordinal", "leg", "method", "demand")}})
        self.assertIsNone(journal["serial"]["outstanding"])
        self.assertEqual(len(bytes.fromhex(last["transferred_hex"])), last["demand"])
        self.assertLess(last["demand"], len(frame) - 4)
        source = runpy.run_path(str(capture.PROOF / "padded-native-v2-serial-return-source/project.py"))
        result = source["project"](
            (output / "socket-returns.json").read_bytes(), output.with_name("protected.json").read_bytes(),
            frame=FIXTURE["frames"]()[5], request=nomination, authorized_request=nomination,
            address=ADDRESS, launch_id=PROFILE, challenge=journal["challenge"], client_sha256=journal["client_sha256"],
            policy_sha256=journal["policy_sha256"], profile_sha256=capture.profile(), platform=journal["platform"])
        self.assertEqual(result["geometry"]["after_have"], len(frame) - 4)
        self.assertEqual(result["observation"]["returned"]["bytes"], last["transferred_hex"])

    def test_incomplete_response_preserves_actual_eof_without_complete_evidence(self):
        output, journal = self.fixture(cut_relay(5, 15, eof=True), False, 10,
                                       stop_on_complete_response=True,
                                       stop_error="connection closed before completing")
        self.assertEqual(journal["serial"]["returned"][-1]["transferred_hex"], "")
        self.assertEqual((output / "public-frames.bin").read_bytes(), b"".join(FIXTURE["frames"]()[:5]))
        self.assertFalse((output / "complete-response-frame.bin").exists())
        self.assertFalse((output / "complete-response-request.json").exists())


class PrivateCaptureTest(unittest.TestCase):
    fixture = CaptureTest.fixture

    def project(self, output, journal):
        verifier = capture.PROOF / "padded-native-v2-serial-stop-projection/verify.py"
        return runpy.run_path(str(verifier))["verify"](
            (output / "socket-returns.json").read_bytes(), output.with_name("protected.json").read_bytes(),
            address=ADDRESS, launch_id=PROFILE, challenge=journal["challenge"],
            client_sha256=journal["client_sha256"], policy_sha256=journal["policy_sha256"],
            profile_sha256=capture.profile(), platform=journal["platform"],
        )

    def test_protected_prompt_transfers_without_logging_its_contents_or_result(self):
        private = b"distinct fixture private prompt"
        output, journal = self.fixture(FIXTURE["relay"], False, 10, private_prompt=private)
        summary = json.loads((output / "summary.json").read_bytes())
        self.assertEqual(summary["input_mode"], "protected_fd")
        self.assertNotIn("prompt", summary)
        self.assertNotIn("answer", summary)
        self.assertEqual([(row["event"], row.get("accepted")) for row in journal["observations"]],
                         [("prompt", True), ("local_completion", None)])
        projected = self.project(output, journal)
        self.assertEqual(projected["input_mode"], "protected_fd")
        self.assertIs(projected["prompt"], True)
        self.assertIs(projected["local_completion"], True)
        self.assertIsNone(projected["service_confirmation"])
        for path in output.iterdir():
            self.assertNotIn(private, path.read_bytes())
            self.assertNotIn(b"fixture private reply marker", path.read_bytes())

    def test_protected_oversize_prompt_freezes_at_negative_notice(self):
        output, journal = self.fixture(refusal_relay, False, 10, private_prompt=b"x" * 65536)
        self.assertEqual([(row["event"], row.get("accepted")) for row in journal["observations"]],
                         [("prompt", False)])
        self.assertEqual(journal["serial"]["ending"], "stopped")
        self.assertIsNone(journal["serial"]["outstanding"])
        self.assertLessEqual(journal["observations"][0]["received_ns"], journal["stop_before_ns"])
        self.assertEqual((output / "public-frames.bin").read_bytes(), b"".join(FIXTURE["frames"]()[:4]))
        projected = self.project(output, journal)
        self.assertEqual(projected["input_mode"], "protected_fd")
        self.assertIs(projected["prompt"], False)
        self.assertIsNone(projected["local_completion"])


class GuardedCaptureTest(unittest.TestCase):
    fixture = CaptureTest.fixture
    project = PrivateCaptureTest.project

    def test_owned_relay_is_sampled_before_each_upstream_call(self):
        output, journal = self.fixture(None, True, 10, guarded=True)
        custody = self.project(output, journal)["relay_custody"]
        self.assertEqual(len(custody["binding"]["relay_fds"]), 2)
        upstream = [row for row in journal["serial"]["returned"] if row["leg"] == "upstream_relay"]
        self.assertEqual([row[:3] for row in custody["checks"]],
                         [[row["ordinal"], row["method"], row["demand"]] for row in upstream])
        self.assertGreater(len(upstream), 0)
        custody["checks"][0][0] += 1
        journal["relay_custody"] = custody
        output.with_name("protected.json").write_text(json.dumps(journal))
        with self.assertRaisesRegex(ValueError, "different operation or wrapper bracket"):
            self.project(output, journal)

    def test_custody_failure_keeps_the_prefix_without_forwarding_upstream(self):
        output, journal = self.fixture(None, False, 10, guarded=True, reject_guard=True)
        projection = self.project(output, journal)
        self.assertEqual(projection["ending"], "stopped")
        self.assertEqual(projection["relay_custody"]["checks"], [])
        self.assertIsNone(projection["admitted_callback"])
        self.assertTrue(all(row["leg"] == "client_loopback" for row in journal["serial"]["returned"]))
        self.assertEqual(projection["challenge_bytes_observed"], 32)

    def test_mocked_connected_vsock_route_reaches_the_original_upstream_calls(self):
        output, journal = self.fixture(None, True, 10, guarded=True, route_peer=(34, 5000))
        custody = self.project(output, journal)["relay_custody"]
        self.assertEqual(custody["vsock_binding"]["socket"]["peer"], [34, 5000])
        self.assertEqual(custody["vsock_binding"]["socket"]["local"], [3, 47777])
        self.assertFalse(set(custody["vsock_binding"]["relay_fds"]) & set(custody["binding"]["relay_fds"]))
        self.assertGreater(len(custody["checks"]), 0)
        journal["relay_custody"]["vsock_binding"]["socket"]["peer"][0] = 35
        output.with_name("protected.json").write_text(json.dumps(journal))
        with self.assertRaisesRegex(ValueError, "differs from the actual authorized route"):
            self.project(output, journal)


if __name__ == "__main__":
    helpers = {"program": private_program, "supervise": private_supervise, "guarded-relay": guarded_relay}
    if len(sys.argv) > 1 and sys.argv[1] in helpers:
        helpers[sys.argv[1]](*map(int, sys.argv[2:]))
    else:
        unittest.main()
