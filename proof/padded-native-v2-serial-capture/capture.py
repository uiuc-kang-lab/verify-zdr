"""Opt in to serial transport for the protected native V2 capture."""
import argparse
from contextlib import ExitStack
from dataclasses import asdict
import fcntl
import json
import math
import os
from pathlib import Path
import platform
import runpy
import socket
import subprocess
import sys
from threading import Lock
import time

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE_PATH = PROOF / "padded-native-v2-protected-capture/capture.py"
STOP = PROOF / "padded-native-v2-stop-capture"
RELAY_GUARD = PROOF / "padded-native-upstream-relay-custody/guard.py"
VSOCK_GUARD = PROOF / "padded-native-vsock-peer-custody/peer.py"
BASE = runpy.run_path(str(BASE_PATH))
sys.path.insert(0, str(STOP))
try:
    RECORDER = runpy.run_path(str(STOP / "record.py"))
    from verify import object_fields
finally:
    sys.path.remove(str(STOP))
GUARD = runpy.run_path(str(RELAY_GUARD))
VSOCK = runpy.run_path(str(VSOCK_GUARD))

from serial_v2_sockets import Leg, Method, Prefix, Request, SerialSockets
from serial_v2_schedule import Ending, ScheduleStopped

SCHEMA = "fv-zdr/native-v2-serial-capture/v1"
dev = BASE["dev"]
sha = BASE["sha"]
RESPONSE_PHASE = dev.padded.NAMES.index("response")


def profile():
    inherited = {"proof/" + name: digest for name, digest in RECORDER["profile"]().items()}
    sources = (Path(__file__).resolve(), BASE_PATH, RELAY_GUARD, VSOCK_GUARD, Path(dev.__file__).resolve(),
               Path(dev.observer.__file__).resolve(), Path(dev.padded.__file__).resolve(),
               ROOT / "tee/release/observer_tcp_returns.py",
               ROOT / "tee/release/run_padded_v2.py", ROOT / "tee/release/serial_v2_schedule.py",
               ROOT / "tee/release/serial_v2_sockets.py")
    return inherited | {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in sources}


class MediatedSocket:
    """Socket-shaped view with dispatch of each data operation through SerialSockets."""
    def __init__(self, stream, serial, leg, relay_custody=None):
        self._stream = stream
        self._serial = serial
        self._leg = leg
        self._relay_custody = relay_custody

    def recv(self, demand):
        if self._relay_custody is not None:
            self._relay_custody.check(self._stream, "recv", demand)
        return self._serial.recv(self._leg, demand)

    def send(self, offered):
        offered = bytes(offered)
        if self._relay_custody is not None:
            self._relay_custody.check(self._stream, "send", len(offered))
        return self._serial.send(self._leg, offered)

    def settimeout(self, seconds):
        self._stream.settimeout(seconds)

    def getpeername(self):
        return self._stream.getpeername()

    def getsockname(self):
        return self._stream.getsockname()


class RelaySamples:
    def __init__(self, trace, authorization, pidfd):
        self.trace = trace
        self.authorization = dict(authorization)
        self.pidfd = pidfd
        self.guard = None
        self.binding = None
        self.vsock_binding = None
        self.enrollment_ns = None
        self.samples = []

    def enroll(self, stream, resources, deadline):
        while True:
            before = self.trace.elapsed_ns()
            try:
                with ExitStack() as trial:
                    options = {"pid": self.authorization["pid"], "pidfd": self.pidfd,
                               "expected_start_ticks": self.authorization["start_ticks"]}
                    vsock_binding = None
                    if "enclave_cid" in self.authorization:
                        guard = trial.enter_context(VSOCK["RelayVsockCustody"](
                            stream, **options, expected_relay_sha256=self.authorization["executable_sha256"],
                            expected_cid=self.authorization["enclave_cid"], expected_port=VSOCK["GUEST_PORT"]))
                        vsock_binding = guard.check(stream)
                        binding = guard.tcp.check(stream)
                    else:
                        guard = trial.enter_context(GUARD["RelayCustody"](
                            stream, **options, expected_sha256=self.authorization["executable_sha256"]))
                        binding = guard.check(stream)
                    if len(binding.relay_fds) < 2:
                        raise GUARD["RelayNotAccepted"]("waiting for the selected relay's TCP duplicate")
                    if len(binding.relay_fds) != 2:
                        raise ValueError("different selected relay descriptor geometry")
                    if vsock_binding is not None:
                        if len(vsock_binding.relay_fds) < 2:
                            raise VSOCK["VsockNotConnected"]("waiting for the selected relay's VSOCK duplicate")
                        if len(vsock_binding.relay_fds) != 2:
                            raise ValueError("different selected VSOCK descriptor geometry")
                    resources.enter_context(trial.pop_all())
                    self.guard = guard
                    self.binding = asdict(binding)
                    self.vsock_binding = None if vsock_binding is None else asdict(vsock_binding)
                    self.enrollment_ns = [before, self.trace.elapsed_ns()]
                    return
            except (GUARD["RelayNotAccepted"], VSOCK["TCP"]["RelayNotAccepted"], VSOCK["VsockNotConnected"]):
                time.sleep(min(0.01, dev.observer._remaining(deadline)))

    def check(self, stream, method, demand):
        before = self.trace.elapsed_ns()
        self.guard.check(stream)
        self.samples.append([len(self.trace.rows), method, demand, before, self.trace.elapsed_ns()])

    def record(self, prefix):
        reached = 0 if prefix is None else len(prefix.returned) + (prefix.outstanding is not None)
        result = {**self.authorization, "binding": self.binding, "enrollment_ns": self.enrollment_ns,
                  "checks": [row for row in self.samples if row[0] < reached]}
        if "enclave_cid" in self.authorization:
            result["vsock_binding"] = self.vsock_binding
        return result


class CaptureCut:
    def __init__(self, trace, serial, journal, private_prompt=False):
        self._trace = trace
        self._serial = serial
        self._journal = journal
        self._private_prompt = private_prompt
        self._lock = Lock()
        self._cut = None

    def stop(self):
        """Collect the final cut once and bracket that action on the original clock."""
        with self._lock:
            return self._freeze()

    def _freeze(self):
        if self._cut is None:
            before = self._trace.elapsed_ns()
            prefix = self._serial.stop()
            after = self._trace.elapsed_ns()
            self._cut = before, after, prefix
        return self._cut

    def poll_prompt(self):
        with self._lock:
            if self._cut is not None:
                raise ScheduleStopped("the trusted capture has stopped")
            notice = self._journal.poll_prompt()
            if self._private_prompt and notice is not None and notice.accepted is False:
                self._freeze()
                raise PromptDeclined()
            return notice

    def poll_completion(self):
        with self._lock:
            if self._cut is not None:
                raise ScheduleStopped("the trusted capture has stopped")
            return self._journal.poll_completion()


class PromptDeclined(Exception):
    """End private capture at the original addressed negative prompt notice."""


class NominatedResponseReturned(Exception):
    """End protected capture after the selected logged receive."""


def stop_request(value, address):
    request_fields = {"address", "ordinal", "leg", "method", "demand"}
    uint64 = RECORDER["uint64"]
    if (type(value) is not dict or value.keys() != request_fields
            or not uint64(value["address"]) or value["address"] != address
            or not uint64(value["ordinal"]) or value["ordinal"] >= RECORDER["tcp"].MAX_CALLS
            or type(value["leg"]) is not str or value["leg"] != Leg.RELAY.value
            or type(value["method"]) is not str or value["method"] != Method.RECEIVE.value
            or not uint64(value["demand"]) or not 0 < value["demand"] <= dev.padded.WIDTHS[RESPONSE_PHASE][1]):
        raise ValueError("expected a protected nomination of an exact addressed relay response receive")
    return dict(value)


def validate_stop_controls(register_stop, stop_after_response, stop_on_complete_response):
    if type(stop_on_complete_response) is not bool:
        raise ValueError("complete response stop control must be Boolean")
    if sum((register_stop is not None, stop_after_response is not None, stop_on_complete_response)) > 1:
        raise ValueError("use one protected capture stop controller")


def complete_response(cursor):
    if (cursor.phase == RESPONSE_PHASE and not cursor.closed and cursor.sent == 0 and cursor.size is not None
            and len(cursor.body) == cursor.size):
        return bytes(cursor.header + cursor.body)
    return None


class ResponseStopLog(RECORDER["Log"]):
    """Check the selected committed wrapper row before the forwarder proceeds."""

    def __init__(self, nomination, address, stop_on_complete_response):
        super().__init__()
        self.address = address
        self.nomination = None if nomination is None else stop_request(nomination, address)
        self.cursor = self.new_cursor(None) if stop_on_complete_response else None
        self.cut = None
        self.completed_response = None

    @staticmethod
    def new_cursor(challenge):
        return runpy.run_path(str(STOP / "verify.py"))["Cursor"](challenge)

    def returned(self, leg, method, demand, part, before_ns, after_ns):
        super().returned(leg, method, demand, part, before_ns, after_ns)
        ordinal = len(self.rows) - 1
        nomination = self.nomination
        candidate = None
        if self.cursor is not None:
            cursor = self.cursor
            # Before the challenge's final chunk the stock replay can learn it
            # from the actual client receive. Frozen replay checks it again.
            if (cursor.phase == 0 and method == "recv" and cursor.size == 32 and cursor.expected() == (leg, method, demand)
                    and len(cursor.body) + len(part) == cursor.size):
                cursor.challenge = bytes(cursor.body) + part
            cursor.returned(leg, method, demand, part, before_ns)
            candidate = complete_response(cursor)
            if candidate is None:
                return
            nomination = stop_request(
                {"address": self.address, "ordinal": ordinal, "leg": leg, "method": method, "demand": demand},
                self.address)
        elif ordinal != nomination["ordinal"]:
            return

        cursor = self.frozen_response(nomination)
        if candidate is not None:
            frame = complete_response(cursor)
            if frame != candidate:
                raise ValueError("complete response differs from the frozen serial prefix")
            self.completed_response = (nomination, frame)
        raise NominatedResponseReturned()

    def frozen_response(self, nomination):
        stop_before, _, prefix = self.cut.stop()
        if (prefix.address != self.address or prefix.outstanding is not None
                or prefix.ending is not Ending.STOPPED or len(prefix.returned) != len(self.rows)):
            raise ValueError("nominated receive differs from the frozen serial prefix")
        challenge = reached_challenge(prefix)
        if challenge is None:
            raise ValueError("nominated receive did not reach the original response frontier")
        cursor = self.new_cursor(bytes.fromhex(challenge))
        previous_after = 0
        for ordinal, (row, logged, saved) in enumerate(zip(prefix.returned, self.rows, self.parts, strict=True)):
            op = row.request
            if (row.ending is not None or row.transferred is None or op.ordinal != ordinal
                    or [op.leg.value, op.method.value, op.demand, len(row.transferred)] != logged[:4]
                    or row.transferred.hex() != saved or not previous_after <= logged[4] <= logged[5] <= stop_before):
                raise ValueError("nominated receive differs from the frozen serial prefix")
            if ordinal == nomination["ordinal"]:
                if (cursor.phase != RESPONSE_PHASE or cursor.sent or cursor.expected() != tuple(logged[:3])
                        or {**request(op), "address": prefix.address} != nomination):
                    raise ValueError("nominated receive did not reach the original response frontier")
            cursor.returned(*logged[:3], row.transferred, logged[4])
            previous_after = logged[5]
        return cursor

    def write_completed_response(self, output):
        if self.completed_response is None:
            return
        nomination, frame = self.completed_response
        path = output / "complete-response-frame.bin"
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        with os.fdopen(fd, "wb") as stream:
            stream.write(frame)
        BASE["protect"](output / "complete-response-request.json", nomination)


def request(row: Request):
    return {"ordinal": row.ordinal, "leg": row.leg.value, "method": row.method.value, "demand": row.demand}


def serial_record(prefix: Prefix):
    return {
        "epoch": prefix.epoch, "address": prefix.address,
        "returned": [dict(request(row.request),
                          transferred_hex=None if row.transferred is None else row.transferred.hex(),
                          ending=None if row.ending is None else row.ending.value)
                     for row in prefix.returned],
        "outstanding": None if prefix.outstanding is None else request(prefix.outstanding),
        "ending": None if prefix.ending is None else prefix.ending.value,
    }


def reached_challenge(prefix):
    received = bytearray()
    for row in () if prefix is None else prefix.returned:
        if row.request.leg is not Leg.CLIENT or row.request.method is not Method.RECEIVE or not row.transferred:
            break
        received.extend(row.transferred)
        if len(received) >= 4 and received[:4] != b"\x00\x00\x00\x20":
            break
        if len(received) == 36:
            return received[4:].hex()
    return None


def write_stop(cut, journal, trace, address, launch_id, binary_pin, approved, output, protected, report,
               ownership_checks, completed, relay_custody=None):
    if cut is None:
        stop_before = stop_after = trace.elapsed_ns()
        prefix = None
    else:
        stop_before, stop_after, prefix = cut.stop()
    challenge = reached_challenge(prefix)
    sockets, old = journal.stop(launch_id, challenge)
    record = {
        "schema": SCHEMA, "platform": "linux-" + platform.machine(), "clock": old["clock"],
        "launch_id": launch_id, "address": address, "challenge": challenge,
        "client_sha256": binary_pin, "policy_sha256": sha(approved),
        "socket_returns_sha256": sha(sockets), "profile_sha256": profile(),
        "stop_before_ns": stop_before, "stop_after_ns": stop_after,
        "serial": None if prefix is None else serial_record(prefix),
        "observations": old["observations"], "ownership_checks": ownership_checks,
        "input_mode": report.get("input_mode", "public_fixture"),
        "completed_fixture": completed,
    }
    if relay_custody is not None:
        record["relay_custody"] = relay_custody.record(prefix)
    with (output / "socket-returns.json").open("xb") as file:
        file.write(sockets)
    BASE["protect"](protected, record)
    with (output / "summary.json").open("x") as file:
        json.dump(dict(report, completed_fixture=completed), file, indent=2)
        file.write("\n")


def run_capture(command, pipes, address, peer_listener, upstream_port, binary_pin, binary_size,
                approved, output, protected, launch_id, deadline, register_stop=None, prompt_input_fd=None,
                relay_authorization=None, relay_pidfd=None, stop_after_response=None, stop_on_complete_response=False):
    """Give an enrolled trusted owner the optional stop callback before forwarding."""
    validate_stop_controls(register_stop, stop_after_response, stop_on_complete_response)
    observed_stop = stop_after_response is not None or stop_on_complete_response
    trace = (ResponseStopLog(stop_after_response, address, stop_on_complete_response)
             if observed_stop else RECORDER["Log"]())
    ingress, prompt_writer, completion_writer = pipes
    journal = RECORDER["Recorder"](ingress, trace, address)
    relay_custody = None if relay_authorization is None else RelaySamples(trace, relay_authorization, relay_pidfd)
    private_prompt = prompt_input_fd is not None
    report = {"observed_payload_bytes": {}, "client_sha256": binary_pin, "policy_sha256": sha(approved),
              "token_limit": 2}
    if private_prompt:
        report["input_mode"] = "protected_fd"
    else:
        report["prompt"] = "hello"
    child = cut = local = None
    completed = False
    with ExitStack() as resources:
        try:
            try:
                child = resources.enter_context(subprocess.Popen(
                    command, stdin=prompt_input_fd if private_prompt else subprocess.PIPE,
                    stdout=subprocess.DEVNULL if private_prompt else subprocess.PIPE,
                    stderr=subprocess.DEVNULL, pass_fds=(prompt_writer, completion_writer)))
            finally:
                os.close(prompt_writer)
                os.close(completion_writer)
            if not private_prompt:
                child.stdin.write(b"hello")
                child.stdin.close()
                child.stdin = None
            peer = resources.enter_context(BASE["accept"](peer_listener, child, deadline))
            peer_listener.close()
            owner = BASE["BoundClient"](child, peer, binary_pin, binary_size)
            resources.callback(owner.close)
            relay = resources.enter_context(socket.create_connection(("127.0.0.1", upstream_port),
                                                                      dev.observer._remaining(deadline)))
            if relay_custody is not None:
                relay_custody.enroll(relay, resources, deadline)
            serial = SerialSockets(launch_id, address, peer, relay)
            cut = CaptureCut(trace, serial, journal, private_prompt)
            if observed_stop:
                trace.cut = cut
            if register_stop is not None:
                register_stop(cut.stop)
            local = BASE["LocalPeer"](MediatedSocket(peer, serial, Leg.CLIENT), owner, trace, deadline, cut)
            upstream = BASE["ObservedSocket"](MediatedSocket(relay, serial, Leg.RELAY, relay_custody),
                                              BASE["RELAY"], trace, deadline)
            with (output / "public-frames.bin").open("x+b") as stream:
                dev.forward(local, upstream, deadline, approved, stream, report)
            if observed_stop:
                raise ValueError("the nominated original response receive was not reached")
            if private_prompt:
                child.wait(timeout=dev.observer._remaining(deadline))
                cut.poll_completion()
            else:
                response, _ = child.communicate(timeout=dev.observer._remaining(deadline))
                if child.returncode or response != b"Hello!":
                    raise ValueError("unexpected public fixture result")
                BASE["wait_notice"](cut.poll_completion, deadline)
            dev.observer._expect_eof(local, deadline)
            completed = not private_prompt
        except NominatedResponseReturned:
            pass
        except PromptDeclined:
            if observed_stop:
                raise ValueError("the nominated original response receive was not reached") from None
        finally:
            try:
                write_stop(cut, journal, trace, address, launch_id, binary_pin, approved, output, protected,
                           report, [] if local is None else local.checked, completed, relay_custody)
                if stop_on_complete_response:
                    trace.write_completed_response(output)
            finally:
                ingress.stop()
                if child is not None and child.poll() is None:
                    child.kill()


def collect(client, policy, operator_key, port, address, launch, output, journal, timeout=240,
            register_stop=None, prompt_input_fd=None, relay_pid=None, relay_start_ticks=None, relay_pidfd=None,
            enclave_cid=None, stop_after_response=None, stop_on_complete_response=False):
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise ValueError("serial protected collection requires native Linux x86_64")
    if not math.isfinite(timeout) or timeout <= 0 or not 0 < port < 65536:
        raise ValueError("invalid authorized relay or deadline")
    validate_stop_controls(register_stop, stop_after_response, stop_on_complete_response)
    if stop_after_response is not None:
        stop_after_response = stop_request(stop_after_response, address)
    if all(value is None for value in (relay_pid, relay_start_ticks, relay_pidfd, enclave_cid)):
        relay_authorization = None
    else:
        if (type(relay_pid) is not int or relay_pid <= 0 or type(relay_start_ticks) is not int
                or relay_start_ticks <= 0 or type(relay_pidfd) is not int or relay_pidfd < 0):
            raise ValueError("guarded capture requires the authorized relay PID, start tick and held pidfd")
        relay_authorization = {"pid": relay_pid, "start_ticks": relay_start_ticks,
                               "executable_sha256": GUARD["SELECTED_RELAY_SHA256"]}
        if enclave_cid is not None:
            if type(enclave_cid) is not int or not 4 <= enclave_cid < (1 << 32) - 1:
                raise ValueError("invalid authorized enclave CID")
            relay_authorization.update(enclave_cid=enclave_cid, guest_port=VSOCK["GUEST_PORT"])
    if prompt_input_fd is not None:
        if type(prompt_input_fd) is not int or prompt_input_fd < 0:
            raise ValueError("invalid protected stdin descriptor")
        flags = fcntl.fcntl(prompt_input_fd, fcntl.F_GETFL)
        if flags & os.O_ACCMODE == os.O_WRONLY or flags & os.O_PATH:
            raise ValueError("protected stdin requires a readable descriptor")
    if output.resolve() == journal.resolve() or output.resolve() in journal.resolve().parents or journal.exists():
        raise ValueError("the protected journal needs an unused path outside the archival session")
    approved = BASE["verify_signature"](policy, operator_key)
    if sha(approved) != BASE["POLICY"]:
        raise ValueError("different operator-approved policy")
    with client.open("rb") as image:
        binary = image.read(BASE["CLIENT_BYTES"] + 1)
    if len(binary) != BASE["CLIENT_BYTES"] or sha(binary) != BASE["CLIENT"]:
        raise ValueError("different selected client")
    launch_record = json.loads(launch.read_bytes(), object_pairs_hook=object_fields)
    launch_id = launch_record["EnclaveID"]
    if not isinstance(launch_id, str) or not launch_id:
        raise ValueError("missing authorized launch identity")
    if enclave_cid is not None and (type(launch_record.get("EnclaveCID")) is not int
                                    or launch_record["EnclaveCID"] != enclave_cid):
        raise ValueError("launch carries a different authorized enclave CID")
    output.mkdir(mode=0o700)
    (output / "policy.json").write_bytes(approved)
    deadline = time.monotonic() + timeout
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        pipes = BASE["open_session"](address)
        _, prompt, completion = pipes
        command = (sys.executable, "-B", BASE["RUNNER"], client, policy, operator_key,
                   f"127.0.0.1:{listener.getsockname()[1]}", "2", str(address),
                   "--prompt-fd", str(prompt), "--completion-fd", str(completion))
        run_capture(command, pipes, address, listener, port, BASE["CLIENT"], BASE["CLIENT_BYTES"],
                    approved, output, journal, launch_id, deadline, register_stop, prompt_input_fd,
                    relay_authorization, relay_pidfd, stop_after_response, stop_on_complete_response)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "launch", "output", "journal"):
        parser.add_argument("--" + field, required=True, type=Path)
    for field in ("port", "address"):
        parser.add_argument("--" + field, required=True, type=int)
    parser.add_argument("--timeout", type=float, default=240)
    parser.add_argument("--prompt-input-fd", type=int, help="already-open protected stdin descriptor")
    parser.add_argument("--relay-pid", type=int)
    parser.add_argument("--relay-start-ticks", type=int)
    parser.add_argument("--relay-pidfd", type=int, help="held pidfd from the original authorized relay launch")
    parser.add_argument("--enclave-cid", type=int, help="authorized CID from the trusted Nitro launch")
    stop = parser.add_mutually_exclusive_group()
    stop.add_argument("--stop-after-response", type=Path, help="protected exact response receive nomination")
    stop.add_argument("--stop-on-complete-response", action="store_true",
                      help="stop after the original receive which completes the response frame")
    arguments = vars(parser.parse_args())
    try:
        nomination = arguments["stop_after_response"]
        if nomination is not None:
            with nomination.open("rb") as stream:
                raw = stream.read(513)
            if len(raw) > 512:
                raise ValueError("protected response nomination exceeds its source limit")
            arguments["stop_after_response"] = stop_request(
                json.loads(raw, object_pairs_hook=object_fields), arguments["address"])
        collect(**arguments)
    except (OSError, ValueError, KeyError, TypeError, ScheduleStopped, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
