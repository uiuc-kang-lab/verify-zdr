"""Check the shape and original socket/frame prefix of a frozen V2 serial capture."""
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ORIGINAL = runpy.run_path(str(HERE.parent / "padded-native-v2-stop-capture/verify.py"))
TCP = ORIGINAL["tcp"]
SCHEMA = "fv-zdr/native-v2-serial-capture/v1"
CLOCK = "original-observer-monotonic-elapsed-ns"
CAPTURE_FIELDS = {
    "schema", "platform", "clock", "launch_id", "address", "challenge",
    "client_sha256", "policy_sha256", "socket_returns_sha256", "profile_sha256",
    "stop_before_ns", "stop_after_ns", "serial", "observations", "ownership_checks",
    "completed_fixture",
}
GATE_FIELDS = {"epoch", "address", "returned", "outstanding", "ending"}
REQUEST_FIELDS = {"ordinal", "leg", "method", "demand"}
RETURN_FIELDS = REQUEST_FIELDS | {"transferred_hex", "ending"}
FAILURES = ("failed", "interrupted", "timeout")
INBOUND = ("offer", "second", "response")
MAX_CALLS = ORIGINAL["MAX_CALLS"]
MAX_CAPTURE = ORIGINAL["MAX_CAPTURE"]
MAX_CAPTURE_BYTES = 400 * MAX_CALLS + 4 * MAX_CAPTURE + 65536
MAX_SOCKET_BYTES = 160 * MAX_CALLS + 8192
uint64 = ORIGINAL["uint64"]


def decode(raw, limit):
    if type(raw) is not bytes or len(raw) > limit:
        raise ValueError("invalid bounded capture bytes")
    record = json.loads(raw, object_pairs_hook=ORIGINAL["object_fields"])
    if type(record) is not dict:
        raise ValueError("expected a capture object")
    return record


def canonical_hex(value, length=None):
    if type(value) is not str or (length is not None and len(value) != 2 * length):
        raise ValueError("invalid hexadecimal value length")
    decoded = bytes.fromhex(value)
    if decoded.hex() != value:
        raise ValueError("noncanonical hexadecimal value")
    return decoded


def verify_request(row, ordinal, fields):
    if (type(row) is not dict or row.keys() != fields
            or not uint64(row["ordinal"]) or row["ordinal"] != ordinal
            or type(row["leg"]) is not str or type(row["method"]) is not str
            or (row["leg"], row["method"]) not in TCP.TAGS
            or not uint64(row["demand"]) or not 0 < row["demand"] <= MAX_CAPTURE):
        raise ValueError("different serial invocation or invalid request")


def operation(row):
    return row["leg"], row["method"], row["demand"]


def gate_rows(gate, address, launch_id, authorized_pending):
    if gate is None:
        if authorized_pending is not None:
            raise ValueError("pending authorization has no enrolled gate")
        return [], None, None, None
    if (type(gate) is not dict or gate.keys() != GATE_FIELDS
            or gate["epoch"] != launch_id or not uint64(gate["address"])
            or gate["address"] != address or type(gate["returned"]) is not list
            or len(gate["returned"]) > MAX_CALLS or gate["ending"] not in ("stopped", *FAILURES)):
        raise ValueError("different serial enrollment or nonterminal gate snapshot")
    completed = gate["returned"]
    committed = []
    failure = None
    for index, row in enumerate(completed):
        verify_request(row, index, RETURN_FIELDS)
        kind = row["ending"]
        if kind is not None:
            if (kind not in FAILURES or kind != gate["ending"] or index + 1 != len(completed)
                    or row["transferred_hex"] is not None or gate["outstanding"] is not None):
                raise ValueError("serial failure is not the sole terminal callback")
            failure = row
        else:
            part = canonical_hex(row["transferred_hex"])
            if len(part) > row["demand"] or (not part and row["method"] == "send"):
                raise ValueError("invalid committed serial transfer")
            committed.append(row)
    if failure is None and gate["ending"] != "stopped":
        raise ValueError("terminal gate failure has no matching callback")
    pending = gate["outstanding"]
    if pending is not None:
        verify_request(pending, len(completed), REQUEST_FIELDS)
        if gate["ending"] != "stopped" or len(completed) >= MAX_CALLS:
            raise ValueError("outstanding callback lies outside the stopped prefix")
    if authorized_pending is not None:
        verify_request(authorized_pending, len(completed), REQUEST_FIELDS)
    if pending != authorized_pending:
        raise ValueError("stopped gate has a different authorized outstanding callback")
    return committed, pending, failure, gate["ending"]


def custody_checks(custody, cursor, next_callback):
    if type(custody) is not list or custody != list(INBOUND[:len(custody)]):
        raise ValueError("custody is not a prefix of the original inbound checks")
    names = ORIGINAL["NAMES"]
    required = sum(names.index(stage) < cursor.phase for stage in INBOUND)
    allowed = required
    if cursor.phase < len(names) and names[cursor.phase] in INBOUND:
        expected = cursor.expected()
        current_send = expected is not None and expected[:2] == (TCP.CLIENT, "send")
        if cursor.sent > 0 or (next_callback is not None
                and operation(next_callback)[:2] == (TCP.CLIENT, "send")):
            required += 1
        if current_send:
            allowed += 1
    if not required <= len(custody) <= allowed:
        raise ValueError("missing or premature custody check at the original frame frontier")


def clock_bracket(samples, lower, upper):
    return (type(samples) is list and len(samples) == 2 and all(map(uint64, samples))
            and lower <= samples[0] <= samples[1] <= upper)


def loopback(endpoint):
    return (type(endpoint) is list and len(endpoint) == 2 and endpoint[0] == "127.0.0.1"
            and type(endpoint[1]) is int and 0 < endpoint[1] < 65536)


def selected_vsock(custody, tcp_binding):
    cid, port, binding = custody["enclave_cid"], custody["guest_port"], custody["vsock_binding"]
    if type(cid) is not int or not 4 <= cid < (1 << 32) - 1 or type(port) is not int or port != 5000:
        raise ValueError("invalid protected VSOCK route selection")
    if tcp_binding is None:
        if binding is not None:
            raise ValueError("VSOCK custody has no sampled TCP enrollment")
        return
    if (type(binding) is not dict or binding.keys() != {"socket", "relay_fds"}
            or type(binding["relay_fds"]) is not list or len(binding["relay_fds"]) != 2
            or not all(map(uint64, binding["relay_fds"])) or binding["relay_fds"][0] >= binding["relay_fds"][1]
            or set(binding["relay_fds"]) & set(tcp_binding["relay_fds"])):
        raise ValueError("invalid sampled VSOCK aliases")
    stream = binding["socket"]
    if (type(stream) is not dict or stream.keys() != {"identity", "cookie", "local", "peer"}
            or type(stream["identity"]) is not list or len(stream["identity"]) != 2
            or not all(map(uint64, stream["identity"])) or stream["identity"][1] in (0, tcp_binding["relay_inode"])
            or not uint64(stream["cookie"]) or not stream["cookie"]
            or type(stream["local"]) is not list or len(stream["local"]) != 2
            or any(type(field) is not int or not 0 <= field < (1 << 32) for field in stream["local"])
            or type(stream["peer"]) is not list or not all(type(field) is int for field in stream["peer"])
            or stream["peer"] != [cid, port]):
        raise ValueError("sampled VSOCK peer differs from the actual authorized route")


def relay_samples(custody, enrolled, rows, log_rows, next_callback, stop):
    fields = {"pid", "start_ticks", "executable_sha256", "binding", "enrollment_ns", "checks"}
    route = {"enclave_cid", "guest_port", "vsock_binding"}
    if (type(custody) is not dict or custody.keys() not in (fields, fields | route)
            or not uint64(custody["pid"]) or not 0 < custody["pid"] <= 0x7fffffff
            or not uint64(custody["start_ticks"]) or custody["start_ticks"] == 0
            or type(custody["checks"]) is not list):
        raise ValueError("invalid protected relay custody")
    canonical_hex(custody["executable_sha256"], 32)
    if not enrolled and custody["binding"] is None:
        if custody["enrollment_ns"] is not None or custody["checks"]:
            raise ValueError("unreached relay contains sampled operations")
        if route <= custody.keys():
            selected_vsock(custody, None)
        return custody
    binding = custody["binding"]
    keys = {"local_fd", "local_identity", "local_address", "relay_address", "relay_inode", "relay_fds"}
    if (type(binding) is not dict or binding.keys() != keys
            or not uint64(binding["local_fd"]) or not uint64(binding["relay_inode"]) or not binding["relay_inode"]
            or type(binding["local_identity"]) is not list or len(binding["local_identity"]) != 2
            or not all(map(uint64, binding["local_identity"])) or binding["local_identity"][1] == 0
            or not loopback(binding["local_address"]) or not loopback(binding["relay_address"])
            or binding["local_address"] == binding["relay_address"]
            or type(binding["relay_fds"]) is not list or len(binding["relay_fds"]) != 2
            or not all(map(uint64, binding["relay_fds"])) or binding["relay_fds"][0] >= binding["relay_fds"][1]
            or not clock_bracket(custody["enrollment_ns"], 0, stop)):
        raise ValueError("invalid sampled relay enrollment")
    if route <= custody.keys():
        selected_vsock(custody, binding)
    before = custody["enrollment_ns"][1]
    if log_rows and before > log_rows[0][4]:
        raise ValueError("relay enrollment occurred after forwarding began")
    expected = [(row, logged[4], logged[5]) for row, logged in zip(rows, log_rows, strict=True)
                if row["leg"] == TCP.RELAY]
    if next_callback is not None and next_callback["leg"] == TCP.RELAY:
        expected.append((next_callback, log_rows[-1][5] if log_rows else before, stop))
    if len(custody["checks"]) != len(expected):
        raise ValueError("missing or extra relay sample for a reached upstream operation")
    for sample, (row, start, end) in zip(custody["checks"], expected, strict=True):
        if (type(sample) is not list or len(sample) != 5 or not uint64(sample[0])
                or not uint64(sample[2]) or sample[:3] != [row["ordinal"], row["method"], row["demand"]]
                or not clock_bracket(sample[3:], max(before, start), end)):
            raise ValueError("relay sample belongs to a different operation or wrapper bracket")
        before = sample[4]
    return custody


def verify(socket_bytes, capture_bytes, *, address, launch_id, challenge, client_sha256, policy_sha256,
           profile_sha256, authorized_pending=None, platform="linux-x86_64"):
    """Verify the addressed capture shape against independently supplied binding inputs."""
    raw = decode(socket_bytes, MAX_SOCKET_BYTES)
    capture = decode(capture_bytes, MAX_CAPTURE_BYTES)
    canonical_hex(client_sha256, 32)
    canonical_hex(policy_sha256, 32)
    decoded = None if challenge is None else canonical_hex(challenge, 32)
    if type(profile_sha256) is not dict or not profile_sha256:
        raise ValueError("missing qualified capture profile")
    for path, digest in profile_sha256.items():
        if type(path) is not str or not path or Path(path).is_absolute() or ".." in Path(path).parts:
            raise ValueError("invalid qualified capture source path")
        canonical_hex(digest, 32)
    optional = {"input_mode", "relay_custody"}
    if (capture.keys() - optional != CAPTURE_FIELDS
            or capture["schema"] != SCHEMA or capture["clock"] != CLOCK
            or platform not in ("linux-x86_64", "linux-aarch64") or capture["platform"] != platform
            or not uint64(address) or not uint64(capture["address"]) or capture["address"] != address
            or type(launch_id) is not str or not launch_id or capture["launch_id"] != launch_id
            or capture["challenge"] != challenge or capture["client_sha256"] != client_sha256
            or capture["policy_sha256"] != policy_sha256 or capture["profile_sha256"] != profile_sha256
            or capture["socket_returns_sha256"] != hashlib.sha256(socket_bytes).hexdigest()):
        raise ValueError("capture does not match the qualified profile, enrollment or socket archive")
    lower, upper = capture["stop_before_ns"], capture["stop_after_ns"]
    if not uint64(lower) or not uint64(upper) or upper < lower:
        raise ValueError("invalid stopped gate sample bracket")
    rows, pending, failure, ending = gate_rows(capture["serial"], address, launch_id, authorized_pending)
    log_rows = raw.get("calls")
    if type(log_rows) is not list or len(log_rows) != len(rows):
        raise ValueError("serial committed rows differ from the original socket prefix")
    for row, socket in zip(rows, log_rows, strict=True):
        if type(socket) is not list or tuple(socket[:3]) != operation(row):
            raise ValueError("serial return belongs to a different original socket invocation")
    # A sample from inside the stop bracket alone does not place a logged
    # wrapper return before the freeze. Require the definitely earlier side.
    cursor = ORIGINAL["replay"](raw, [row["transferred_hex"] for row in rows], decoded, lower, None)
    mode = capture.get("input_mode", "legacy_unspecified")
    if "input_mode" in capture and mode not in ("public_fixture", "protected_fd"):
        raise ValueError("invalid capture input mode")
    if type(capture["completed_fixture"]) is not bool or (mode == "protected_fd" and capture["completed_fixture"]):
        raise ValueError("invalid fixture completion status")
    next_callback = pending if pending is not None else failure
    if next_callback is not None and cursor.expected() != operation(next_callback):
        raise ValueError("outstanding or failed callback crosses the original frame frontier")
    custody_checks(capture["ownership_checks"], cursor, next_callback)
    relay = {}
    if "relay_custody" in capture:
        relay["relay_custody"] = relay_samples(capture["relay_custody"], capture["serial"] is not None,
                                                rows, log_rows, next_callback, lower)
    notices = ORIGINAL["notices"](capture["observations"], cursor, address, lower)
    if capture["completed_fixture"] and (cursor.phase != len(ORIGINAL["NAMES"]) or not cursor.closed
            or not rows or rows[-1]["transferred_hex"] != "" or rows[-1]["method"] != "recv"
            or ending != "stopped" or pending is not None or notices["local_completion"] is not True):
        raise ValueError("completed fixture has no matching terminal prefix")
    if capture["serial"] is None and (decoded is not None or capture["observations"] or capture["ownership_checks"]):
        raise ValueError("capture contains enrolled observations without an enrolled gate")
    if decoded is not None and cursor.challenge_read != len(decoded):
        raise ValueError("capture claims a challenge outside the reached prefix")
    return {
        "status": "qualified_capture_shape",
        "input_mode": mode,
        "enrolled": capture["serial"] is not None,
        "returned_calls": len(rows),
        "ending": ending,
        "admitted_callback": pending,
        "terminal_callback": None if failure is None else {k: failure[k] for k in RETURN_FIELDS - {"transferred_hex"}},
        "stop_bracket_ns": [lower, upper],
        "challenge_bytes_observed": cursor.challenge_read,
        "completed_frames": list(ORIGINAL["NAMES"][:cursor.phase]),
        "frame_prefix": {"received_header_bytes": len(cursor.header), "received_body_bytes": len(cursor.body),
                         "forwarded_bytes": cursor.sent, "closed": cursor.closed},
        "ownership_checks": capture["ownership_checks"],
        **relay,
        **notices,
    }
