"""Read-only replay of a protected notice journal at a stopped socket prefix."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
sys.path.insert(0, str(ROOT / "tee/release"))
import observer_tcp_returns as tcp
from padded_qualification import MAX_CAPTURE, NAMES, WIDTHS, check_identity
from run_padded_v2 import POLICY

SCHEMA = "fv-zdr/native-v2-protected-stop/v1"
MAX_CALLS = 2 * MAX_CAPTURE + 1
QUALIFIER = PROOF / "padded-native-v2-live-qualification/check.py"
POLICY_FILE = PROOF / "padded-x86-nitro/native-client-session/policy.json"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def uint64(value):
    return type(value) is int and 0 <= value < (1 << 64)


def object_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError("duplicate record field")
        obj[key] = value
    return obj


def profile():
    original = runpy.run_path(str(QUALIFIER))["profile_digests"]()
    return {**original, **{str(path.relative_to(PROOF)): sha(path.read_bytes())
                            for path in (HERE / "record.py", Path(__file__).resolve())}}


class Cursor:
    def __init__(self, challenge):
        self.phase = 0
        self.header = bytearray()
        self.body = bytearray()
        self.size = None
        self.sent = 0
        self.closed = False
        self.challenge = challenge
        self.policy = POLICY_FILE.read_bytes()
        if sha(self.policy) != POLICY:
            raise ValueError("different selected observer policy")
        self.challenge_read = 0
        self.response_digest = None
        self.last_entry = {}
        self.request_started = False

    def expected(self):
        if self.closed:
            return None
        if self.phase == len(NAMES):
            return tcp.CLIENT, "recv", 1
        source, destination = ((tcp.CLIENT, tcp.RELAY) if self.phase % 2 == 0
                               else (tcp.RELAY, tcp.CLIENT))
        if self.size is None:
            return source, "recv", 4 - len(self.header)
        if len(self.body) < self.size:
            return source, "recv", self.size - len(self.body)
        return destination, "send", 4 + self.size - self.sent

    def returned(self, leg, method, demand, part, entry):
        if self.expected() != (leg, method, demand) or len(part) > demand:
            raise ValueError("different reached socket operation or demand")
        if method == "recv" and (not part or self.phase == len(NAMES)):
            # The observer ends on EOF during forwarding or on its final
            # one-byte check, including an unexpected trailing byte.
            self.closed = True
            return
        name = NAMES[self.phase]
        if method == "recv":
            if name == "request":
                self.request_started = True
            if self.size is None:
                self.header.extend(part)
                if len(self.header) == 4:
                    self.size = int.from_bytes(self.header, "big")
                    low, high = WIDTHS[self.phase]
                    if not low <= self.size <= high:
                        self.closed = True
                return
            self.body.extend(part)
            if name == "challenge":
                if self.challenge is not None and self.body != self.challenge[:len(self.body)]:
                    raise ValueError("different challenge on the original stream")
                self.challenge_read = len(self.body)
                if self.challenge is None and self.challenge_read == 32:
                    raise ValueError("missing enrolled collector challenge")
            if len(self.body) == self.size:
                if name == "offer":
                    try:
                        check_identity(self.policy, self.body)
                    except ValueError:
                        self.closed = True
                elif name == "response":
                    self.response_digest = hashlib.sha256(self.body).digest()
                elif name == "receipt" and self.body != self.response_digest:
                    self.closed = True
            return
        if not part or part != (self.header + self.body)[self.sent:self.sent + len(part)]:
            raise ValueError("socket send differs from the retained frame")
        self.sent += len(part)
        if self.sent == 4 + self.size:
            self.last_entry[name] = entry
            self.phase += 1
            self.header.clear()
            self.body.clear()
            self.size = None
            self.sent = 0

    def pending(self, witness, prior, stop):
        if witness is None:
            return
        if type(witness) is not dict or witness.keys() != {"leg", "method", "demand", "entered_ns"}:
            raise ValueError("invalid pending invocation")
        leg, method, demand, entry = (witness[key] for key in ("leg", "method", "demand", "entered_ns"))
        if (not uint64(entry) or not prior <= entry <= stop or type(demand) is not int
                or self.expected() != (leg, method, demand)):
            raise ValueError("pending invocation belongs to another cut")
        if method == "send":
            self.last_entry[NAMES[self.phase]] = entry


def replay(raw, parts, challenge, stop, pending):
    rows = raw["calls"]
    if (raw.keys() != {"calls", "calls_and_public_bytes_sha256"} or type(rows) is not list
            or type(parts) is not list or len(rows) != len(parts) or len(rows) > MAX_CALLS):
        raise ValueError("invalid stopped socket archive")
    digest = hashlib.sha256(tcp.DOMAIN)
    cursor = Cursor(challenge)
    prior = 0
    for row, part in zip(rows, parts, strict=True):
        if type(row) is not list or len(row) != 6:
            raise ValueError("invalid returned socket row")
        leg, method, demand, size, entry, after = row
        if (type(leg) is not str or type(method) is not str or (leg, method) not in tcp.TAGS
                or not uint64(demand) or not uint64(size)
                or not 0 <= size <= demand <= MAX_CAPTURE or type(part) is not str
                or len(part) != 2 * size or not uint64(entry) or not uint64(after)
                or not prior <= entry <= after <= stop):
            raise ValueError("socket row lies outside the reached prefix")
        copied = bytes.fromhex(part)
        if copied.hex() != part:
            raise ValueError("noncanonical returned bytes")
        cursor.returned(leg, method, demand, copied, entry)
        tcp.add_bytes(digest, leg, method, demand, copied, entry, after)
        prior = after
    if digest.hexdigest() != raw["calls_and_public_bytes_sha256"]:
        raise ValueError("different original socket-log byte commitment")
    cursor.pending(pending, prior, stop)
    return cursor


def notices(rows, cursor, address, stop):
    if type(rows) is not list or len(rows) > 2:
        raise ValueError("invalid stopped notice count")
    prompt = None
    receipt = None
    prior = 0
    for row in rows:
        if type(row) is not dict or not uint64(row.get("address")) or row["address"] != address:
            raise ValueError("notice belongs to another enrollment")
        sampled = row.get("received_ns")
        if not uint64(sampled) or not prior <= sampled <= stop:
            raise ValueError("notice was outside the reached stop")
        if row.get("event") == "prompt":
            seen = cursor.last_entry.get("second")
            if (row.keys() != {"event", "address", "received_ns", "accepted"}
                    or type(row["accepted"]) is not bool or prompt is not None
                    or seen is None or sampled < seen or (not row["accepted"] and cursor.request_started)):
                raise ValueError("prompt notice has no causal original cut")
            prompt = row["accepted"]
        elif row.get("event") == "local_completion":
            seen = cursor.last_entry.get("response")
            if (row.keys() != {"event", "address", "received_ns"} or prompt is not True
                    or receipt is not None or seen is None or sampled < seen):
                raise ValueError("completion notice has no causal original cut")
            receipt = True
        else:
            raise ValueError("unexpected protected event type")
        prior = sampled
    return {"prompt": prompt, "local_completion": receipt, "service_confirmation": None}


def verify(socket_bytes, journal_bytes, *, address, challenge, launch_id):
    raw = json.loads(socket_bytes, object_pairs_hook=object_fields)
    journal = json.loads(journal_bytes, object_pairs_hook=object_fields)
    fields = {"schema", "platform", "clock", "address", "challenge", "launch_id", "socket_returns_sha256",
              "profile_sha256", "returned_parts", "stop_ns", "pending_call", "observations"}
    if not isinstance(raw, dict) or not isinstance(journal, dict) or journal.keys() != fields:
        raise ValueError("invalid protected stop fields")
    if (journal["schema"] != SCHEMA or journal["platform"] != "linux-x86_64"
            or journal["clock"] != "original-observer-monotonic-elapsed-ns"
            or journal["profile_sha256"] != profile()):
        raise ValueError("different collector source or clock")
    decoded = None if challenge is None else bytes.fromhex(challenge)
    if ((decoded is not None and (len(decoded) != 32 or decoded.hex() != challenge))
            or not uint64(address) or not uint64(journal["address"]) or journal["address"] != address
            or journal["challenge"] != challenge or not isinstance(launch_id, str) or not launch_id
            or journal["launch_id"] != launch_id or journal["socket_returns_sha256"] != sha(socket_bytes)):
        raise ValueError("stopped witness belongs to another enrollment")
    stop = journal["stop_ns"]
    if not uint64(stop):
        raise ValueError("invalid original stop sample")
    cursor = replay(raw, journal["returned_parts"], decoded, stop, journal["pending_call"])
    result = notices(journal["observations"], cursor, address, stop)
    return {**result, "returned_calls": len(raw["calls"]), "pending_call": journal["pending_call"],
            "challenge_bytes_observed": cursor.challenge_read}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--socket-returns", type=Path, required=True)
    parser.add_argument("--journal", type=Path, required=True)
    parser.add_argument("--launch-id", required=True)
    parser.add_argument("--challenge", help="the enrolled challenge when its full value is reached")
    parser.add_argument("--address", type=int, required=True)
    args = parser.parse_args()
    try:
        bound = 160 * MAX_CALLS + 8192
        with args.socket_returns.open("rb") as sockets, args.journal.open("rb") as journal:
            raw, protected = sockets.read(bound + 1), journal.read(bound + 4 * MAX_CAPTURE + 1)
        if len(raw) > bound or len(protected) > bound + 4 * MAX_CAPTURE:
            raise ValueError("stopped capture exceeds the bounded archive")
        verify(raw, protected, address=args.address, challenge=args.challenge, launch_id=args.launch_id)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, str(error) + "\n")
    print("Protected stop verified.")
