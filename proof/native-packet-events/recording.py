"""Project archived native socket traffic and private returns onto first-record events."""
from dataclasses import dataclass
from hashlib import sha256

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

from check_interleaved_peers import BASE, NAME, PROFILES, digest, exchange, flight, frame, hkdf

MARK = {"SendI": "client_send", "ReceiveR": "service_open", "SendR": "service_send", "ReceiveI": "client_open"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Context:
    public: bytes
    binding: bytes
    first: bytes
    second: bytes
    t1: bytes
    t2: bytes

    def expected_line(self):
        return " ".join(value.hex() for value in (self.public, self.binding, self.first, self.second, self.t1, self.t2))

    def event(self, site, cipher, plain, receipt=None):
        fields = (self.public, self.binding, self.first[:32], b"", self.first[32:],
                  self.second[:32], b"", self.second[32:], self.t1, self.t2)
        return {"site": site, "fields": [v.hex() for v in fields] + [0, cipher.hex(), plain.hex()],
                "receipt": None if receipt is None else receipt.hex()}


def context(case, index):
    def seed(role):
        return digest(f"native paired session {case}/{index}/{role}".encode())
    private, a, b, binding = (seed(role) for role in ("static", "client", "server", "binding"))
    public = exchange(private, BASE)
    ck, h, first = flight(NAME, digest(digest(NAME + binding) + public), a, public)
    ck, _, second = flight(ck, h, b, exchange(a, BASE))
    return Context(public, binding, first, second, *hkdf(ck, b""))


def open_record(key, wire):
    try:
        return ChaCha20Poly1305(key).decrypt(bytes(12), wire, b"")
    except InvalidTag:
        return None


def project(schedule, contexts):
    frames, calls, receipts = {}, [], {}
    for row in schedule["relay"]:
        if "eof_to_service" in row:
            continue
        phase = row["phase"]
        emitted = "read" in row
        peer = row["read"] if emitted else row["deliver_to"]
        index = PROFILES.index(peer)
        ctx = contexts[index]
        if emitted:
            encoded = bytes.fromhex(row["frame"])
            require(len(encoded) >= 4 and frame(encoded[4:]) == encoded, "incorrect native frame length")
            require(sha256(encoded).hexdigest() == schedule["peers"][peer]["frame_sha256"][phase],
                    "native frame hash differs")
            payload = frames[peer, phase] = encoded[4:]
        else:
            payload = frames[row["from"], phase]
        if phase in ("first", "second"):
            require(payload == getattr(ctx, phase), "different addressed handshake flight")
            continue
        if phase == "receipt":
            if emitted:
                require(frame(payload) == receipts[index], "different native receipt frame")
            continue
        request = phase == "request"
        require(request or phase == "response", "unknown native record phase")
        site = (("SendI" if request else "SendR") if emitted else ("ReceiveR" if request else "ReceiveI"))
        plain = open_record(ctx.t1 if request else ctx.t2, payload)
        peer_result = schedule["peers"][peer]
        if emitted or request:
            # Each service in this corpus subsequently emitted its response.
            require(plain is not None, "native emitted or service-opened record fails authentication")
        else:
            returned = peer_result["private_response_hex"]
            require((None if plain is None else plain.hex()) == returned
                    and peer_result["client_authentication_error"] == (plain is None),
                    "native client open disagrees with returned record")
            if plain is not None:
                receipts[index] = frame(digest(payload))
        arg, result = (plain, payload) if emitted else (payload, plain)
        calls.append((index, site, arg, result))
    require(all((peer, "response") in frames for peer in PROFILES), "service response missing after inferred request open")
    require({index for index, peer in enumerate(PROFILES) if (peer, "receipt") in frames} == set(receipts),
            "missing native receipt for accepted response")
    return calls


def events(calls, contexts):
    history = []
    for index, site, arg, result in calls:
        if result is None:
            continue
        send = site in ("SendI", "SendR")
        cipher, plain = (result, arg) if send else (arg, result)
        ctx = contexts[index]
        history.append((index, ctx.event(site, cipher, plain)))
        if site == "ReceiveI":
            history.append((index, ctx.event("Receipt", cipher, plain, frame(digest(cipher)))))
    return history


def routed_origins(schedule, calls, contexts):
    """Use whole frames collected before any forwarding of that frame begins."""
    sent, origins = {}, []
    ordinal = 0
    for relay_index, row in enumerate(schedule["relay"]):
        phase = row.get("phase")
        if phase not in ("request", "response"):
            continue
        owner, site, arg, result = calls[ordinal]
        ordinal += 1
        if "read" in row:
            require(site in ("SendI", "SendR") and owner == PROFILES.index(row["read"]),
                    "wrong native send occurrence")
            sent[row["read"], phase] = (relay_index, contexts[owner].event(site, result, arg))
        elif result is not None:
            require(site in ("ReceiveI", "ReceiveR") and owner == PROFILES.index(row["deliver_to"]),
                    "wrong native opening occurrence")
            emitted_at, sender = sent[row["from"], phase]
            received = contexts[owner].event(site, arg, result)
            require(emitted_at < relay_index and sender["fields"] == received["fields"],
                    "routed earlier send does not match all receive fields")
            origins.append({"receive": site, "context": owner, "source_context": PROFILES.index(row["from"]),
                            "relay_read": emitted_at, "relay_delivery": relay_index})
    require(ordinal == len(calls), "unaccounted native record operation")
    return origins


def game_observations(output):
    splits, calls = [], []
    for line in output.splitlines():
        parts = line.split()
        if parts and parts[0] == "split" and len(parts) == 3:
            splits.append((int(parts[1]), parts[2]))
        else:
            require(len(parts) == 5 and parts[0] == "record" and parts[2] in MARK,
                    "unrecognized scheduler observation")
            _, index, site, arg, result = parts
            calls.append((int(index), site, bytes.fromhex(arg), None if result == "-" else bytes.fromhex(result)))
    require(sorted(splits) == [(i, role) for i in range(2) for role in ("client", "service")],
            "missing endpoint handshake and split comparison")
    return calls


def compare(schedule, contexts, native_calls, scheduler_calls, calculator):
    require(native_calls == scheduler_calls, "native and scheduler record calls differ")
    history = events(native_calls, contexts)
    game = [calculator["event"](event) for _, event in events(scheduler_calls, contexts)]
    for receive, send in (("ReceiveI", "SendR"), ("ReceiveR", "SendI")):
        require(not calculator["count_failure"](game, receive, send), "failed whole-run receive correspondence")
    completed = []
    for index, peer in enumerate(PROFILES):
        if schedule["peers"][peer]["client_private_status"] != 0:
            continue
        observation = [{"source": MARK[event["site"]] if owner == index and event["site"] in MARK else "other",
                        "event": event} for owner, event in history]
        require(calculator["observe"](observation, game) == (False, False, False), "unattributed completed model return")
        completed.append(peer)
    return history, completed
