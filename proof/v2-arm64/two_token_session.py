"""Capture and replay the revised ARM64 client's two-token request to a development relay."""
import argparse
import hashlib
import json
from pathlib import Path
import socket
import subprocess
import tempfile
import time

import local_receipt as local
from local_receipt import observer, offers, sessions, tcp

FORMAT = "fv-zdr-local-two-token-session-v1"
PROMPT = b"hello"
LIMIT = 2


def forward(client, relay, deadline):
    bodies, phases = {}, []
    request_bytes = 33 + len(PROMPT)
    bounds = (*observer.BOUNDS[:4], (request_bytes, request_bytes), *observer.BOUNDS[5:])
    for i, (name, field, (low, high)) in enumerate(zip(observer.PHASE_NAMES, observer.PAYLOAD_FIELDS,
                                                        bounds, strict=True)):
        src, dst = (client, relay) if i % 2 == 0 else (relay, client)
        header = observer._read_exact(src, 4, deadline)
        size = int.from_bytes(header, "big")
        if not low <= size <= high:
            raise ValueError(f"{name} payload length {size} outside [{low},{high}]")
        body = observer._read_exact(src, size, deadline)
        if name == "receipt" and body != hashlib.sha256(bodies["response_ciphertext"]).digest():
            raise ValueError("receipt differs from this response ciphertext digest")
        if name == "offer":
            bodies["offer_ready_at"] = observer._unix_second()
        dst.settimeout(observer._remaining(deadline))
        dst.sendall(header + body)
        bodies[field] = body
        phases.append({"name": name, "length": size, "at": observer._unix_second()})
    return bodies, phases


def capture(client, policy, relay_port):
    deadline = time.monotonic() + 240
    log = tcp.Log()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        endpoint = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([client, policy, endpoint, str(LIMIT)], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(PROMPT)
                child.stdin.close()
                child.stdin = None
                with observer._accept_child(listener, child, deadline) as peer:
                    listener.close()
                    with socket.create_connection(("127.0.0.1", relay_port), observer._remaining(deadline)) as upstream:
                        client_peer = local.ClientPeer(peer, child, log, deadline)
                        relay = tcp.ObservedSocket(upstream, tcp.RELAY, log, deadline)
                        bodies, phases = forward(client_peer, relay, deadline)
                        stdout, _ = child.communicate(timeout=observer._remaining(deadline))
                        if child.returncode != 0:
                            raise ValueError(f"client exited with status {child.returncode}")
                        observer._expect_eof(client_peer, deadline)
            finally:
                if child.poll() is None:
                    child.kill()
    return {"format": FORMAT, "collector_sha256": local.sha(Path(__file__).read_bytes()),
            "prompt_hex": PROMPT.hex(), "token_limit": LIMIT, "stdout_hex": stdout.hex(), "client_exit": 0,
            "ownership_checks": client_peer.checked, "phases": phases, "offer_ready_at": bodies["offer_ready_at"],
            "payloads": {k: bodies[k].hex() for k in observer.PAYLOAD_FIELDS}, "tcp": log.archive()}


def replay(archive, verifier, policy):
    data = json.loads(archive)
    if (data["format"] != FORMAT or data["collector_sha256"] != local.sha(Path(__file__).read_bytes())
            or data["prompt_hex"] != PROMPT.hex() or data["token_limit"] != LIMIT or data["client_exit"] != 0
            or data["ownership_checks"] != list(local.INBOUND)):
        raise ValueError("different collector, request, client status or connection ownership")
    answer = bytes.fromhex(data["stdout_hex"])
    phases = data["phases"]
    names = [p["name"] for p in phases]
    lengths = [p["length"] for p in phases]
    times = [sessions.second(p["at"]) for p in phases]
    if names != list(observer.PHASE_NAMES) or times != sorted(times):
        raise ValueError("unexpected frame order or time")
    sessions.check_lengths(lengths, len(PROMPT), len(answer))
    if not 26 <= lengths[5] <= 314 or lengths[1] > offers.OFFER_LIMIT:
        raise ValueError("observed frame length outside the two-token test")
    payload = {k: sessions.octets(data["payloads"][k], n, k)
               for k, n in zip(observer.PAYLOAD_FIELDS, lengths, strict=True)}
    if payload["receipt"] != hashlib.sha256(payload["response_ciphertext"]).digest():
        raise ValueError("receipt differs from this response ciphertext digest")
    frames = [{"phase": name, "direction": direction,
               "wire_hex": (len(body).to_bytes(4, "big") + body).hex()}
              for name, direction, body in zip(names, sessions.DIRECTIONS, payload.values(), strict=True)]
    trace = tcp.replay(data["tcp"], frames)
    low, high = sessions.second(data["offer_ready_at"]), times[2]
    if not times[0] <= low <= times[1] <= high or high - low > 330:
        raise ValueError("invalid offer verification interval")
    for at in range(low, high + 1):
        offers.verify_public_offer(verifier, policy, local.POLICY, payload["challenge"], at, payload["offer"])
    source = [Path(__file__), Path(local.__file__), Path(observer.__file__), Path(tcp.__file__),
              Path(offers.__file__), Path(sessions.__file__), local.ROOT / "proof/client-session-frames/session_frames.py"]
    return {"format": FORMAT, "archive_sha256": local.sha(archive), "client_sha256": local.CLIENT,
            "verifier_sha256": local.VERIFIER, "policy_sha256": local.POLICY, "prompt": PROMPT.decode(),
            "token_limit": LIMIT, "client_exit": 0, "answer": answer.decode(), "answer_bytes": len(answer),
            "response_header_hex": lengths[5].to_bytes(4, "big").hex(), "phase_lengths": dict(zip(names, lengths)),
            "receipt_hex": payload["receipt"].hex(), "payload_sha256": {k: local.sha(v) for k, v in payload.items()},
            "child_ownership_before_forwarding": data["ownership_checks"], "observer_socket_returns": trace["total_calls"],
            "offer_validation_window": [low, high], "calls_and_public_bytes_sha256": data["tcp"]["calls_and_public_bytes_sha256"],
            "source_sha256": {str(p.relative_to(local.ROOT)): local.sha(p.read_bytes()) for p in source}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--policy", type=Path, required=True)
    parser.add_argument("--client", type=Path)
    parser.add_argument("--relay-port", type=int)
    parser.add_argument("--emulator")
    args = parser.parse_args()
    if bool(args.client) != (args.relay_port is not None):
        parser.error("capture requires both --client and --relay-port")
    local.pin(args.policy, local.POLICY)
    local.pin(args.verifier, local.VERIFIER)
    with tempfile.TemporaryDirectory() as tmp:
        if args.client:
            local.pin(args.client, local.CLIENT)
            client = local.executable(args.client, args.emulator, Path(tmp))
            raw = capture(client, args.policy, args.relay_port)
            offers.publish_new(args.archive, (json.dumps(raw, sort_keys=True) + "\n").encode())
        verifier = local.executable(args.verifier, args.emulator, Path(tmp))
        print(json.dumps(replay(args.archive.read_bytes(), verifier, args.policy), indent=2, sort_keys=True))
