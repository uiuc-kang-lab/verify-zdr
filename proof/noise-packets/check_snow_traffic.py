"""Replay addressed handshake and transport traffic with vendored Snow and independent Noise primitives."""
import argparse
import hashlib
import hmac
import itertools
import json
import os
from pathlib import Path
import shutil
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from check_executable_observer import capture, sha
from check_flight_history import dependencies
from check_application_scheduler import stage_scheduler
from query_resources import underlying
from check_traffic_backend import BASES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SNOW = ROOT / "tee/vendor/snow"
LOCK = ROOT / "tee/Cargo.lock"
REJECTIONS = ["first-tag", "second-tag", "same-context-attempt", "request-tag", "request-context",
              "response-tag", "response-context", "authenticated-wrong-id"]


def digest(data):
    return hashlib.sha256(data).digest()


def hkdf(chaining, secret):
    prk = hmac.digest(chaining, secret, "sha256")
    first = hmac.digest(prk, b"\x01", "sha256")
    return first, hmac.digest(prk, first + b"\x02", "sha256")


def handshake(context, attempt):
    def key(role, index):
        seed = digest(role + context.to_bytes(8, "big") + index.to_bytes(8, "big"))
        return X25519PrivateKey.from_private_bytes(seed)

    def public(key):
        return key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)

    def flight(ck, transcript, sender, peer):
        mixed = digest(transcript + public(sender))
        ck, k = hkdf(ck, sender.exchange(peer.public_key()))
        tag = ChaCha20Poly1305(k).encrypt(bytes(12), b"", mixed)
        return ck, digest(mixed + tag), public(sender) + tag

    static = key(b"responder static", 0)
    responder = key(b"responder ephemeral", 0)
    client = key(b"initiator ephemeral", attempt)
    ck = b"Noise_NK_25519_ChaChaPoly_SHA256"
    initial = digest(digest(ck + context.to_bytes(8, "big")) + public(static))
    ck, h, first = flight(ck, initial, client, static)
    ck, _, second = flight(ck, h, responder, client)
    return first, second, hkdf(ck, b"")


def reference(real, original_request, original_response, attempt, context=None):
    first, second, (kq, ks) = handshake(1 - attempt if context is None else context, attempt)
    request_id = (b"client-A", b"client-B")[attempt]
    suffix = str(attempt).encode()
    q = b"\x01" + request_id + b"ZNR1\0\0\0\x02question" + suffix
    s = b"\x02" + request_id + b"\0answer" + suffix
    if not (real or original_request):
        q = (b"\x01" + bytes(8) + b"ZNR1\x00\x00\x00\x01").ljust(len(q), b" ")
    if not (real or original_response):
        s = (b"\x02" + bytes(9)).ljust(len(s), b" ")
    q = ChaCha20Poly1305(kq).encrypt(bytes(12), q, b"")
    s = ChaCha20Poly1305(ks).encrypt(bytes(12), s, b"")
    return [first.hex(), second.hex(), q.hex(), s.hex(), digest(s).hex()]


def replay(log):
    expected = {row: reference(*row) for row in itertools.product((0, 1), repeat=4)}
    control = False
    for line in log.splitlines():
        fields = line.split()
        if fields[:1] == ["wire"] and len(fields) == 10:
            configuration = tuple(map(int, fields[1:5]))
            if expected.pop(configuration, None) != fields[5:]:
                raise ValueError(f"unexpected Snow bytes for {configuration}")
        elif fields == ["controls", *REJECTIONS] and not control:
            control = True
        else:
            raise ValueError(f"unexpected output: {line}")
    if expected or not control:
        raise ValueError("compiled schedule omitted a fixture")
    return {"arm_and_passthrough_configurations": 8, "independently_reconstructed_conversations": 16,
            "negative_controls": REJECTIONS, "transcript_sha256": digest(log.encode()).hex()}


def execute(work, verus, cargo, rustc):
    staged = stage_scheduler(work / "staged")
    backend = json.loads((HERE / "traffic_backend_evidence.json").read_bytes())
    for module in BASES:
        name = f"{module}.rs"
        if sha(staged.parent / name) != backend["staged_sha256"][name]:
            raise ValueError(f"staged query backend differs from verification evidence: {name}")
    game = underlying()["game_sha256"]
    if game != backend["game_sha256"]:
        raise ValueError("verified query backend references a different packet game")
    lookup = ["-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
    def library(name, source, *externs):
        capture([rustc, "--edition=2021", "--crate-type", "rlib", "--crate-name", name,
                 "--out-dir", work, *lookup, "--extern", f"vstd={verus.parent}/libvstd.rlib",
                 *externs, source], work)
        return ["--extern", f"{name}={work}/lib{name}.rlib"]

    scheduler = library("application_scheduler", staged)
    boundary = library("confined_boundary", ROOT / "tee/boundary/src/lib.rs")
    dummy = library("length_dummy", HERE / "length_dummy.rs", *boundary)
    manifest = f"""
[package]
name = "snow-traffic-vectors"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "snow-traffic"
path = {json.dumps(str(HERE / "snow_traffic_vectors.rs"))}
[[bin]]
name = "snow-scheduler"
path = {json.dumps(str(HERE / "snow_traffic_scheduler.rs"))}
[dependencies]
curve25519-dalek = {{version = "=4.1.3", default-features = false}}
sha2 = "=0.10.9"
snow = {{path = {json.dumps(str(SNOW))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"]}}
"""
    (work / "Cargo.toml").write_text(manifest)
    shutil.copyfile(LOCK, work / "Cargo.lock")
    capture([cargo, "metadata", "--offline", "--format-version=1"], work)
    selected = dependencies(work / "Cargo.lock")
    if not selected or not selected <= dependencies(LOCK):
        raise ValueError("fixture resolved packages outside the application lockfile")
    target = work / "target"
    def run(name, link):
        capture([cargo, "rustc", "--bin", name, "--locked", "--offline", "--release", "--target-dir", target,
                 "--", *lookup, *boundary, *dummy, *link], work)
        return capture([target / "release" / name], work)[1]
    fixtures = replay(run("snow-traffic", scheduler))
    facade = run("snow-scheduler", scheduler)
    cases = ["altered-response", "authenticated-wrong-id", "altered-receipt"]
    if [line.split() for line in facade.splitlines()] != [
        ["facade", "honest", *reference(1, 0, 0, 0, context=0)],
        ["facade", "real-length", *reference(0, 0, 0, 0, context=0)],
        ["facade", "ideal-length", *reference(0, 0, 0, 0, context=0)],
        ["controls", *cases]
    ]:
        raise ValueError("framed scheduler disagrees with independent transcript")
    return {"packet_game_sha256": game, "registry_packages": len(selected), "traffic": fixtures,
            "scheduler": {"independently_reconstructed_conversations": 3, "negative_controls": cases,
                          "configurations": ["honest-private-record", "real-length", "ideal-length"],
                          "transcript_sha256": digest(facade.encode()).hex()},
            "staged_sha256": {str(p.relative_to(work / "staged")): sha(p)
                              for p in sorted((work / "staged").rglob("*.rs"))}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or specify --verus")
    with tempfile.TemporaryDirectory() as tmp:
        result = execute(Path(tmp), args.verus.resolve(), args.cargo, args.rustc)
    sources = [Path(__file__), HERE / "snow_traffic.rs", HERE / "snow_traffic_vectors.rs", HERE / "snow_traffic_scheduler.rs",
               HERE / "length_dummy.rs", HERE / "check_traffic_backend.py",
               HERE / "flight-sessions-evidence.json", HERE / "traffic_backend_evidence.json",
               HERE / "query_resources.py", HERE / "check_flight_history.py",
               HERE / "check_executable_observer.py", LOCK, SNOW / "Cargo.toml", SNOW / "build.rs",
               *sorted((SNOW / "src").rglob("*.rs")), *sorted((ROOT / "tee/boundary/src").glob("*.rs")),
               *(HERE / f"{n}.rs" for n in ("query_driver", "flight_history", "flight_stream",
                                              "first_read_pool", "flight_sessions")),
               *(HERE / f"traffic_backend_{n}.rs" for n in ("driver", "history", "pool", "sessions"))]
    result["input_sha256"] = {str(p.relative_to(ROOT)): sha(p) for p in sources}
    print(json.dumps(result, indent=2, sort_keys=True))
