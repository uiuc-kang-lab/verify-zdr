"""Generate a public response witness with the enrolled service's responder and record operations."""
import argparse
import ctypes
from hashlib import sha256
import hmac
from pathlib import Path
import struct
import subprocess
import sys

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

PRIOR = Path(__file__).resolve().parents[1] / "padded-x86-nitro"
sys.path.insert(0, str(PRIOR))
from native_noise_flights import measured_image

SERVICE = "926eb519e4918aab47768c5ee2e7410d6b558520e39e2ef763cbc3a8a15c8e03"
ZERO_NONCE = bytes(12)
PROTOCOL = b"Noise_NK_25519_ChaChaPoly_SHA256"
PTR, SIZE = ctypes.c_void_p, ctypes.c_size_t
BUFFER = ctypes.create_string_buffer


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expand(chaining, material):
    prk = hmac.digest(chaining, material, "sha256")
    first = hmac.digest(prk, b"\x01", "sha256")
    return first, hmac.digest(prk, first + b"\x02", "sha256")


def transcript():
    def seed(label):
        return sha256(b"public v3 service response fixture/" + label).digest()

    binding = seed(b"binding")
    client, static, ephemeral = [X25519PrivateKey.from_private_bytes(seed(label))
                                 for label in (b"initiator", b"static", b"ephemeral")]

    def public(secret):
        return secret.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)

    chaining = PROTOCOL
    digest = sha256(sha256(PROTOCOL + binding).digest() + public(static)).digest()
    flights = []
    for peer, flight_public in ((static, public(client)), (ephemeral, public(ephemeral))):
        aad = sha256(digest + flight_public).digest()
        chaining, key = expand(chaining, client.exchange(peer.public_key()))
        tag = ChaCha20Poly1305(key).encrypt(ZERO_NONCE, b"", aad)
        flights.append(flight_public + tag)
        digest = sha256(aad + tag).digest()
    return binding, seed(b"static"), seed(b"ephemeral"), *flights, *expand(chaining, b"")


class OptionSize(ctypes.Structure):
    _fields_ = [("present", SIZE), ("value", SIZE)]


def native(base, admit, ident, request_wire, select=None):
    binding, static, ephemeral, first, second, outgoing, incoming = transcript()
    draws = []

    @ctypes.CFUNCTYPE(ctypes.c_ubyte, PTR, PTR, SIZE)
    def draw(_object, dest, size):
        draws.append(size)
        if size != 32:
            return 0
        ctypes.memmove(dest, ephemeral, size)
        return 255

    rng = (PTR * 4)(None, None, None, ctypes.cast(draw, PTR))
    objects = [BUFFER(size) for size in (8, 64, 112, 32)]
    provider = (PTR * 9)()
    for i, (obj, table) in enumerate(zip(objects, (ctypes.addressof(rng), base + 0x5d94c0,
                                                   base + 0x5d9520, base + 0x5d95d0))):
        provider[1 + 2*i], provider[2 + 2*i] = ctypes.addressof(obj), table
    start = ctypes.CFUNCTYPE(PTR, PTR, PTR, PTR, PTR, PTR)(base + 0x19df0)
    finish = ctypes.CFUNCTYPE(PTR, PTR, PTR, PTR, SIZE, PTR)(base + 0x1f580)
    started, channel, reply = BUFFER(640), BUFFER(304), BUFFER(48)
    start(ctypes.addressof(started) + 24, provider, BUFFER(static, 32), None, binding)
    struct.pack_into("<II", started, 0x278, 1052, 16)
    finish(channel, started, first, 48, reply)
    require(draws == [32] and reply.raw == second, "different enrolled responder handshake")
    require(channel.raw[:64] == incoming + outgoing and channel.raw[0x120:0x123] == bytes(3),
            "different responder keys or used direction")
    require(struct.unpack_from("<II", channel, 0x128) == (1052, 16), "different channel profile")
    parameters = (PTR, PTR, ctypes.c_uint32, PTR, SIZE, PTR, SIZE, PTR, SIZE)
    read = ctypes.CFUNCTYPE(OptionSize, *parameters)(base + 0x18fc0)
    write = ctypes.CFUNCTYPE(ctypes.c_ubyte, *parameters)(base + 0x19190)
    if request_wire is None:
        request = b"\x01" + ident + bytes(1052)
        padded = len(request).to_bytes(4, "big") + request
        ciphertext = ChaCha20Poly1305(outgoing).encrypt(ZERO_NONCE, padded, b"")
        request_wire = len(ciphertext).to_bytes(4, "big") + ciphertext
    require(len(request_wire) == 1085, "different request frame width")
    scratch, record = BUFFER(1065), BUFFER(1061)
    result = read(channel, b"\0", 1052, request_wire, len(request_wire), scratch, 1065, record, 1061)
    require(result.present == 1 and result.value == 1061 and
            record.raw[:9] == b"\x01" + ident and not any(scratch.raw), "different authenticated request")
    if select is None:
        token_body = b"V3A1" + struct.pack(">III", 2, 19, 20) if admit else bytes(16)
    else:
        token_body = select(base, record.raw[9:])
        require(len(token_body) == 16, "different evaluated response extent")
    encode = ctypes.CFUNCTYPE(SIZE, PTR, PTR, SIZE, PTR, SIZE, SIZE, SIZE)(base + 0x6bba0)
    gate = BUFFER(b"\x02" + bytes(3), 4)
    encoded = BUFFER(b"\xa5" * 10 + token_body, 26)
    require(encode(gate, encoded, 26, record, result.value, 0, 16) == 26,
            "different native response length")
    response = encoded.raw
    require(response == b"\x02" + ident + b"\x00" + token_body, "different native status, ID or body")
    scratch, wire = BUFFER(b"\xa5" * 30, 30), BUFFER(b"\x5a" * 50, 50)
    def send():
        return write(channel, b"\x01" + ident, 16, response, 26, scratch, 30, wire, 50)
    require(send() == 1 and not any(scratch.raw), "response refused or scratch retained")
    expected = (26).to_bytes(4, "big") + response
    delivered = wire.raw
    require(delivered[:4] == (46).to_bytes(4, "big") and
            ChaCha20Poly1305(incoming).decrypt(ZERO_NONCE, delivered[4:], b"") == expected,
            "service response does not open to the selected record")
    for wrong_key, altered in ((outgoing, delivered[4:]),
                               (incoming, delivered[4:-1] + bytes([delivered[-1] ^ 1]))):
        try:
            ChaCha20Poly1305(wrong_key).decrypt(ZERO_NONCE, altered, b"")
        except InvalidTag:
            pass
        else:
            raise ValueError("wrong direction or modified tag accepted")
    require(send() == 0 and not any(wire.raw), "response direction reused")
    return incoming, response, delivered


def vector(service, admit, ident, *, request_wire=None, select=None):
    require(len(ident) == 8, "expected eight-byte request ID")
    raw = service.read_bytes()
    require(sha256(raw).hexdigest() == SERVICE, "different enrolled service ELF")
    relocations = subprocess.check_output(["readelf", "-rW", service], text=True)
    with measured_image(raw, relocations, ()) as base:
        return native(base, admit, ident, request_wire, select)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    args = parser.parse_args()
    for ok in (False, True):
        key, record, wire = vector(args.service, ok, b"publicID")
        print(ok, len(record), sha256(wire).hexdigest())
