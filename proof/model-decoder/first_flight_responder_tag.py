"""Use the same physical worker stack to replay the reader's calls on arbitrary packet bytes."""
import importlib.util

from check_decoder import HERE, integration
from first_flight_responder import DH, HASH, READ, READER_OFFSETS
from responder_owner_machine import CIPHER_SET, CIPHER_TABLE, DECRYPT

_spec = importlib.util.spec_from_file_location("responder_wire", HERE.parent / "offer-wire/machine.py")
_wire = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_wire)
from triton import Instruction


class Reader(_wire.Wire):
    # Triton rc4 lacks some NEON operations used in the zero-DH predicate.
    # These register-only forms use Arm's byte-lane order, modulo-256 sums
    # and unsigned lane extraction. The original exact opcodes select them.
    def ins(self):
        pc = self.word("pc").evaluate()
        word = int.from_bytes(self.static(pc, 4, 5), "little")
        forms = {0x4E209822: ("eq0", 2, 1), 0x4E209803: ("eq0", 3, 0),
                 0x4E22BC42: ("addp", 2, 2), 0x4E23BC63: ("addp", 3, 3),
                 0x0E023C48: ("umov", 8, 2), 0x0E023C69: ("umov", 9, 3)}
        if word not in forms:
            return super().ins()
        op, dst, src = forms[word]
        self.steps.append(pc)
        self.add("instruction address", self.word("pc"), pc)
        inst = Instruction(pc, self.static(pc, 4, 5))
        self.t.disassembly(inst)
        q = self.word("q" + str(src))
        lanes = [self.a.extract(i + 7, i, q) for i in range(0, 128, 8)]
        if op == "umov":
            self.put(**{"x" + str(dst): self.a.zx(48, self.a.extract(15, 0, q))})
        else:
            if op == "eq0":
                lanes = [self.a.ite(self.a.equal(v, self.bv(0, 8)), self.bv(255, 8), self.bv(0, 8)) for v in lanes]
            else:
                lanes = [lanes[j] + lanes[j + 1] for j in range(0, 16, 2)] * 2
            self.put(**{"q" + str(dst): self.a.concat(list(reversed(lanes)))})
        self.start(pc + 4)
        return inst


def tag_route(image, dh_outcome):
    # Both parts of the checker enforce this exact stack interface. All
    # relative addresses may slide together under the ordinary ARM alignment.
    s = Reader(image, stack_bytes=8192, sp_offset=4096)
    worker = s.sp
    registers = {k: worker + s.bv(v % (1 << 64)) for k, v in READER_OFFSETS.items()}
    s.put(**registers, x5=48, x30=0xB08AB8)
    provider, state, seed, packet, result = (registers[f"x{i}"] for i in (1, 2, 3, 4, 0))
    cipher = s.place("installed_cipher_object", 32, writable=True)
    s.words(provider + s.bv(40), cipher, CIPHER_TABLE)
    raw = s.arbitrary("received_body_", 48)
    transcript = s.arbitrary("previous_transcript_", 32)
    chaining = s.arbitrary("previous_chain_", 32)
    secret = s.arbitrary("server_static_", 32)
    s.write(packet, raw)
    s.write(state, chaining + transcript)
    s.write(seed, secret)
    table = integration.native.elf._linked_data(image, CIPHER_TABLE, 64, 6, relro=True)
    s.write(s.bv(CIPHER_TABLE), table)
    s.immutable.update(range(CIPHER_TABLE, CIPHER_TABLE + 64))

    s.start(READ)
    s.until(HASH)
    peer = s.word("x3")
    mixed = s.word("x8")
    s.args("hash of prior transcript and received peer", provider, state + s.bv(32), 32, peer, 32)
    s.bytes_at("received peer", peer, raw[:32])
    digest = s.arbitrary("mixed_transcript_", 32)
    s.ordinary("SHA-256", 0xB066C0)
    s.write(mixed, digest)
    s.until(DH)
    s.args("DH consumes the same peer and secret", provider, seed, peer)
    dest = s.word("x8")
    s.ordinary("X25519 option", 0xB066D4)
    def rejected(pc):
        s.until(pc)
        s.until(0xB08AB8)
        s.bytes_at("returned None", result, [0])
        s.bytes_at("preserved received bytes", packet, raw)
        s.bytes_at("preserved pre-auth chain and transcript", state, chaining + transcript)
        s.add("reader restores stack", s.word("sp"), registers["sp"])
        return s.result()

    if dh_outcome == "none":
        s.write(dest, [0])
        return rejected(0xB06AD4)
    shared = s.arbitrary("shared_secret_", 32)
    if dh_outcome == "zero":
        shared = [0] * 32
    elif dh_outcome == "nonzero":
        s.domain.append(s.a.lor([s.a.distinct(b, s.bv(0, 8)) for b in shared]))
    else:
        raise ValueError("unknown DH result")
    s.write(dest, [1] + shared)
    if dh_outcome == "zero":
        return rejected(0xB06ADC)

    outputs = [s.arbitrary(label, 32) for label in ("extract_", "first_expand_", "second_expand_")]
    for key, data, output, ret in (
        (chaining, shared, outputs[0], 0xB06748),
        (outputs[0], [1], outputs[1], 0xB06768),
        (outputs[0], outputs[1] + [2], outputs[2], 0xB06794),
    ):
        s.until(0xB0740C)
        dest = s.word("x0")
        s.args("HMAC provider and message length", dest, provider, None, None, len(data))
        s.bytes_at("HMAC key", s.word("x2"), key)
        s.bytes_at("HMAC input", s.word("x3"), data)
        s.ordinary("HMAC", ret)
        s.write(dest, output)
    s.until(0xB4153C)
    wiped = s.word("x0")
    s.args("clear expand input", wiped, 33)
    s.until(0xB067A0)
    s.bytes_at("cleared expand input", wiped, [0] * 33)
    s.until(CIPHER_SET)
    s.args("setter receiver", cipher)
    s.bytes_at("installed second expand output", s.word("x1"), outputs[2])
    s.until(0xB06980)
    s.bytes_at("native setter stored expand output", cipher, outputs[2])
    s.until(DECRYPT)
    s.args("first-flight open", cipher, 0, mixed, 32, packet + s.bv(32), 16, registers["sp"] - s.bv(0x71), 0)
    s.bytes_at("presented tag", s.word("x4"), raw[32:])
    s.bytes_at("actual transcript AD", s.word("x2"), digest)
    s.bytes_at("installed key", cipher, outputs[2])
    s.add("detached method return PC", s.word("x30"), 0xB069AC)
    return s.result()
