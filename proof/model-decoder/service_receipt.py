"""Native responder caller from the encrypted write through its receipt verdict."""
from triton import Instruction

from first_flight_client import wire

WRITE_RETURN = 0xB05D2C
READ_FRAME, READ_RETURN = 0xB06440, 0xB05D70
SHA256, HASH_RETURN = 0xB07E10, 0xB05D8C
COMPARE, COMPARE_RETURN = 0xB07F74, 0xB05DA0
ACCEPT, REJECT, ERROR_CLEANUP = 0xB05DA4, 0xB05DE8, 0xB05D38


class Worker(wire.Wire):
    def ins(self):
        # Triton rc4 loses the immediate flags when AArch64 CCMP is skipped.
        # Execute these three register-register comparisons with Arm NZCV rules.
        pc = self.word("pc").evaluate()
        pairs = {0xB07F88: ("x10", "x11"), 0xB07F8C: ("x8", "x12"), 0xB07F90: ("x9", "x13")}
        if pc not in pairs:
            return super().ins()
        left, right = pairs[pc]
        ins = Instruction(pc, self.static(pc, 4, 5))
        self.t.disassembly(ins)
        if ins.getDisassembly() != f"ccmp {left}, {right}, #0, eq":
            raise ValueError("different linked digest conditional compare")
        self.steps.append(pc)
        self.add("digest compare instruction", self.word("pc"), pc)
        x, y = self.word(left), self.word(right)
        delta = x - y
        zero, one = self.bv(0, 1), self.bv(1, 1)
        enabled = self.a.equal(self.word("z"), one)
        def sign(value):
            return self.a.extract(63, 63, value)
        flags = (sign(delta), self.a.ite(self.a.equal(x, y), one, zero),
                 self.a.ite(self.a.bvuge(x, y), one, zero), sign((x ^ y) & (x ^ delta)))
        for name, flag in zip("nzcv", flags, strict=True):
            self.reg(getattr(self.r, name), self.a.ite(enabled, flag, zero))
        self.start(pc + 4)
        return ins


def verdict(image, case):
    s = Worker(image, stack_bytes=0x1000, sp_offset=0x200)
    at = lambda offset: s.sp + s.bv(offset)
    ciphertext = s.place("submitted_response_ciphertext", 61466)
    count = s.length(26, 61466, 601)
    io = s.place("retained_stream", 8)
    incoming, result = at(0x7F0), at(0x448)
    s.words(at(0x138), io)
    s.put(x23=ciphertext, x24=count, x29=at(0x820))
    visits = []

    # The frame call itself uses the live response pointer and length in X23/X24.
    s.start(0xB05D18)
    s.until(0xB06554)
    s.args("response frame", io, ciphertext, count, 61466)
    s.add("response write link", s.word("x30"), WRITE_RETURN)
    visits.append("write_frame")

    returned = s.symbol("frame_result", 0xabcdef01 if case == "write_error" else 0x12345ff, 32)
    low_byte = s.a.extract(7, 0, returned)
    success = s.a.equal(low_byte, s.bv(255, 8))
    s.domain.append(s.a.lnot(success) if case == "write_error" else success)
    s.havoc("write_return")
    s.put(x0=s.a.zx(32, returned))
    s.start(WRITE_RETURN)
    def finish(endpoint):
        s.add("receipt control endpoint", s.word("pc"), endpoint)
        s.add("original worker stack", s.word("sp"), s.sp)
        return {"events": visits, **s.result()}

    s.until(READ_FRAME, ERROR_CLEANUP)
    if case == "write_error":
        s.add("propagated write error", s.word("w0"), returned)
        return finish(ERROR_CLEANUP)
    s.add("receipt read reached", s.word("pc"), READ_FRAME)
    s.args("receipt read", result, io, incoming, 32, 32)
    s.add("receipt read link", s.word("x30"), READ_RETURN)
    s.bytes_at("fresh receipt slot", incoming, bytes(32))
    visits.append("read_frame")

    s.havoc("receipt_read_return")
    s.start(READ_RETURN)
    if case == "read_error":
        code = s.symbol("framing_error_code", 2, 8)
        tag = s.symbol("frame_error_discriminant", 1, 8)
        s.domain.append(s.a.distinct(tag, s.bv(0, 8)))
        s.write(result, [tag, code])
        s.until(ERROR_CLEANUP, SHA256)
        s.add("propagated receipt read error", s.word("w0"), s.a.zx(24, code))
        return finish(ERROR_CLEANUP)

    short = case == "short"
    received_length = s.symbol("received_body_length", 11 if short else 32)
    s.domain.extend([s.a.bvuge(received_length, s.bv(1)), s.a.bvule(received_length, s.bv(32))])
    full = s.a.equal(received_length, s.bv(32))
    s.domain.append(s.a.lnot(full) if short else full)
    s.write(result, [0])
    s.words(at(0x450), received_length)
    receipt = s.arbitrary("received_byte_", 32)
    # A short body has an untouched suffix. No byte of that slot is used on
    # this branch, so an arbitrary suffix gives a stronger cutpoint judgment.
    s.write(incoming, receipt)
    s.until(SHA256, ERROR_CLEANUP, REJECT)
    s.add("hash reached before receipt length verdict", s.word("pc"), SHA256)
    s.args("original sent response hash", result, ciphertext, count)
    s.add("receipt length saved across hash", s.word("x19"), received_length)
    s.add("hash caller link", s.word("x30"), HASH_RETURN)
    visits.append("sha256")

    s.havoc("hash_return")
    digest = [s.symbol(f"hash_output_{j}", (v.evaluate() + int(case == "mismatch" and j == 31)) % 256, 8)
              for j, v in enumerate(receipt)]
    s.write(result, digest)
    s.start(HASH_RETURN)
    s.until(COMPARE, REJECT)
    if not short:
        equal = s.a.equal(s.a.concat(receipt), s.a.concat(digest))
        s.domain.append(equal if case == "match" else s.a.lnot(equal))
        s.add("full receipt reaches comparison", s.word("pc"), COMPARE)
        s.args("compare received body and original response digest", incoming, result)
        s.add("comparison return link", s.word("x30"), COMPARE_RETURN)
        s.until(COMPARE_RETURN)
        verdict_bit = s.a.ite(equal, s.bv(1, 32), s.bv(0, 32))
        s.add("all 32 receipt bytes determine comparison", s.word("w0"), verdict_bit)
        visits.append("compare_32_bytes")
        s.until(ACCEPT, REJECT)
        if case == "match":
            return finish(ACCEPT)
    s.add("receipt rejected", s.word("pc"), REJECT)
    s.until(ERROR_CLEANUP)
    s.add("protocol error", s.word("w0"), 4)
    return finish(ERROR_CLEANUP)
