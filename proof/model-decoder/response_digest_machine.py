"""Check the native SHA-256 wrappers for both receipt endpoints at every residual length."""
from typing import NamedTuple
from first_flight_client import wire
from triton import Instruction

class LinkedDigest(NamedTuple):
    entry: int
    after_prefix: int
    copy: int
    clear: int
    compress: int
    iv: int
    receipt_call: int
    abi: tuple[str, str, str]


SERVICE = LinkedDigest(0xB07E10, 0xB07E8C, 0xB8D220, 0xB8D3B0, 0xB4787C, 0x202D18, 0xB05D88, ("x0", "x1", "x2"))
CLIENT = LinkedDigest(0x38EFA4, 0x38F028, 0x56C2F0, 0x56C480, 0x51A1FC, 0x22E2E0, 0x384344, ("x8", "x0", "x1"))
IV = bytes.fromhex("67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b")
MINIMUM, MAXIMUM = 26, 61466


class DigestMachine(wire.Wire):
    def __init__(self, image, linked):
        super().__init__(image, stack_bytes=528, sp_offset=528)
        self.reversal = linked.after_prefix + 196

    def ins(self):
        pc = self.word("pc").evaluate()
        if pc not in (self.reversal, self.reversal + 4):
            return super().ins()
        # Triton 1.0rc4 clears the upper eight bytes of these 16B REV32s.
        # Reverse the four bytes within each of the four architectural lanes.
        # OWNED_DIGEST_RETURN independently proves this tail in HOL Light.
        idx = (pc - self.reversal) // 4
        op = Instruction(pc, self.static(pc, 4, 5))
        self.t.disassembly(op)
        if op.getDisassembly() != f"rev32 v{idx}.16b, v{idx}.16b":
            raise ValueError("changed digest SIMD word reversal")
        self.steps.append(pc)
        self.add("digest reversal instruction address", self.word("pc"), pc)
        value = self.word(f"q{idx}")
        lanes = []
        for lane in reversed(range(4)):
            for byte in range(4):
                offset = 32 * lane + 8 * byte
                lanes.append(self.a.extract(offset + 7, offset, value))
        self.reg(getattr(self.r, f"q{idx}"), self.a.concat(lanes))
        self.start(pc + 4)
        return op


def cut(image, residue, with_prefix, linked=SERVICE):
    if not 0 <= residue < 64 or (not with_prefix and residue < MINIMUM):
        raise ValueError("empty or invalid length partition")
    s = DigestMachine(image, linked)
    try:
        return wrapper(s, residue, with_prefix, linked)
    finally:
        # The native memory callback owns a reference to the machine. Release
        # it before the next partition instead of retaining every Triton AST.
        s.t.clearCallbacks()


def wrapper(s, residue, with_prefix, linked):
    stack = s.sp - s.bv(352)
    def at(offset):
        return stack + s.bv(offset)

    src = s.symbol("original_ciphertext", 0x64000000)
    dst = s.place("digest_destination", 32, True)
    # The 352-byte frame includes copied uninitialized padding at 105..111.
    # The ABI imposes no initial value on those bytes.
    s.write(at(105), s.arbitrary("incoming_stack_padding_", 7))
    length = s.symbol("ciphertext_length", (64 if with_prefix else 0) + residue)
    blocks = s.a.bvlshr(length, s.bv(6))
    s.domain.extend([s.a.bvuge(length, s.bv(MINIMUM)), s.a.bvule(length, s.bv(MAXIMUM)),
                     s.a.equal(length & s.bv(63), s.bv(residue)),
                     s.a.bvuge(length, s.bv(64)) if with_prefix else s.a.bvult(length, s.bv(64))])
    # This slice can come from a smaller configured response allocation. Model
    # exactly its original length. The wrapper itself reads the slice through
    # the bounded copy and compression helpers.
    end = src + length
    s.domain.extend([s.a.distinct(src, s.bv(0)), s.a.bvugt(end, src)])
    for region in s.regions:
        s.domain.append(s.a.lor([s.a.bvule(end, region.pointer),
                                 s.a.bvule(region.pointer + s.bv(region.size), src)]))
    for base, size, *_ in s.segments:
        s.domain.append(s.a.lor([s.a.bvule(end, s.bv(base)), s.a.bvule(s.bv(base + size), src)]))
    suffix = src + blocks * s.bv(64)
    tail = s.arbitrary("source_suffix_byte_", residue)
    s.write(suffix, tail)
    return_address = s.symbol("caller_lr", linked.receipt_call + 4)
    saved = {f"x{i}": s.word(f"x{i}") for i in range(19, 30)}
    s.put(x30=return_address, **dict(zip(linked.abi, (dst, src, length), strict=True)))
    s.start(linked.entry)
    history = []
    state = list(IV)

    def before(helper, ret, label, args):
        s.until(linked.compress, linked.copy, linked.clear, linked.after_prefix + 228)
        s.add(label + " target", s.word("pc"), helper)
        s.args(label, *args)
        s.add(label + " link", s.word("x30"), ret)
        s.add(label + " original scratch", s.word("sp"), stack)
        history.append(label)

    def compression(label, ret, state_ptr, data_ptr, count, block_bytes):
        nonlocal state
        before(linked.compress, ret, label, [state_ptr, data_ptr, count])
        s.bytes_at(label + " initial chaining state", state_ptr, state)
        if block_bytes is not None:
            s.bytes_at(label + " padded block", data_ptr, block_bytes)
        # The numerical compress_blocks theorem returns the SHA chain for exactly
        # these arguments. Quantifying over its eight output words checks the
        # continuation for every possible result of that call.
        state = s.arbitrary(label + "_chaining_byte_", 32)
        s.ordinary(label, ret)
        s.write(state_ptr, state)

    if with_prefix:
        compression("full_blocks", linked.after_prefix, stack, src, blocks, None)
    before(linked.copy, linked.after_prefix + 16, "copy_suffix", [at(40), suffix, residue])
    s.add("suffix ends at the original extent", suffix + s.bv(residue), src + length)
    s.ordinary("bounded_memcpy", linked.after_prefix + 16)
    s.write(at(40), s.read(suffix, residue))

    if residue != 63:
        before(linked.clear, linked.after_prefix + 116, "zero_after_marker", [at(153 + residue), 0, 63 - residue])
        s.ordinary("bounded_memset", linked.after_prefix + 116)
        s.write(at(153 + residue), bytes(63 - residue))

    bit_count = length * s.bv(8)
    length_be = [s.a.extract(shift + 7, shift, bit_count) for shift in range(56, -1, -8)]
    marked = tail + [128] + [0] * (63 - residue)
    if residue < 56:
        final_block = marked[:56] + length_be
        final_ptr = at(152)
    else:
        compression("first_padding_block", linked.after_prefix + 144, at(112), at(152), 1, marked)
        final_block = [0] * 56 + length_be
        final_ptr = at(224)
    compression("last_padding_block", linked.after_prefix + 192, at(112), final_ptr, 1, final_block)
    s.until(linked.after_prefix + 228)
    s.ins()
    s.add("return to original caller", s.word("pc"), return_address)
    s.add("restored caller stack", s.word("sp"), s.sp)
    for reg, value in saved.items():
        s.add("restored " + reg, s.word(reg), value)
    encoded = [state[4 * (j // 4) + 3 - j % 4] for j in range(32)]
    s.bytes_at("eight digest words in big-endian order", dst, encoded)
    if any(not (stack.evaluate() <= address and address + width <= s.sp.evaluate())
           and not (dst.evaluate() <= address and address + width <= dst.evaluate() + 32)
           for address, width in s.native_stores):
        raise ValueError("unexpected wrapper write outside frame and digest")
    return {**s.result(), "calls": history}
