"""Extend the retained first-request owner state to the responder's send and receipt."""

from dataclasses import dataclass
from types import FunctionType

import responder_owner_machine as owner
from finish_byte_machine import A, Lane, octets
from kv_lifetime_machine import require, register

W = A("stack")
CHANNEL = W.plus(0x570)
SOCKET, PRIVATE, REPLY, OUT, CIPHER = map(A, ("stream", "private", "reply", "cipherout", "cipher"))
REQUEST_ID = owner.labels("eight authenticated request ID bytes", 8)
DIGEST_BYTES = owner.labels("digest of the response passed by this invocation to the frame writer", 32)
ZERO, SET = 0x202D38, owner.CIPHER_SET
SEAL, OPEN, RECORD, COMPARE = 0xB42330, owner.DECRYPT, 0xB4C0B8, 0xB07F74
CHAT, UTF8, CLEAR = 0xB0B57C, 0xB3C408, 0xB8D3B0
SEND, RECEIVE, HASH = 0xB06554, owner.FRAME, owner.DIGEST
ACCEPT, REJECT = 0xB05DA4, 0xB05D38


def extent(a, b):
    return owner.Extents(tuple(range(a, b + 1)))


@dataclass(frozen=True)
class Field:
    """All bitstrings from these closed unsigned intervals, optionally byte-reversed."""
    bits: int
    intervals: tuple
    network: bool = False

    def __add__(self, n):
        require(not self.network and self.bits == 32 and n == -1, "unknown arithmetic on request field")
        mask = (1 << self.bits) - 1
        out = []
        for lo, hi in self.intervals:
            a, b = (lo + n) & mask, (hi + n) & mask
            out.extend(((a, mask), (0, b)) if a > b else ((a, b),))
        return Field(self.bits, tuple(out))

    def __and__(self, mask):
        require(mask == (1 << 64) - 1, "unexpected mask on zero-extended field")
        return self

    def condition(self, cc, target):
        require(not self.network and isinstance(target, int), "opaque comparison against request field")
        outcomes = set()
        for lo, hi in self.intervals:
            if cc in ("eq", "ne"):
                if lo <= target <= hi:
                    outcomes.add(cc == "eq")
                if lo != hi or lo != target:
                    outcomes.add(cc == "ne")
            else:
                require(cc == "hi", "unexpected numeric field branch")
                outcomes.update((lo > target, hi > target))
        require(len(outcomes) == 1, "field contains both native branches")
        return outcomes.pop()


@dataclass(frozen=True)
class UnequalDigestWord:
    """One arbitrary receipt word constrained to differ from its indicated digest word."""
    expected: tuple


class Session(owner.Owner):
    def __init__(self):
        self.body_frozen = self.ciphertext_frozen = False
        super().__init__()
        # This existing worker slot is read for the model handler's private
        # owner. Giving the slot an address never supplies a channel/key.
        self.areas["handler"] = (0, 0x12000)
        self.write(W.plus(0x30), 8, A("handler"))

    def write(self, ptr, size, value):
        require(not self.ciphertext_frozen or ptr.region != "cipherout", "ciphertext changed after seal")
        require(not self.body_frozen or ptr.region != "reply" or ptr.offset + size <= 10,
                "completed response body changed before or after seal")
        super().write(ptr, size, value)

    def put(self, name, value):
        if isinstance(value, tuple) and value and isinstance(value[0], Lane) and isinstance(value[0].word, Field):
            f = value[0].word
            n = f.bits // 8
            if value == octets(f, n) + (0,) * (len(value)-n):
                value = f
        if isinstance(value, Field) and name.startswith("w"):
            require(value.bits <= 32, "unknown narrowing of symbolic field")
            super().put("x" + name[1:], value)
            return
        if isinstance(value, int) and name.startswith("x"):
            value &= (1 << 64) - 1
        super().put(name, value)

    def instruction(self, i):
        if i.mnemonic == "nop":
            return i.address + 4
        if i.mnemonic == "ldrb":
            mem = i.operands[1].mem
            require(not mem.index and not i.writeback, "unsupported byte load addressing")
            base = self.value(i.reg_name(mem.base))
            value = self.read(base.plus(mem.disp), 1)
            self.put(register(i, i.operands[0]), value if isinstance(value, int) else octets(value, 1) + (0,) * 7)
            return i.address + 4
        if i.mnemonic == "ccmp" and i.op_str == "x11, x23, #2, eq":
            # With prior Z=0 the instruction sets NZCV=0010 (C=1,Z=0),
            # equivalent here to a strictly greater unsigned comparison.
            self.flags = (self.value("x11"), self.value("x23")) if self.condition("eq") else (1, 0)
            return i.address + 4
        if i.mnemonic == "rev" and i.op_str == "w9, w8":
            value = self.value("w8")
            if isinstance(value, Field):
                require(value.network and value.bits == 32, "byte reversal of unfamiliar field")
                self.put("w9", Field(32, value.intervals))
            else:
                self.put("w9", int.from_bytes(value.to_bytes(4, "little"), "big"))
            return i.address + 4
        if i.mnemonic == "ccmp" and i.address in (0xB07F88, 0xB07F8C, 0xB07F90):
            require(i.op_str.endswith(", #0, eq"), "unexpected digest comparison flags")
            a, b = [self.value(register(i, o)) for o in i.operands[:2]]
            self.flags = (a, b) if self.condition("eq") else (1, 0)
            return i.address + 4
        if i.mnemonic == "cset" and i.op_str == "w0, eq":
            self.put("w0", int(self.condition("eq")))
            return i.address + 4
        return super().instruction(i)

    def condition(self, cc):
        a, b = self.flags
        if isinstance(a, Field):
            return a.condition(cc, b)
        if isinstance(a, UnequalDigestWord) or isinstance(b, UnequalDigestWord):
            x, y = (a, b) if isinstance(a, UnequalDigestWord) else (b, a)
            require(cc == "eq" and x.expected == y, "wrong receipt word inequality")
            return False
        if cc in ("eq", "ne") and isinstance(a, tuple) and isinstance(b, tuple):
            # These tuples are lane labels for exactly the same digest. We
            # use identity only for this promised matching receipt.
            require(a == b, "unrelated symbolic limbs in matching receipt")
            return cc == "eq"
        if cc == "gt":
            require(isinstance(a, int) and isinstance(b, int) and 0 <= a < 4 and b == 1,
                    "wrong signed status comparison")
            return a > b
        return super().condition(cc)


def trace(code, absolute, mode, receipt="match", compact=False):
    # Specialize only the constructor of the frozen owner interpreter. Its
    # measured instructions, assertions, leaf contracts and return are unchanged.
    # The machine retained here is the same object on both sides of the cut.
    machines = []
    def new_owner():
        m = Session()
        m.absolute_reads.update(absolute)
        m.write(SOCKET, 4, owner.labels("connected descriptor bytes", 4))
        machines.append(m)
        return m
    saved = owner.run
    run_prefix = FunctionType(saved.__code__, saved.__globals__ | {"Owner": new_owner}, saved.__name__, saved.__defaults__)
    short = mode == "short_request"
    blocked = mode in ("auth_failure", "invalid_type")
    wire_count = (25 if short else 40) if compact else (
        extent(25, 16417) if blocked else extent(25, 32) if short else extent(33, 16417))
    prefix = run_prefix(code, 329 if compact else extent(1, 16384), wire_count)
    m, = machines
    plain_count = wire_count - 16
    fd = owner.labels("connected descriptor bytes", 4)

    body_count = (7 if compact else extent(0, 61440)) if mode == "completed" else 0
    status = {"completed": 0, "cancelled": 2, "overcount": 3}.get(mode, 1)
    record_count = body_count + 10
    sent_count = body_count + 26
    calls = []
    steps = []
    pc = OPEN

    def args(*expected):
        return tuple(m.value(f"x{i}") for i in range(len(expected))) == expected

    def at(ptr, n):
        return octets(m.read(ptr, n), n)

    private_header = (1,) + tuple(REQUEST_ID)
    def keys():
        require(at(CHANNEL, 64) == tuple(owner.T2 + owner.T1), "retained Split outputs differ")

    def installed(expected, msg):
        require(at(CIPHER, 32) == tuple(expected), msg)

    def assert_socket():
        require(m.read(W.plus(0x138), 8) == SOCKET and at(SOCKET, 4) == tuple(fd), "original accepted worker socket")

    def normal(target):
        calls.append(hex(target))
        return m.external_return(target)

    while len(steps) < 1000:
        if pc == OPEN:
            require(m.value("x30") == 0xB08048 and m.value("x5") == wire_count, "receive return or length")
            result = m.value("x8")
            require(args(CIPHER, 0, W.plus(-289), 0, A("incoming"), wire_count, PRIVATE, plain_count),
                    "first authenticated request ABI")
            installed(owner.T1, "receive under T1")
            keys()
            pc = normal(pc)
            if mode == "auth_failure":
                m.write(result, 2, (1, 6))
                continue
            m.write(result, 1, 0)
            m.write(result.plus(8), 8, plain_count)
            m.write(PRIVATE, 9, private_header)
            if mode == "invalid_type":
                m.write(PRIVATE, 1, Field(8, ((0, 0), (2, 255))))
            if not short and not blocked:
                for i, magic_byte in enumerate(b"ZNR1"):
                    if mode == f"bad_magic_{i}":
                        m.write(PRIVATE.plus(9+i), 1, Field(8, ((0, magic_byte-1), (magic_byte+1, 255))))
                        break
                    m.write(PRIVATE.plus(9+i), 1, magic_byte)
                bounds = ((0, 0), (257, (1 << 32)-1)) if mode == "bad_budget" else ((1, 256),)
                m.write(PRIVATE.plus(13), 4, Field(32, bounds, network=True))
            continue
        if pc in (ACCEPT, REJECT):
            reached = [int(s, 16) for s in calls if int(s, 16) in (OPEN, SET, SEAL, SEND, RECEIVE, HASH, COMPARE)]
            if blocked:
                require(pc == REJECT and m.value("w0") == (1 if mode == "auth_failure" else 2)
                        and reached == [OPEN, SET], "rejected request reached send or receipt")
                installed(bytes(32), "rejected request retained inbound key")
            else:
                require(pc == ACCEPT if receipt == "match" else pc == REJECT and m.value("w0") == 4,
                        "service receipt disposition")
                expected = [OPEN, SET, SET, SEAL, SET, SEND, RECEIVE, HASH]
                require(reached == (expected if receipt == "short" else expected + [COMPARE]),
                        "unreached or repeated crypto, frame or receipt event")
            assert_socket()
            return {"owner_prefix": prefix, "continuation_pcs": steps, "calls": calls,
                    "receipt_endpoint": hex(pc), "record_status": None if blocked else status}
        if pc == SET:
            lr = m.value("x30")
            require(lr in (0xB08058, 0xB0E340, 0xB0E380), "unexpected key setup link")
            if lr == 0xB0E340:
                require(args(CIPHER, CHANNEL), "send setter must use start of own Split object")
                installed(bytes(32), "receive key must be retired before send setter")
                keys()
                require(at(CHANNEL.plus(280), 3) == (1, 1, 0), "channel spend and live flags")
            else:
                require(args(CIPHER, ZERO), "retirement must use linked zero after both methods")
            calls.append(hex(pc))
        elif pc == 0xB4153C:
            require(mode == "auth_failure" and args(PRIVATE, plain_count), "authentication error clearing wrong destination")
            pc = normal(pc)
            continue
        elif pc == CLEAR:
            dst, n = m.value("x0"), m.value("x2")
            require(m.value("x1") == 0 and dst in (REPLY, REPLY.plus(10)) and n == 61450 - dst.offset,
                    "memset outside response borrow")
            pc = normal(pc)
            m.write(dst, n, 0)
            m.put("x0", dst)
            continue
        elif pc == UTF8:
            require(args(PRIVATE.plus(17), plain_count-17), "UTF-8 check outside opened request")
            result = m.value("x8")
            pc = normal(pc)
            m.write(result, 8, 0 if mode == "utf8_error" else PRIVATE.plus(17))
            m.write(result.plus(8), 8, plain_count-17)
            continue
        elif pc == CHAT:
            require(m.value("x0") == A("handler") and m.value("x3") == PRIVATE.plus(17)
                    and m.value("x4") == plain_count-17 and m.value("x6") == REPLY.plus(10)
                    and m.value("x7") == 61440, "model handler borrowed wrong owner or output")
            result = m.value("x8")
            pc = normal(pc)
            # The returned body is private and otherwise arbitrary. Only its
            # borrow and length are used in this owner proof.
            m.write(REPLY.plus(10), 61440, owner.labels("arbitrary chat destination after call", 61440))
            if mode == "completed":
                m.body_frozen = True
            m.write(result, 8, Field(64, ((61441, (1 << 64)-1),)) if mode == "overcount" else body_count)
            m.write(result.plus(16), 1, {"cancelled": 3, "chat_error": 255}.get(mode, 0))
            continue
        elif pc == RECORD:
            require(args(W.plus(0x7EC), REPLY, 61450, PRIVATE, plain_count), "response record owner")
            calls.append(hex(pc))
        elif pc == 0xB0E324:
            require(m.value("x1") == CHANNEL, "send flags and key address must belong to own Split object")
        elif pc == SEAL:
            require(args(CIPHER, 0, W.plus(-97), 0, REPLY, record_count, OUT, 61466)
                    and m.value("x30") == 0xB0E368, "send ABI length, key, zero nonce, AD or slice")
            keys()
            installed(owner.T2, "public seal must receive complete T2")
            require(at(REPLY, 10) == (2,) + tuple(REQUEST_ID) + (status,), "wrong encrypted response header")
            assert_socket()
            require(not m.ciphertext_frozen, "more than one first response seal")
            pc = normal(pc)
            # The seal is an opaque write to OUT[0:sent_count]. Reject any
            # subsequent store anywhere in that allocation. This proves equality
            # of the submitted and hashed bytes without inventing crypto outputs.
            m.ciphertext_frozen = True
            m.put("x0", sent_count)
            continue
        elif pc == SEND:
            require(args(SOCKET, OUT, sent_count, 61466) and m.value("x30") == 0xB05D2C,
                    "response uses a different socket or ciphertext extent")
            require(m.ciphertext_frozen, "frame did not follow seal")
            assert_socket()
            installed(bytes(32), "send key not cleared before frame")
            keys()
            pc = normal(pc)
            m.put("w0", 255)
            continue
        elif pc == RECEIVE:
            require(args(W.plus(0x448), SOCKET, W.plus(0x7F0), 32, 32) and m.value("x30") == 0xB05D70,
                    "receipt read uses a different socket or size")
            pc = normal(pc)
            m.write(W.plus(0x448), 1, 0)
            n = extent(1, 31) if receipt == "short" else 32
            m.write(W.plus(0x450), 8, n)
            if receipt != "short":
                m.write(W.plus(0x7F0), 32, DIGEST_BYTES)
                if receipt.startswith("mismatch_"):
                    j = 8 * int(receipt.split("_")[1])
                    m.write(W.plus(0x7F0+j), 8, UnequalDigestWord(DIGEST_BYTES[j:j+8]))
                    if j < 24:
                        m.write(W.plus(0x7F0+j+8), 24-j, owner.labels("unconstrained receipt suffix", 24-j))
            else:
                # A short frame may have any bytes. Even its unused suffix is
                # left arbitrary so a misrouted comparison cannot pass by chance.
                m.write(W.plus(0x7F0), 32, owner.labels("arbitrary short receipt area", 32))
            continue
        elif pc == HASH:
            require(args(W.plus(0x448), OUT, sent_count) and m.value("x30") == 0xB05D8C,
                    "receipt hash uses different ciphertext pointer or length")
            pc = normal(pc)
            m.write(W.plus(0x448), 32, DIGEST_BYTES)
            continue
        elif pc == COMPARE:
            require(args(W.plus(0x7F0), W.plus(0x448)) and receipt != "short", "wrong receipt comparison")
            calls.append(hex(pc))
        elif pc == 0xB0E114:
            installed(bytes(32), "inbound retirement did not clear cipher object")
        require(pc in code, f"unknown continuation instruction {pc:#x}")
        steps.append(pc)
        try:
            pc = m.instruction(code[pc])
        except (ValueError, TypeError) as e:
            raise ValueError(f"{pc:#x} {code[pc].mnemonic} {code[pc].op_str}: {e}") from e
    raise ValueError("response continuation exceeded native bound")
