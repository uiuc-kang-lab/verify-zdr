"""The selected client's initiating record, empty-handshake reader and installed channel."""

from capstone.arm64 import ARM64_OP_MEM
from check_finished_channel import labels
from finish_byte_machine import A, FinishMachine, Opaque, octets, unpack
from kv_lifetime_machine import plus, register, require
from responder_owner_machine import (
    BINDING,
    FIRST,
    H_BIND,
    H_INITIAL,
    NAME,
    R2,
    REPLY,
    SERVER_PUBLIC,
    STATE1,
    STATE2,
    T1,
    T2,
    public,
    shared,
)

CONNECT, INIT, READ, KDF, SET, DECRYPT = (
    0x382A44,
    0x384EE8,
    0x384398,
    0x384CB4,
    0x514518,
    0x514534,
)
HASH, GENERATE, DH, WRITER = 0x51372C, 0x513AE8, 0x513550, 0x3849A4
SEND, RECV = 0x38ADB0, 0x38ADC8
GATE, INVALID, VALID = 0x384420, 0x384778, 0x384460
MIXED = labels(R2[1][1], 32)
FINALHASH = labels(R2[1], 32)
KEY = labels(R2[2][-1][0][1], 32)
CLIENT_SEED = labels("client ephemeral", 32)
SHARED = labels(shared("client ephemeral", "responder ephemeral"), 32)
SERVER_EPH = labels(public("responder ephemeral"), 32)
WIRE = bytes([0, 0, 0, 48])
MASK = (1 << 64) - 1
CAPS = (
    Opaque("positive capacity for first owned buffer"),
    Opaque("positive capacity for second owned buffer"),
)


class Machine(FinishMachine):
    def __init__(self):
        super().__init__(0)
        self.areas.update(stack=(-16384, 8192), cipher=(0, 32))
        self.absolute_reads = {
            (0x2013E0, 16): int.from_bytes(NAME[:16], "little"),
            (0x2018A0, 16): int.from_bytes(NAME[16:], "little"),
            (0x201920, 16): int.from_bytes(
                bytes([1, 2, 4, 8, 16, 32, 64, 128]) * 2, "little"
            ),
            (0x5F0D70, 8): SET,
            (0x5F0D80, 8): DECRYPT,
            (0x22E340, 16): 0,
            (0x22E350, 16): 0,
        }

    def value(self, r):
        return super().value({"fp": "x29", "lr": "x30"}.get(r, r))

    def condition(self, cc):
        if cc in ("eq", "ne") and self.flags[0] in CAPS and self.flags[1] == MASK:
            return cc == "ne"
        return super().condition(cc)

    def instruction(self, i):
        op = i.mnemonic

        def n(k):
            return register(i, i.operands[k])

        def v(k):
            return self.operand(i, i.operands[k])

        if op in ("ldrb", "ldurb", "sturb"):
            slot = i.operands[1]
            m = slot.mem
            require(
                slot.type == ARM64_OP_MEM and not m.index and not i.writeback,
                "unsupported octet addressing",
            )
            addr = plus(self.value(i.reg_name(m.base)), m.disp)
            if op == "sturb":
                self.write(addr, 1, v(0))
            else:
                b = octets(self.read(addr, 1), 1)
                self.put(n(0), unpack(b + (0,) * 7))
        elif op == "cmn":
            bits = 32 if n(0).startswith("w") else 64
            self.flags = (v(0), (-v(1)) % 2**bits)
        elif op == "rev":
            self.put(n(0), int.from_bytes(v(1).to_bytes(4, "little"), "big"))
        elif op in ("tst", "and") and (op == "tst" or isinstance(v(1), tuple)):
            k = 0 if op == "tst" else 1
            a, b = v(k), v(k + 1)
            if isinstance(a, tuple):
                kept = tuple(
                    0 if not (part := (b >> (8 * j)) & 255) else x & part
                    for j, x in enumerate(a)
                )
                result = unpack(kept)
            else:
                result = a & b
            if op == "tst":
                self.flags = (result, 0)
            else:
                self.put(n(0), result)
        elif op == "lsr" and isinstance(v(1), tuple):
            a, k = v(1), v(2)
            require(k % 8 == 0 and k < 64, "unsupported symbolic shift")
            self.put(n(0), unpack(a[k // 8 :] + (0,) * (k // 8)))
        elif op == "sub" and isinstance(v(1), tuple):
            a, b = v(1), v(2)
            require(
                isinstance(a[0], int) and len(a) == 8 and isinstance(b, int),
                "symbolic low byte",
            )
            self.put(
                n(0),
                ((a[0] - b) % 256,)
                + tuple(("sub upper byte", i.address, j) for j in range(1, 8)),
            )
        elif op == "cbz" and (isinstance(v(0), A) or v(0) in CAPS) or op == "nop":
            pass
        elif op == "adrp":
            self.put(n(0), v(1))
        elif op == "tbz":
            return v(2) if not (v(0) >> v(1) & 1) else i.address + 4
        else:
            return super().instruction(i)
        return i.address + 4


def execute(code, case, chunk):
    m = Machine()
    sp = A("stack")
    P = sp.plus(0xB80)
    sock = A("stream")
    m.put("x22", sock)
    m.put("x25", sp.plus(0x7E0))
    m.put("x19", sp.plus(0x1800))
    for j, (cap, owned) in enumerate(
        zip(CAPS, (A("first allocation"), A("second allocation")))
    ):
        m.write(sp.plus(0x7E0 + j * 24), 8, cap)
        m.write(sp.plus(0x7E8 + j * 24), 8, owned)
    m.put("x20", 16392)
    m.put("x21", 61440)
    saved_lr = Opaque("original client caller return")
    m.write(sp.plus(0x1180 + 8), 8, saved_lr)
    m.write(P.plus(408), 1, 0)
    for j, v in enumerate(
        (
            A("rng"),
            A("entropy table"),
            A("dh"),
            0x5F0C20,
            A("sha"),
            0x5F0CA0,
            A("cipher"),
            0x5F0D50,
        )
    ):
        m.write(P.plus(8 * j), 8, v)
    m.write(P.plus(339), 1, 2)

    def put(a, val):
        m.write(a, len(val), tuple(val))

    def view(a, n):
        return octets(m.read(a, n), n)

    def expect(a, val, msg):
        require(view(a, len(val)) == tuple(val), msg)

    put(P.plus(344), SERVER_PUBLIC)
    put(P.plus(376), BINDING)
    provider = view(P, 64)
    input_packet = (
        REPLY if case != "bad_tag" else REPLY[:32] + labels("changed tag", 16)
    )
    recvd = {}
    sent = {}
    copies = []
    seen = []
    released = []
    pc = 0x3833A0
    for steps in range(9000):
        x = m.x
        lr = x["x30"]
        if pc == 0x3833C4:
            record = sp.plus(0x9E0)
            expect(
                record,
                provider + STATE1 + CLIENT_SEED + SERVER_PUBLIC + BINDING + FIRST,
                "initiating return state",
            )
            expect(sp.plus(0x30), FIRST, "outgoing first record")
            require(
                m.read(record.plus(339), 1) == 3 and m.read(record.plus(408), 1) != 2,
                "initiating return tag",
            )
        if pc == 0x513858:
            expect(A("cipher"), bytes(32), "reader retired handshake cipher key")
        if pc == READ:
            require(x["x4"] == sp.plus(0x7E0), "reader response location")
            expect(x["x4"], input_packet, "received record")
            expect(x["x1"], provider, "reader provider")
            expect(x["x2"], STATE1, "reader state from genuine first flight")
            expect(x["x3"], CLIENT_SEED, "reader seed from genuine first flight")
        if pc == 0x3837F0:
            valid = case == "success"
            require(m.read(sp.plus(0xF70), 1) == int(valid), "second-reader verdict")
            expect(
                sp.plus(0x9E0 + 64),
                STATE2 if valid else STATE1,
                "reader committed CK/H",
            )
            if valid:
                expect(sp.plus(0xF71), SERVER_EPH, "reader peer public")
        if pc == 0x383BC8:
            require(
                case != "success" and "empty Split" not in seen,
                "rejection reached transport keys",
            )
            seen.append("rejected second flight")
            break
        if pc == 0x5138A4:
            require(
                case == "wrong_length" and "empty Split" not in seen,
                "invalid decrypt byte count",
            )
            break
        if pc == saved_lr:
            result = sp.plus(0x1800)
            require(case == "success", "rejected client reached success RET")
            expect(result, T1 + T2, "original client return send/receive")
            expect(result.plus(128), provider, "original client return provider")
            require(
                m.read(result.plus(291), 1) == 0
                and m.read(result.plus(288), 2) == 0
                and m.read(result.plus(290), 1) == 0,
                "return valid channel tag",
            )
            expect(
                result.plus(64), SERVER_PUBLIC + BINDING, "returned peer and binding"
            )
            expect(result.plus(192), FIRST + REPLY, "returned handshake packets")
            require(released == [0, 1], "client owned buffers")
            break
        if pc == 0x3838E4:
            require(
                case == "success", "unverified reply reached transport installation"
            )
            expect(sp.plus(0x1050), T1 + T2, "installed client send and receive keys")
            expect(sp.plus(0x10D0), provider, "installed client provider")
            expect(sp.plus(0x1140), input_packet, "installed second-flight transcript")
            expect(sp.plus(0x700), bytes(64), "retired final chaining state")
            seen.append("installed ordered keys")
        if pc == 0x56C2F0:
            copies.append(x["x2"])
        if pc == GATE:
            # The independent HOL branch theorem quantifies both input halves.
            shared_octets = octets(m.value("q0"), 16) + octets(m.value("q1"), 16)
            is_zero = case == "zero"
            require(
                m.value("q4")
                == int.from_bytes(bytes([1, 2, 4, 8, 16, 32, 64, 128]) * 2, "little"),
                "zero gate mask",
            )
            require(
                shared_octets == (tuple(bytes(32)) if is_zero else SHARED),
                "zero gate halves",
            )
            put(x["sp"].plus(192), shared_octets)
            pc = INVALID if is_zero else VALID
            continue
        if pc not in (SEND, RECV, GENERATE, HASH, DH, WRITER, KDF, DECRYPT, 0x38B0C8):
            try:
                pc = m.instruction(code[pc])
            except Exception as e:
                raise ValueError(
                    f"{pc:#x} {code[pc].mnemonic if pc in code else 'unbound'}: {e}"
                ) from e
            continue
        target = pc
        out = None
        out1 = None
        if pc in (SEND, RECV):
            require(x["x0"] == sock, "changed client stream")
            starts = {
                0x383558: (0xB80, tuple(WIRE)),
                0x383594: (0x30, FIRST),
                0x3835E4: (0xB80, tuple(WIRE)),
                0x38364C: (0x7E0, input_packet),
            }
            base, record = starts[lr]
            ledger = sent if pc == SEND else recvd
            k = ledger.get(lr, 0)
            n = min(x["x2"], chunk)
            require(
                x["x1"] == sp.plus(base + k) and x["x2"] == len(record) - k,
                "stream prefix",
            )
            if pc == SEND:
                expect(x["x1"], record[k : k + n], "written first-flight stream prefix")
            else:
                put(x["x1"], record[k : k + n])
            ledger[lr] = k + n
            out, out1 = 0, n
        elif pc == GENERATE:
            expect(x["x0"], provider, "initial randomness provider")
            m.write(x["x8"], 1, 1)
            put(x["x8"].plus(1), CLIENT_SEED)
        elif pc == HASH:
            expect(x["x0"], provider, "hash provider")
            left, right, result = {
                0x385050: (NAME, BINDING, H_BIND),
                0x38506C: (H_BIND, SERVER_PUBLIC, H_INITIAL),
                0x3843F0: (STATE1[32:], input_packet[:32], MIXED),
                0x38460C: (MIXED, input_packet[32:], FINALHASH),
            }[lr]
            require((x["x2"], x["x4"]) == (len(left), len(right)), "hash extents")
            expect(x["x1"], left, "hash left input")
            expect(x["x3"], right, "hash right input")
            put(x["x8"], result)
        elif pc == WRITER:
            expect(x["x0"], provider, "writer provider")
            expect(x["x1"], tuple(NAME) + H_INITIAL, "writer starts from offer")
            expect(x["x2"], CLIENT_SEED, "writer seed")
            expect(x["x3"], SERVER_PUBLIC, "writer approved recipient")
            put(x["x1"], STATE1)
            put(x["x4"], FIRST)
            out = 1
            seen.append("first writer")
        elif pc == DH:
            expect(x["x0"], provider, "DH provider")
            expect(x["x1"], CLIENT_SEED, "second DH seed")
            expect(x["x2"], input_packet[:32], "second DH peer")
            m.write(x["x8"], 1, int(case != "none"))
            if case != "none":
                put(x["x8"].plus(1), bytes(32) if case == "zero" else SHARED)
        elif pc == KDF:
            expect(x["x1"], provider, "HKDF provider")
            if lr == 0x384478:
                expect(x["x2"], STATE1[:32], "second-flight extract key")
                expect(x["x3"], SHARED, "second-flight extract input")
                require(x["x4"] == 32, "shared input extent")
                put(x["x0"], STATE2[:32] + KEY)
                seen.append("second-flight HKDF")
            else:
                require(
                    lr == 0x383840 and x["x3"] == 1 and x["x4"] == 0,
                    "transport Split empty input",
                )
                expect(x["x2"], STATE2, "Split authenticates previous CK/H")
                put(x["x0"], T1 + T2)
                seen.append("empty Split")
        elif pc == 0x38B0C8:
            index = CAPS.index(x["x1"])
            require(
                x["x0"] == A(("first allocation", "second allocation")[index])
                and x["x2"] == 1,
                "deallocation provenance",
            )
            released.append(index)
        elif pc == DECRYPT:
            require(
                x["x0"] == A("cipher")
                and x["x1"] == 0
                and x["x3"] == 32
                and x["x5"] == 16
                and x["x7"] == 0,
                "empty Snow decrypt ABI",
            )
            expect(x["x0"], KEY, "second-flight authentication key")
            expect(x["x2"], MIXED, "second-flight associated data")
            expect(x["x4"], input_packet[32:], "second-flight input tag")
            m.write(x["x8"], 1, int(case == "bad_tag"))
            m.write(x["x8"].plus(8), 8, 0 if case != "wrong_length" else 1)
        pc = m.external_return(target)
        if out is not None:
            m.put("x0", out)
        if out1 is not None:
            m.put("x1", out1)
    else:
        raise ValueError("client installation or rejection not reached")
    require(
        recvd == {0x3835E4: 4, 0x38364C: 48} and sent == {0x383558: 4, 0x383594: 48},
        "incomplete framed handshake",
    )
    return {
        "endpoint": "caller LR" if pc == saved_lr else hex(pc),
        "steps": steps + 1,
        "calls": seen,
        "memcpy_lengths": copies,
    }


def check_framing_loops(code):
    """Use the original branches for every successful progress amount in each frame loop."""
    loops = (
        (0x383548, 0x383558, 0x383578, "x24", "x26", "x25", 4),
        (0x383584, 0x383594, 0x3835B4, "x24", "x26", "x25", 48),
        (0x3835D4, 0x3835E4, 0x383604, "x24", "x26", "x25", 4),
        (0x38363C, 0x38364C, 0x38366C, "x25", "x27", "x24", 48),
    )
    counts = {}
    for entry, after, done, cursor, base, extent, n in loops:
        verified = 0
        for prefix in range(n):
            begin = Machine()
            begin.put(cursor, prefix)
            begin.put(extent, n)
            begin.put("x22", A("socket"))
            begin.put(base, A("frame"))
            pc = entry
            while pc not in (SEND, RECV):
                require(entry <= pc < after, "loop deviated before I/O")
                pc = begin.instruction(code[pc])
            require(
                pc == (SEND if entry < 0x3835B4 else RECV)
                and begin.value("x0") == A("socket")
                and begin.value("x1") == A("frame", prefix)
                and begin.value("x2") == n - prefix
                and begin.value("x30") == after,
                "loop I/O slice",
            )
            for progress in range(1, n - prefix + 1):
                step = Machine()
                step.put(cursor, prefix)
                step.put(extent, n)
                step.put("x0", 0)
                step.put("x1", progress)
                pc = after
                while pc not in (entry, done):
                    require(after <= pc < done, "unexpected normal I/O branch")
                    pc = step.instruction(code[pc])
                require(
                    step.value(cursor) == prefix + progress
                    and pc == (done if prefix + progress == n else entry),
                    "incorrect frame prefix advance",
                )
                verified += 1
        counts[hex(entry)] = verified
    return counts
