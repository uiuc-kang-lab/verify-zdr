"""Selected ARM64 client request record, direction, ownership and public seal ABI."""

from client_application_verdict import Response, bytes_le
from client_response_open import SET, VTABLE, fixed
from triton import Instruction

REQUEST, SEAL, ENCRYPT = 0x383EF8, 0x5138C8, 0x5149B8
HEADER_WRITE, BODY_WRITE, HEADER_READ, BODY_READ = 0x384144, 0x384184, 0x384220, 0x3842B0
VECTOR, SCALAR, READY = 0x38403C, 0x384054, 0x384078
PUBLIC_ID = 0x22DD30


class Handoff(Response):
    def ins(self):
        pc = self.word("pc").evaluate()
        compares = {
            0x383F34: ("ccmp x4, x9, #2, hi", "x4", "x9", "hi", 2),
            0x383F3C: ("ccmp x22, x9, #0, lo", "x22", "x9", "lo", 0),
            0x383F40: ("ccmp x6, x10, #0, eq", "x6", "x10", "eq", 0),
            0x384260: ("ccmp x26, x23, #0, hs", "x26", "x23", "hs", 0),
        }
        if pc not in compares:
            return super().ins()
        exact, left, right, cc, nzcv = compares[pc]
        instruction = Instruction(pc, self.static(pc, 4, 5))
        self.t.disassembly(instruction)
        if instruction.getDisassembly() != exact:
            raise ValueError("request bounds conditional comparison changed")
        self.steps.append(pc)
        self.add("bound-check instruction address", self.word("pc"), pc)
        a = self.a
        c = a.equal(self.word("c"), self.bv(1, 1))
        z = a.equal(self.word("z"), self.bv(1, 1))
        enabled = {"hi": a.land([c, a.lnot(z)]), "hs": c, "lo": a.lnot(c), "eq": z}[cc]
        x, y = self.word(left), self.word(right)
        result = x - y
        flags = (
            a.extract(63, 63, result),
            a.ite(a.equal(x, y), self.bv(1, 1), self.bv(0, 1)),
            a.ite(a.bvuge(x, y), self.bv(1, 1), self.bv(0, 1)),
            a.extract(63, 63, (x ^ y) & (x ^ result)),
        )
        for i, (name, flag) in enumerate(zip("nzcv", flags, strict=True)):
            self.reg(getattr(self.r, name), a.ite(enabled, flag, self.bv((nzcv >> (3 - i)) & 1, 1)))
        self.start(pc + 4)
        return instruction

    def access(self, mem, write):
        for origin, writable, width in getattr(self, "indexed", ()):
            if mem.getAddress() == origin.evaluate() and write == writable and mem.getSize() == width:
                self.add("exact indexed request-body access", mem.getLeaAst(), origin)
                return
        super().access(mem, write)


def channel(s, obj, limit, maximum):
    data = s.arbitrary("channel_", 304)
    # Distinct symbolic variables allow either equal or unequal key bytes.
    data[176:184] = bytes_le(s, obj, 8)
    data[184:192] = list(VTABLE.to_bytes(8, "little"))
    data[288:292] = [0] * 4
    data[296:300] = bytes_le(s, limit, 4)
    data[300:304] = bytes_le(s, maximum, 4)
    return data


def path(image, kind):
    witness, low, high = {
        "empty": (0, 0, 0),
        "scalar": (9, 1, 16),
        "vector": (33, 17, 61440),
        "bad_seal_count": (0, 0, 0),
    }[kind]
    s = Handoff(image, stack_bytes=0xA00, sp_offset=0x650)
    n = s.length(low, high, witness)
    limit = s.symbol("approved_request_maximum", 61440, 32)
    maximum = s.symbol("approved_response_maximum", 61440, 32)
    s.domain.extend(
        [
            s.a.bvule(limit, s.bv(61440, 32)),
            s.a.bvule(n, s.a.zx(32, limit)),
            s.a.bvule(maximum, s.bv(61440, 32)),
        ]
    )
    at = lambda offset: s.sp - s.bv(0x440) + s.bv(offset)
    local = at(0x290)
    stream = s.place("stream_borrow", 8)
    socket = s.place("connected_socket", 4)
    owner = s.place("established", 304)
    obj = s.place("cipher_object", 32, True)
    ident = s.place("caller_identifier", 8)
    body = s.place("request_body", 61440)
    record = s.place("request_record", 61449, True)
    cipher = s.place("encrypted_request", 61465, True)
    incoming = s.place("incoming", 61466, True)
    plain = s.place("private_plain", 61450, True)
    result = s.place("return_slot", 24, True)
    session = channel(s, obj, limit, maximum)
    expected = s.arbitrary("caller_id_", 8)
    s.write(owner, session)
    s.write(ident, expected)
    s.words(stream, socket)
    s.words(s.sp, n + s.bv(25), incoming, 61466, plain, s.a.zx(32, maximum) + s.bv(10))
    s.put(x0=stream, x1=owner, x2=ident, x3=body, x4=n, x5=record, x6=n + s.bv(9), x7=cipher, x8=result)
    s.start(REQUEST)
    s.until(0x383FF4)
    s.bytes_at("request record kind and complete ID", record, [1] + expected)
    s.bytes_at("original session copied to local frame", local, session)
    # A separate iteration proof checks each accessed body byte and shows
    # the vector/scalar loops only modify their destination slice and scratch.
    if low:
        s.until(VECTOR if low > 16 else SCALAR)
        s.add("body copy source owner", s.word("x9"), body)
        s.add("body copy record owner", s.word("x24"), record)
        if low > 16:
            start = (n - s.bv(1)) & s.bv(0xFFFFFFFFFFFFFFF0)
            s.add("initial vector remaining", s.word("x14"), start)
            s.add("vector-to-scalar index", s.word("x11"), start)
            s.add("vector source starts at zero", s.word("x13"), body)
            s.add("vector dest starts after ID", s.word("x12"), record + s.bv(9))
        else:
            s.add("scalar starts after header", s.word("x0"), 9)
            s.add("scalar termination length", s.word("x10"), -n)
        for i in (0, 9, 10, 11, 12, 13, 14):
            s.put(**{"x" + str(i): s.symbol("after_copy_" + str(i), 88 + i)})
        s.reg(s.r.q0, s.symbol("after_copy_q0", 9, 128))
        s.start(READY)
    s.until(SEAL)
    s.args("public request Seal", local + s.bv(128), local, 0, at(0x3DF), 0, record, n + s.bv(9), cipher)
    s.bytes_at("public seal receives initiator send key", s.word("x1"), session[:32])
    s.bytes_at("seal capacity", s.word("sp"), bytes_le(s, n + s.bv(25), 8))
    s.bytes_at("only send direction consumed", local + s.bv(288), [1, 0, 0, 0])
    for offset, target in ((32, SET), (40, ENCRYPT)):
        if int.from_bytes(fixed(s, VTABLE + offset, 8, 6), "little") != target:
            raise ValueError("original client cipher vtable changed")
    s.until(SET)
    s.args("install ordered T1", obj, local)
    s.until(ENCRYPT)
    s.args(
        "original Snow request encryption", obj, 0, at(0x3DF), 0, record, n + s.bv(9), cipher, n + s.bv(25)
    )
    s.bytes_at("T1 in original cipher object", obj, session[:32])
    s.bytes_at("record still contains original ID", record, [1] + expected)
    s.ordinary("native nonempty request encryption", 0x51393C)
    s.write(obj, s.arbitrary("cipher_after_encrypt_", 32))
    reported = n + s.bv(25)
    if kind == "bad_seal_count":
        reported = s.symbol("mismatched_encryption_count", 1)
        s.domain.append(s.a.distinct(reported, n + s.bv(25)))
    s.put(x0=reported)
    s.until(SET)
    s.args("retire the installed T1", obj, 0x22E340)
    s.until(0x513988, HEADER_WRITE)
    s.bytes_at("cipher object retired", obj, [0] * 32)
    if kind == "bad_seal_count":
        s.add("wrong encrypt length takes assertion path", s.word("pc"), 0x513988)
        s.until(0x571354)
        return s.result()
    s.add("exact encrypted count reaches frame writer", s.word("pc"), HEADER_WRITE)
    s.bytes_at("Awaiting retained original ID", at(0x30), expected)
    saved = session.copy()
    saved[288] = 1
    s.bytes_at("Awaiting retains ordered session", at(0x38), saved)
    s.bytes_at("stored approved maximum response", at(0x164), bytes_le(s, maximum, 4))
    s.add("same connected socket for request", s.word("x22"), socket)
    s.add("same borrowed socket owner", s.word("x20"), stream)
    s.bytes_at("original ciphertext allocation", at(0x20), bytes_le(s, cipher, 8))
    s.bytes_at("big-endian encrypted request length", local, s.be(n + s.bv(25), 4))
    s.add("request encrypted extent", s.word("x28"), n + s.bv(25))
    return s.result()


def copy_step(image, kind, last):
    width = 16 if kind == "vector" else 1
    s = Handoff(image)
    n = s.length(17 if width == 16 else 1, 61440, 49 if width == 16 else 15)
    bound = (n - s.bv(1)) & s.bv(0xFFFFFFFFFFFFFFF0)
    i = s.symbol("copied_body_bytes", 32 if width == 16 and last else 0 if width == 16 else 14 if last else 3)
    end = bound if width == 16 else n
    s.domain.extend([s.a.bvule(i + s.bv(width), end), s.a.bvule(i, end), s.a.bvule(i, s.bv(61440))])
    if width == 16:
        s.domain.append(s.a.equal(i & s.bv(15), s.bv(0)))
    else:
        s.domain.append(s.a.bvuge(i, bound))
    test = s.a.equal(i + s.bv(width), end)
    s.domain.append(test if last else s.a.lnot(test))
    src = s.place("body", 61440)
    dst = s.place("record", 61449, True)
    before = s.arbitrary("body_slice_", width)
    p = src + i
    q = dst + i + s.bv(9)
    s.write(p, before)
    s.indexed = [(p, False, width), (q, True, width)]
    s.put(
        x6=n + s.bv(9), x9=src, x23=n, x24=dst, x10=-n, x0=i + s.bv(9), x11=bound, x12=q, x13=p, x14=end - i
    )
    bank = {j: s.word("x" + str(j)) for j in (6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30)}
    pc = VECTOR if width == 16 else SCALAR
    s.start(pc)
    # Execute the first instruction, with Wire's load/store checks enabled.
    s.until(pc + 4)
    s.until(pc, SCALAR if width == 16 else READY)
    s.add("next copy step or done", s.word("pc"), (SCALAR if width == 16 else READY) if last else pc)
    s.bytes_at("exact copied request body", q, before)
    if width == 16:
        s.add("advance vector source", s.word("x13"), p + s.bv(16))
        s.add("advance vector destination", s.word("x12"), q + s.bv(16))
        s.add("decrease vector remaining", s.word("x14"), end - i - s.bv(16))
        if last:
            s.add("start scalar at exact vector end", s.word("x0"), bound + s.bv(9))
            s.add("scalar termination after vector", s.word("x10"), -n)
    else:
        s.add("advance scalar body cursor", s.word("x0"), i + s.bv(10))
    for j, old in bank.items():
        s.add("preserved live copy register " + str(j), s.word("x" + str(j)), old)
    if s.native_stores != [(q.evaluate(), width)]:
        raise ValueError("unexpected request body write")
    return s.result()


def response_open(image):
    """Instantiate the accepted response caller with the exact post-request channel layout."""
    from client_application_verdict import FRAME_COMPLETE, OPEN

    s = Handoff(image, stack_bytes=0x1200, sp_offset=0x600)
    at = lambda off: s.sp + s.bv(off)
    expected = s.arbitrary("caller_id_", 8)
    obj = s.place("same_cipher_object", 32, True)
    maximum = s.symbol("approved_response_maximum", 61440, 32)
    limit = s.symbol("approved_request_maximum", 16392, 32)
    session = channel(s, obj, limit, maximum)
    session[288] = 1
    incoming = s.place("received_response", 61466)
    plain = s.place("response_output", 61450, True)
    result = s.place("private_result", 24, True)
    socket = s.place("original_socket", 4)
    n = s.length(26, 61466, 80)
    s.domain.extend([s.a.bvule(n, s.a.zx(32, maximum) + s.bv(26)), s.a.bvule(maximum, s.bv(61440, 32))])
    s.words(at(16), plain)
    s.words(at(40), result)
    s.write(at(0x30), expected + session)
    s.put(x21=incoming, x22=socket, x23=n, x24=at(0x30), x25=s.a.zx(32, maximum), x29=at(0x3E0))
    s.start(FRAME_COMPLETE)
    s.until(OPEN)
    s.args(
        "original application open with retained T2",
        at(0x318),
        at(0x2B8),
        0,
        s.sp - s.bv(33),
        0,
        incoming,
        n,
        plain,
    )
    s.bytes_at("retained T2 in open argument", s.word("x1"), session[32:64])
    s.bytes_at("original eight-byte ID for subsequent response validation", at(0x290), expected)
    s.bytes_at("same Snow cipher object in both directions", at(0x348), bytes_le(s, obj, 8))
    s.bytes_at("same selected Snow cipher table", at(0x350), VTABLE.to_bytes(8, "little"))
    s.bytes_at("send and receive now consumed", at(0x3B8), [1, 1, 0])
    s.bytes_at("original response output capacity", s.word("sp"), bytes_le(s, n - s.bv(16), 8))
    return s.result()
