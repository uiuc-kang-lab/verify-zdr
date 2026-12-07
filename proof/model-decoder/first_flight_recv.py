"""Native Linux recvfrom result at the service frame reader's classified-return cut."""
from first_flight_client import relro, wire
from request_execution import Region

RECV = 0xB0F3D8
SVC = {"checked": 0xB8E08C, "direct": 0xB8DF3C}
GOT, HANDLERS, SLOT = 0xBB0A28, 0xBAC290, 0xBC1718
NORMALIZE, CLASSIFY = 0xB0F5FC, 0xB0F62C
# Both header and body BLs enter RECV and immediately call io_step on return.
SITES = {"header": (0xB064A0, 0xB064A8), "body": (0xB06500, 0xB06508)}
ERRORS = {"eintr": 4, "ordinal": 32, "hole": 41, "high": 126, "default": 134}


class Receiver(wire.Wire):
    def __init__(self, image, reinstall):
        super().__init__(image, stack_bytes=512, sp_offset=512)
        for address, target in ((GOT, SLOT), (HANDLERS + 8, CLASSIFY)):
            relro(image, address, 8)
            raw = self.static(address, 8, 6)
            if int.from_bytes(raw, "little") != target:
                raise ValueError("unexpected OS error callback")
            self.t.setConcreteMemoryAreaValue(address, raw)
            self.immutable.update(range(address, address + 8))
            self.initialized.update(range(address, address + 8))
        initial = int.from_bytes(self.static(SLOT, 8, 6), "little")
        if initial == HANDLERS:
            raise ValueError("unexpected OS callback initializer")
        self.regions.append(Region("OS_FUNCTIONS", SLOT, 8, self.bv(SLOT), True))
        previous = self.bv(HANDLERS)
        if reinstall:
            previous = self.symbol("previous callback table", initial)
            self.domain.append(self.a.distinct(previous, self.bv(HANDLERS)))
        self.words(self.bv(SLOT), previous)

    def lookup(self, pc, base, length, ordinal):
        self.until(pc)
        table = self.static(base, length, 4)
        index = self.word("w8")
        self.add("table offset from ordinal", index, ordinal - self.bv(1, 32))
        self.claims.append(("table index range", self.a.bvult(index, self.bv(length, 32))))
        ins = self.ins()
        loads = ins.getLoadAccess()
        if (ins.getDisassembly() != "ldrb w0, [x9, w8, uxtw]" or len(loads) != 1
                or loads[0][0].getSize() != 1 or ins.getStoreAccess()):
            raise ValueError("wrong ordinal lookup instruction")
        self.add("read-only table element", loads[0][0].getLeaAst(), self.bv(base) + self.a.zx(32, index))
        # The instruction semantics are a byte lookup at this checked address.
        # Record the exact finite function on the whole interval, including holes.
        if pc == 0xB0F610:
            if any(v != (0 if i in (41, 58) else i) for i, v in enumerate(table, 1)):
                raise ValueError("wrong linked Linux errno normalization")
            hole = self.a.lor([self.a.equal(ordinal, self.bv(i, 32)) for i in (41, 58)])
            value = self.a.ite(hole, self.bv(0, 8), self.a.extract(7, 0, ordinal))
        else:
            if [i for i, v in enumerate(table, 1) if v == 35] != [4]:
                raise ValueError("wrong linked Interrupted error kind")
            value = self.bv(table[-1], 8)
            for i in reversed(range(length - 1)):
                value = self.a.ite(self.a.equal(index, self.bv(i, 32)), self.bv(table[i], 8), value)
        if self.word("x0").evaluate() != value.evaluate():
            raise ValueError("native ordinal differs at the concrete witness")
        self.reg(self.r.x0, self.a.zx(56, value))

    def error(self, event):
        errno = self.symbol("linux_errno", ERRORS[event])
        lo, hi = {"eintr": (4,4), "ordinal": (1,122), "hole": (41,58),
                  "high": (123,133), "default": (134,4095)}[event]
        self.domain.extend([self.a.bvuge(errno, self.bv(lo)), self.a.bvule(errno, self.bv(hi))])
        if event == "ordinal":
            self.domain.extend(self.a.distinct(errno, self.bv(i)) for i in (4, 41, 58))
        if event == "hole":
            self.domain.append(self.a.lor([self.a.equal(errno, self.bv(i)) for i in (41, 58)]))
        return errno


def step(image, part, event, mode, reinstall):
    s = Receiver(image, reinstall)
    frame = s.sp
    buffer = s.place("receive suffix", 48, True)
    endpoint = s.place("accepted TcpStream", 4)
    tls = s.place("musl thread", 208, True)
    s.write(tls + s.bv(44), [0] * 4)  # cancellation not pending
    s.write(tls + s.bv(48), [int(mode == "direct")])
    s.reg(s.r.tpidr_el0, tls + s.bv(200))
    fd = s.symbol("accepted_descriptor", 7, 32)
    s.domain.append(s.a.bvule(fd, s.bv(0x7fffffff, 32)))
    s.write(endpoint, [s.a.extract(j*8+7, j*8, fd) for j in range(4)])
    n = s.symbol("requested_suffix", 3)
    s.domain.extend([s.a.bvuge(n, s.bv(1)), s.a.bvule(n, s.bv(4 if part == "header" else 48))])
    call, cut = SITES[part]
    s.start(call)
    s.put(x0=endpoint, x1=buffer, x2=n)
    saved = {r: s.word(r) for r in [f"x{j}" for j in range(19,30)]}
    s.until(RECV)
    trap = SVC[mode]
    s.until(trap)
    if s.static(trap, 4, 5) != bytes.fromhex("010000d4"):
        raise ValueError("wrong recvfrom trap")
    s.add("Linux recvfrom", s.word("x8"), 207)
    s.args("original recvfrom arguments", s.a.zx(32,fd), buffer, n, 0, 0, 0)
    if event == "positive":
        count = s.symbol("accepted_bytes", 2)
        s.domain.extend([s.a.bvugt(count, s.bv(0)), s.a.bvule(count, n)])
    elif event == "zero":
        count = s.bv(0)
    else:
        errno = s.error(event)
        count = -errno
    s.put(x0=count)
    s.start(trap+4)
    if event in ERRORS:
        s.until(NORMALIZE)
        raw = s.a.extract(31, 0, errno)
        s.add("raw errno from TLS", s.word("w0"), raw)
        if event != "default":
            s.lookup(0xB0F610, 0x203540, 133, raw)
        s.until(CLASSIFY)
        ordinal = s.word("w0")
        s.add("normalized errno", ordinal, 0 if event in ("hole", "default") else raw)
        if event in ("eintr", "ordinal"):
            s.lookup(0xB0F640, 0x2035C8, 122, ordinal)
    s.until(cut)
    expected = 1 if event == "eintr" else 2 if event in ERRORS else 0
    s.add("frame reader result class", s.word("x0"), expected)
    if event not in ERRORS:
        s.add("frame reader Linux byte count", s.word("x1"), count)
    else:
        s.bytes_at("errno retains raw return", tls + s.bv(36), [s.a.extract(j*8+7,j*8,errno) for j in range(4)])
        s.bytes_at("installed callback table", s.bv(SLOT), HANDLERS.to_bytes(8, "little"))
    s.add("restored reader stack", s.word("sp"), frame)
    for reg, value in saved.items():
        s.add("preserved reader " + reg, s.word(reg), value)
    allowed = {(SLOT, 8), (tls.evaluate() + 36, 4)} if event in ERRORS else set()
    for address, size in s.native_stores:
        if frame.evaluate()-512 <= address and address + size <= frame.evaluate():
            continue
        if (address, size) not in allowed:
            raise ValueError("unexpected userspace store outside receive spills")
    return s.result()
