"""Original AArch64 client first-flight writes, including Linux errno classification."""

import importlib.util
from pathlib import Path
import struct


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("first_flight_wire", HERE.parent / "offer-wire/machine.py")
wire = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wire)
from request_execution import Region

ENTRY, PREFIX, BODY_INIT, BODY, COMPLETE = 0x383528, 0x383548, 0x383578, 0x383584, 0x3835B4
FAILED, CLEANUP = 0x383620, 0x3838F8
SVC = {"checked": 0x56D9BC, "direct": 0x56D86C}
CLASSIFY, LOAD, DEFAULT = 0x54453C, 0x544550, 0x544558
TABLE, OS_SLOT, HANDLERS, GOT = 0x3072F8, 0x609368, 0x5F1630, 0x5F3DA8


def relro(image, address, size):
    off = struct.unpack_from("<Q", image, 32)[0]
    stride, count = struct.unpack_from("<HH", image, 54)
    for k in range(count):
        kind, _, _, base, _, _, length, _ = struct.unpack_from("<IIQQQQQQ", image, off + stride*k)
        if kind == 0x6474E552 and base <= address and address + size <= base + length:
            return
    raise ValueError("expected protected GOT or Rust callback table")


class FirstFlight(wire.Wire):
    def __init__(self, image, callbacks):
        super().__init__(image, stack_bytes=0xE00, sp_offset=256)
        for address, wanted in ((GOT, OS_SLOT), (HANDLERS + 8, CLASSIFY)):
            relro(image, address, 8)
            data = self.static(address, 8, 6)
            if int.from_bytes(data, "little") != wanted:
                raise ValueError("different linked error classifier")
            self.t.setConcreteMemoryAreaValue(address, data)
            self.immutable.update(range(address, address + 8))
            self.initialized.update(range(address, address + 8))

        # These are the actual mutable Rust OS_FUNCTIONS storage and its ELF
        # initializer. Native write() installs HANDLERS on the first errno.
        self.regions.append(Region("OS_FUNCTIONS", OS_SLOT, 8, self.bv(OS_SLOT), True))
        old = int.from_bytes(self.static(OS_SLOT, 8, 6), "little")
        if old == HANDLERS:
            raise ValueError("expected the cold ELF initializer")
        self.words(self.bv(OS_SLOT), old if callbacks == "cold" else HANDLERS)

    def ordinal_return(self, errno):
        # The indexed LDRB is interpreted with its real finite, read-only table.
        # All possible addresses are covered by the checked preceding range branch.
        self.until(LOAD)
        table = self.static(TABLE, 122, 4)
        if [i + 1 for i, val in enumerate(table) if val == 35] != [4]:
            raise ValueError("wrong Interrupted identity in native ErrorKind table")
        idx = self.word("w8")
        self.add("native errno table base", self.word("x9"), TABLE)
        self.add("native errno table index", idx, self.a.extract(31, 0, errno) - self.bv(1, 32))
        self.claims.append(("native errno table bound", self.a.bvult(idx, self.bv(len(table), 32))))
        inst = self.ins()
        if (inst.getDisassembly() != "ldrb w0, [x9, w8, uxtw]"
                or len(inst.getLoadAccess()) != 1 or inst.getStoreAccess()):
            raise ValueError("wrong native ErrorKind indexed load")
        mem, _ = inst.getLoadAccess()[0]
        if mem.getSize() != 1:
            raise ValueError("wrong native ErrorKind entry width")
        self.add("native ErrorKind element address", mem.getLeaAst(), self.bv(TABLE) + self.a.zx(32, idx))
        value = self.bv(table[-1], 8)
        for j in reversed(range(len(table) - 1)):
            value = self.a.ite(self.a.equal(idx, self.bv(j, 32)), self.bv(table[j], 8), value)
        if self.word("x0").evaluate() != value.evaluate():
            raise ValueError("instruction disagrees with indexed load at witness")
        self.reg(self.r.x0, self.a.zx(56, value))


def path(image, part, event, cancel="checked", callbacks="installed"):
    """Prove a cursor induction step with the actual kernel return in x0."""
    s = FirstFlight(image, callbacks)
    extent, head, initial, end = ((4, PREFIX, ENTRY, BODY_INIT) if part == "header"
                                  else (48, BODY, BODY_INIT, COMPLETE))
    sock = s.place("TcpStream", 4)
    io = s.place("borrow_of_TcpStream", 8)
    result = s.place("client_return", 0x124, True)
    tls = s.place("thread_state", 208, True)
    pending = tls + s.bv(44)
    disabled = tls + s.bv(48)
    s.write(pending, [0] * 4)
    s.write(disabled, [int(cancel == "direct")])
    s.reg(s.r.tpidr_el0, tls + s.bv(200))
    fd = s.symbol("connected_fd", 7, 32)
    s.domain.append(s.a.bvule(fd, s.bv(0x7FFFFFFF, 32)))
    s.write(sock, [s.a.extract(8*j+7, 8*j, fd) for j in range(4)])
    s.words(io, sock)
    s.put(x19=result, x22=io)
    frame = s.sp
    header, packet = frame + s.bv(0xB80), frame + s.bv(0x30)
    flight = s.arbitrary("first_flight_", 48)
    s.write(packet, flight)
    fixed = bytes.fromhex("00000030")
    s.start(initial)
    s.until(head)
    if part == "header":
        s.bytes_at("native header", header, fixed)
    s.bytes_at("saved first flight", packet, flight)
    base = header if part == "header" else packet
    s.add("initial cursor", s.word("x24"), 0)
    s.add("initial extent", s.word("x25"), extent)
    s.add("native frame base", s.word("x26"), base)
    i = s.symbol("prior_prefix", 1)
    s.domain.append(s.a.bvult(i, s.bv(extent)))
    s.put(x24=i)
    preserved = {r: s.word(r) for r in [f"x{j}" for j in range(19, 30)] if r != "x24"}
    mark = len(s.native_stores)
    trap = SVC[cancel]
    s.until(trap)
    if s.static(trap, 4, 5) != bytes.fromhex("010000d4"):
        raise ValueError("wrong sendto trap instruction")
    s.add("Linux sendto", s.word("x8"), 206)
    s.args("sendto suffix", s.a.zx(32, fd), base+i, s.bv(extent)-i, 0x4000, 0, 0)
    if event == "progress":
        k = s.symbol("returned_count", 1)
        s.domain.extend([s.a.bvugt(k, s.bv(0)), s.a.bvule(k, s.bv(extent)-i)])
    elif event == "zero":
        k = s.bv(0)
    else:
        witness, lo, hi = {"eintr": (4, 4, 4), "table_error": (32, 1, 122), "other_error": (123, 123, 4095)}[event]
        errno = s.symbol("kernel_errno", witness)
        s.domain.extend([s.a.bvuge(errno, s.bv(lo)), s.a.bvule(errno, s.bv(hi))])
        if event == "table_error":
            s.domain.append(s.a.distinct(errno, s.bv(4)))
        k = -errno
    s.put(x0=k)
    s.start(trap+4)
    if event not in ("progress", "zero"):
        s.until(CLASSIFY)
        s.add("errno from syscall return through TLS", s.word("w0"), s.a.extract(31, 0, errno))
        if event != "other_error":
            s.ordinal_return(errno)
        else:
            s.until(DEFAULT)
    classified = 0x383558 if part == "header" else 0x383594
    s.until(classified)
    status = 0 if event in ("progress", "zero") else 1 if event == "eintr" else 2
    s.add("native write classification", s.word("x0"), status)
    if status == 0:
        s.add("native write count", s.word("x1"), k)
    else:
        s.bytes_at("native TLS errno", tls + s.bv(36),
                   [s.a.extract(8*j+7, 8*j, errno) for j in range(4)])
        s.bytes_at("installed OS error callbacks", s.bv(OS_SLOT), HANDLERS.to_bytes(8, "little"))
    if event == "progress":
        branch = 0x383574 if part == "header" else 0x3835B0
        s.until(branch)
        s.ins()
        s.add("advance by exact syscall count", s.word("x24"), i+k)
        s.add("retry suffix or finish extent", s.word("pc"),
              s.a.ite(s.a.equal(i+k, s.bv(extent)), s.bv(end), s.bv(head)))
        s.claims.extend([("strict progress", s.a.bvugt(i+k, i)), ("within extent", s.a.bvule(i+k, s.bv(extent)))])
    elif event == "eintr":
        s.until(head, FAILED, end)
        s.add("EINTR retries the same loop", s.word("pc"), head)
        s.add("interrupted write retains cursor", s.word("x24"), i)
    else:
        s.until(FAILED, head, end)
        s.add("I/O error selects client failure", s.word("pc"), FAILED)
        s.add("terminal write retains cursor", s.word("x24"), i)
        s.until(CLEANUP)
        s.bytes_at("client error tag", result, [3])
        s.bytes_at("client I/O error variant", result+s.bv(0x123), [2])
    for r, value in preserved.items():
        s.add("retained caller " + r, s.word(r), value)
    s.add("restored caller SP", s.word("sp"), frame)
    s.bytes_at("preserved first flight", packet, flight)
    if part == "header":
        s.bytes_at("preserved prefix", header, fixed)
    # Disjointness plus checked address normalization ensures no instruction can
    # modify the frame bytes, stream borrow, or other caller data during a send.
    allowed = {(tls.evaluate()+36, 4), (OS_SLOT, 8)}
    if event not in ("progress", "eintr"):
        allowed |= {(result.evaluate(), 1), (result.evaluate()+0x123, 1)}
    for addr, width in s.native_stores[mark:]:
        if frame.evaluate()-256 <= addr and addr+width <= frame.evaluate():
            continue
        if (addr, width) not in allowed:
            raise ValueError("unexpected caller-visible write during send")
    return s.result()
