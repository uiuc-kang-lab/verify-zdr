"""Native transfer rules for the two response wipes and the native errno classifier."""

from triton import EXCEPTION, SOLVER, Instruction, MemoryAccess

from request_execution import Request

WIPE_HEADS = (0xB14158, 0xB14170)
RESPONSE_CAPACITY = 12288
ERRNO_FROM_I32 = 0xB39C90
ERRNO_TABLE = 0x5EFC84


class Slice(Request):
    def __init__(self, image, pc):
        super().__init__(image)
        for register in [
            self.r.sp,
            *(getattr(self.r, f"x{i}") for i in range(31)),
            *(getattr(self.r, flag) for flag in ("n", "z", "c", "v")),
        ]:
            self.t.symbolizeRegister(register, register.getName())
        self.reg(self.r.pc, self.bv(pc))

    def step(self, pc, writable):
        self.steps.append(pc)
        self.add("slice instruction address", self.word("pc"), pc)
        ins = Instruction(pc, self.static(pc, 4, 5))
        if self.t.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError("unsupported slice instruction " + str(ins))
        changed = {
            self.t.getParentRegister(reg).getName()
            for reg, _ in ins.getWrittenRegisters()
        }
        if ins.getUndefinedRegisters() or not changed <= writable | {"pc"}:
            raise ValueError("slice changed registers outside its frame")
        return ins

    def discharged(self):
        domain = self.a.land(self.domain) if len(self.domain) > 1 else self.domain[0]
        if not domain.evaluate():
            raise ValueError("empty slice witness")
        for s in (SOLVER.Z3, SOLVER.BITWUZLA):
            self.t.setSolver(s)
            self.verify_groups(domain)


def wipe_step(image, head):
    """For arbitrary 0 <= i < 12288, store one zero at buf+i and advance.

    The successor is the head exactly while i+1 < 12288. No other memory or
    register is writable. At the unique exit CMP sets NZCV=0110 (Z and C).
    """
    s = Slice(image, head)
    counter = s.symbol("i", 0)
    base = s.symbol("buf", 0x55060000)
    s.reg(s.r.x8, counter)
    s.reg(s.r.x22, base)
    limit = s.bv(RESPONSE_CAPACITY)
    s.domain.append(s.a.bvult(counter, limit))
    stores = []
    for j in range(5):
        ins = s.step(head + 4 * j, {"x8", "x9", "n", "z", "c", "v"})
        if ins.getLoadAccess():
            raise ValueError("response wipe reads memory")
        stores.extend(ins.getStoreAccess())
    if len(stores) != 1 or stores[0][0].getSize() != 1:
        raise ValueError("expected one byte store per wipe step")
    address, value = stores[0]
    s.add("wipe address", address.getLeaAst(), base + counter)
    s.add("wipe value", value, 0)
    nxt = counter + s.bv(1)
    done = s.a.equal(nxt, limit)
    s.add("wipe counter", s.word("x8"), nxt)
    s.add("wipe scratch", s.word("x9"), counter)
    s.add("wipe successor", s.word("pc"), s.a.ite(done, s.bv(head + 20), s.bv(head)))
    for flag, val in [("n", 0), ("z", 1), ("c", 1), ("v", 0)]:
        # This implication is checked over the whole induction domain, including
        # i=12287, although the one concrete witness starts at zero.
        s.claims.append(
            (
                "wipe exit flags",
                s.a.lor([s.a.lnot(done), s.a.equal(s.word(flag), s.bv(val, 1))]),
            )
        )
    s.discharged()


def errno_returns(image):
    """Check both native branches for arbitrary w0; the return value is unused.

    In the table case the address can vary with errno. Its entire range is a
    mapped read-only literal. Give the loaded byte arbitrary contents, then
    verify that it cannot affect the return address or any preserved register.
    """
    image_slice = Request(image)
    image_slice.static(ERRNO_TABLE, 133, 4)
    for table_case in (False, True):
        s = Slice(image, ERRNO_FROM_I32)
        code = s.symbol("errno32", 1 if table_case else 0, 32)
        s.reg(s.r.x0, s.a.zx(32, code))
        lr = s.word("x30")
        index = code - s.bv(1, 32)
        inside = s.a.bvule(index, s.bv(132, 32))
        s.domain.append(inside if table_case else s.a.lnot(inside))
        s.t.symbolizeMemory(MemoryAccess(ERRNO_TABLE, 1), "arbitrary_lookup_byte")
        loads = []
        offsets = [0, 4, 8] + ([12, 16, 20, 24] if table_case else [28, 32])
        for pos in offsets:
            ins = s.step(ERRNO_FROM_I32 + pos, {"x0", "x8", "x9", "n", "z", "c", "v"})
            if ins.getStoreAccess():
                raise ValueError("errno classifier writes memory")
            loads.extend(ins.getLoadAccess())
        if len(loads) != int(table_case):
            raise ValueError("unexpected errno lookup")
        if loads:
            address, _ = loads[0]
            if address.getSize() != 1:
                raise ValueError("wrong errno lookup width")
            s.add(
                "errno table index",
                address.getLeaAst(),
                s.bv(ERRNO_TABLE) + s.a.zx(32, index),
            )
        s.add("errno classifier return", s.word("pc"), lr)
        s.discharged()
