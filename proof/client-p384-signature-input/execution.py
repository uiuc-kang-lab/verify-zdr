"""Source-bound execution with checked read/write ownership and two SMT solvers."""
from machine import Slice, cell, region, setmem
from native import REGS, preserved, put, registers, resume

MALLOC, FREE = 0x560b5c, 0x560a74
ZALLOC, ARRAY, CRYPTO_FREE = 0x429784, 0x41f7c8, 0x429b48
ERR_NEW, ERR_DEBUG, ERR_SET = 0x3e9cec, 0x3e9de0, 0x3e9ee0
MALLOC_IMPL, MALLOC_DEFAULT, FREE_IMPL, CUSTOMIZED = 0x607db8, 0x5f36f8, 0x607dc8, 0x6098e8
SOURCE_FILE = 0x212431
STOP = 0x75000000


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Run:
    """Leave unread initial heap/stack bytes opaque and reject a premature load."""
    def __init__(self, image, pc, stack_bytes, caller_bytes=0):
        self.s = Slice(image, pc)
        self.initialized = set()
        self.live = set()
        self.globals = {}
        self.input_reads = []
        self.stack = self.object("stack", 0x51000000, stack_bytes + caller_bytes)
        self.sp = self.stack + stack_bytes
        self.s.domain.append((self.sp & 15) == 0)
        put(self.s, "sp", self.sp)
        self.saved = preserved(self.s)
        self.lr = self.s.symbol("incoming_link_register", STOP)
        put(self.s, "x30", self.lr)

    def object(self, label, witness, size, writable=True, live=True):
        p = region(self.s, label, witness, size, writable)
        if live:
            self.live.add(label)
        return p

    def init(self, p, expr):
        setmem(self.s, p, expr)
        at = p.evaluate()
        self.initialized.update(range(at, at + expr.getBitvectorSize() // 8))

    def global_at(self, addr, width, value, writable=False):
        self.globals[addr, width] = writable
        self.init(self.s.bv(addr), value)

    def actual_default(self, addr, expected):
        data = self.s.static(addr, 8, 6)
        require(int.from_bytes(data, "little") == expected, "original allocation method")
        self.global_at(addr, 8, self.s.bv(expected))

    def step(self, pc):
        s = self.s
        if pc == 0x56c480:
            # Triton cannot lift DUP V0.16B, W1. Decode its exact encoding and
            # replicate the selected low byte into the sixteen architectural lanes.
            require(s.static(pc, 4, 5).hex() == "200c014e", "different byte-replicate instruction")
            s.add("DUP instruction address", s.word("pc"), pc)
            put(s, "q0", s.a.concat([s.a.extract(7, 0, s.word("x1"))] * 16))
            put(s, "pc", pc+4)
            s.steps.append(pc)
            return
        ins = s.step(pc, REGS | {"q0"})
        for writing, accesses in ((False, ins.getLoadAccess()), (True, ins.getStoreAccess())):
            for mem, _ in accesses:
                addr, size = mem.getAddress(), mem.getSize()
                if (addr, size) in self.globals:
                    require(not writing or self.globals[addr, size], "write to a fixed method slot")
                    s.add("absolute method or customization slot", mem.getLeaAst(), addr)
                else:
                    regions = [r for r in s.regions if r.witness <= addr and addr + size <= r.witness + r.size]
                    require(len(regions) == 1, "access outside owned region")
                    r = regions[0]
                    require(r.name in self.live and (not writing or r.writable), "region lifetime or write permission")
                    s.add("exact native memory operand", mem.getLeaAst(), r.pointer + addr - r.witness)
                    if r.name == "original_input":
                        require(not writing and size == 1, "unexpected original input access")
                        self.input_reads.append(addr-r.witness)
                if writing:
                    self.initialized.update(range(addr, addr + size))
                else:
                    require(all(b in self.initialized for b in range(addr, addr + size)), "read before initialization")

    def returned(self, site, ret=None):
        # The public service can overwrite every byte below its incoming stack pointer.
        limit = self.s.word("sp").evaluate()
        require(self.stack.evaluate() <= limit <= self.sp.evaluate(), "external service stack bounds")
        self.s.add("external service stack", self.s.word("sp"), self.stack+(limit-self.stack.evaluate()))
        self.initialized.difference_update(range(self.stack.evaluate(), limit))
        resume(self.s, site, 0 if ret is None else ret)
        if ret is None:
            self.s.t.symbolizeRegister(self.s.r.x0, "unspecified_void_result")


def allocator(image, count, already_set, fail, enter_array):
    """The native zero allocator, including musl memset, from one raw malloc."""
    x = Run(image, ARRAY if enter_array else ZALLOC, 48)
    s = x.s
    area = x.object("returned_heap", 0x51002000, count, live=False)
    prior = s.symbol("customization_byte", 0xa1 if already_set else 0xa0, 8)
    s.domain.append((prior & 1) == int(already_set))
    x.actual_default(MALLOC_IMPL, 0x4296d4)
    x.actual_default(MALLOC_DEFAULT, 0x4296d4)
    x.global_at(CUSTOMIZED, 1, prior, True)
    line = 0x117 if enter_array else 0xf6
    if enter_array:
        put(s, "x0", count // 8); put(s, "x1", 8)
        put(s, "x2", SOURCE_FILE); put(s, "x3", line)
    else:
        put(s, "x0", count); put(s, "x1", SOURCE_FILE); put(s, "x2", line)
    calls = []
    for _ in range(90):
        pc = s.word("pc").evaluate()
        if pc == STOP:
            break
        if pc in (MALLOC, ERR_NEW, ERR_DEBUG, ERR_SET):
            s.add("reached external service", s.word("pc"), pc)
            calls.append(pc)
            if pc == MALLOC:
                registers(s, x0=count)
                if not fail:
                    x.live.add("returned_heap")
                x.returned(0x429824, 0 if fail else area)
            elif pc == ERR_NEW:
                x.returned(0x4297dc)
            elif pc == ERR_DEBUG:
                registers(s, x0=SOURCE_FILE, x1=line, x2=0)
                x.returned(0x4297ec)
            else:
                registers(s, x0=15, x1=0xc0100, x2=0)
                x.returned(0x429800)
        else:
            x.step(pc)
    registers(s, pc=x.lr, sp=x.sp, x0=0 if fail else area, **x.saved)
    require(calls == [MALLOC] + ([ERR_NEW, ERR_DEBUG, ERR_SET] if fail else []), "allocation call history")
    s.add("allocator customization state", cell(s, s.bv(CUSTOMIZED), 1), prior if already_set else 1)
    if not fail:
        for i in range(count):
            require(area.evaluate()+i in x.initialized, "allocator omitted part of zero initialization")
            s.add("zeroed requested payload", cell(s, area+i), 0)
    s.discharged()
    return len(s.steps), len(s.claims)


def import_value(image, leading, borrowed, failure):
    """From the linked caller's input registers to the real error/success branches."""
    digest_start, scalar_start = 0x3cbbe4, 0x3910d4
    x = Run(image, digest_start if borrowed else scalar_start, 192, 16 if borrowed else 0)
    s = x.s
    words = (48-leading+7)//8
    source = x.object("original_input", 0x51002000, 48, False)
    number = x.object("descriptor", 0x51003000, 24, live=borrowed)
    backing = x.object("limbs", 0x51004000, max(8, 8*words), live=False)
    data = []
    for i in range(48):
        b = s.bv(0,8) if i < leading else s.symbol("input_%d" % i, 1+i, 8)
        if i == leading and failure != "descriptor":
            s.domain.append(b != 0)
        data.append(b)
        x.init(source+i, b)
    if borrowed:
        for off in (0, 8, 16):
            x.init(number+off, s.bv(0))
        # SP+4 in the ECDSA caller is the 384-bit order width already established.
        # This live caller word sits above the incoming stack pointer.
        x.init(x.sp+4, s.bv(384,32))
        put(s, "x28", source); put(s, "x27", 48); put(s, "x24", number)
    else:
        put(s, "x20", source); put(s, "x21", 48)
    incoming = preserved(s)
    x.actual_default(FREE_IMPL, CRYPTO_FREE)
    stop = (0x3cbcf4 if failure else 0x3a7f88) if borrowed else (0x3910f4 if failure else 0x3910e8)
    requests, freed = [], []
    for _ in range(1500):
        pc = s.word("pc").evaluate()
        if pc == stop:
            break
        if pc in (ZALLOC, ARRAY):
            s.add("exact allocated entry", s.word("pc"), pc)
            descriptor = pc == ZALLOC
            count = 24 if descriptor else 8*words
            if descriptor:
                registers(s, x0=24, x1=SOURCE_FILE, x2=0xf6)
            else:
                registers(s, x0=words, x1=8, x2=SOURCE_FILE, x3=0x117)
            requests.append(count)
            rejected = failure == ("descriptor" if descriptor else "limbs")
            obj = number if descriptor else backing
            if not rejected:
                # The allocator lemma above proves these writes from raw musl malloc.
                x.live.add("descriptor" if descriptor else "limbs")
                for off in range(0, count, 8):
                    x.init(obj+off, s.bv(0))
            x.returned(0x3a69a0 if descriptor else 0x3a6590, 0 if rejected else obj)
        elif pc == FREE:
            s.add("reached ordinary libc free", s.word("pc"), FREE)
            which = len(freed)
            require(which < 2, "extra free")
            registers(s, x0=0 if which == 0 else number)
            if which == 1:
                x.live.remove("descriptor")
            x.returned(0x3a6c68 if which == 0 else 0x3a6ca0)
            freed.append("null" if which == 0 else "descriptor")
        else:
            x.step(pc)
    link = (0x3cbbf4 if failure else 0x3cbc3c) if borrowed else 0x3910e4
    registers(s, pc=stop, sp=x.sp, x30=link, **incoming)
    expected = ([] if borrowed else [24]) + ([8*words] if words and failure != "descriptor" else [])
    require(requests == expected, "allocation request order and sizes")
    scan = list(range(min(leading+1,48))) if failure != "descriptor" else []
    packed = list(range(47,leading-1,-1)) if failure is None else []
    require(x.input_reads == scan+packed, "original input byte-read sequence")
    want_free = ["null", "descriptor"] if failure == "limbs" and not borrowed else []
    require(freed == want_free, "ownership-specific frees")
    if failure:
        registers(s, x0=0)
    if not failure or borrowed:
        flags = 0 if borrowed else 1
        for off, width, val in ((0,8,backing if words and not failure else 0),
                                (8,4,words if not failure else 0), (12,4,words if not failure else 0),
                                (16,4,0), (20,4,flags)):
            s.add("returned or retained descriptor field %d" % off, cell(s,number+off,width), val)
    if not failure:
        if borrowed:
            registers(s, x0=x.saved["x22"], x1=number, x2=x.saved["x26"],
                      x3=x.saved["x25"], x4=x.saved["x19"])
        else:
            registers(s, x0=number)
        for i in range(words):
            for j in range(8):
                start = 47 - 8*i - j
                s.add("original magnitude byte in numerical limb order", cell(s,backing+8*i+j), data[start])
    s.discharged()
    return len(s.steps), len(s.claims), requests, freed
