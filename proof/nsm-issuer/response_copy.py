"""Length-parametric linked musl memcpy for the aligned NSM document allocation."""

from triton import CALLBACK

from request_execution import Counterexample

from response_loops import Slice

MEMCPY = 0xB8D220
LIMIT = 12262
LOOP = MEMCPY + 304
TAIL = MEMCPY + 344
WORK = {*(f"x{i}" for i in range(1, 18)), "n", "z", "c", "v"}


def disjoint_from_copy_text(state, destination, length):
    return state.a.lor(
        [
            state.a.bvule(destination + length, state.bv(MEMCPY)),
            state.a.bvule(state.bv(MEMCPY + 396), destination),
        ]
    )


class Copy(Slice):
    """Observe one arbitrary byte j. Every load at a different index may vary freely.

    Repeated reads away from j may even disagree, which weakens the hypothesis.
    Guard each byte of every native store, then prove the writes cover j.
    """

    def __init__(self, image, pc, lo, hi, kmax=None):
        super().__init__(image, pc)
        self.n = self.symbol("copy_length", lo)
        self.j = self.symbol("arbitrary_index", 0)
        self.src = self.symbol("source", 0x101000)
        self.dst = self.symbol("destination", 0x201000)
        self.byte = self.symbol("input_byte", 0x5C, 8)
        self.k = self.symbol("committed_block_offset", 0)
        b = self.a
        z = self.bv(0)
        self.domain.extend(
            [
                b.bvuge(self.n, self.bv(lo)),
                b.bvule(self.n, self.bv(hi)),
                b.bvult(self.j, self.n),
                b.bvule(self.src, self.src + self.n),
                b.bvule(self.dst, self.dst + self.n),
                b.equal(self.dst & self.bv(15), z),
                disjoint_from_copy_text(self, self.dst, self.n),
                b.lor(
                    [
                        b.bvule(self.src + self.n, self.dst),
                        b.bvule(self.dst + self.n, self.src),
                    ]
                ),
            ]
        )
        if kmax is not None:
            self.domain.extend(
                [b.bvule(self.k, self.n), b.equal(self.k & self.bv(63), z)]
            )
            delta = self.n - self.k
            lower, upper = kmax
            self.domain.extend(
                [b.bvuge(delta, self.bv(lower)), b.bvule(delta, self.bv(upper))]
            )
        self.reg(self.r.x0, self.dst)
        self.reg(self.r.x1, self.src)
        self.reg(self.r.x2, self.n)
        self.lr = self.word("x30")
        self.hits = []
        self.serial = 0
        self.pending = []
        self.t.addCallback(CALLBACK.GET_CONCRETE_MEMORY_VALUE, self.on_read)

    def arbitrary_bytes(self, offset, size):
        parts = []
        for i in range(size):
            other = self.symbol(f"unconstrained_byte_{self.serial}", 0xA5, 8)
            self.serial += 1
            parts.append(
                self.a.ite(self.a.equal(self.j, offset + self.bv(i)), self.byte, other)
            )
        return self.a.concat(parts[::-1]) if len(parts) > 1 else parts[0]

    def on_read(self, ctx, mem):
        off = mem.getLeaAst() - self.src
        self.mem(mem.getAddress(), self.arbitrary_bytes(off, mem.getSize()))
        self.pending.append((mem.getAddress(), mem.getSize()))

    def assert_bool(self, label, test):
        if not test.evaluate():
            if not all(p.evaluate() for p in self.domain):
                raise ValueError("invalid copy witness")
            raise Counterexample(label + " fails on the concrete copy witness")
        self.claims.append((label, test))

    def bounded(self, off, width):
        return self.a.land(
            [
                self.a.bvuge(self.n, self.bv(width)),
                self.a.bvule(off, self.n - self.bv(width)),
            ]
        )

    def right_bytes(self, off, value, width):
        for i in range(width):
            matches = self.a.equal(off + self.bv(i), self.j)
            actual = self.a.extract(8 * i + 7, 8 * i, value)
            self.assert_bool(
                "byte origin",
                self.a.lor([self.a.lnot(matches), self.a.equal(actual, self.byte)]),
            )

    def ins(self, pc):
        self.pending.clear()
        ins = self.step(pc, WORK)
        inputs = {
            self.t.getParentRegister(reg).getName() for reg, _ in ins.getReadRegisters()
        }
        if not inputs <= WORK | {"x0", "x30", "pc", "xzr"}:
            raise ValueError("unsupported implicit memcpy register input")
        loads = ins.getLoadAccess()
        if self.pending != [(m.getAddress(), m.getSize()) for m, _ in loads]:
            raise ValueError("native read did not use the arbitrary byte model")
        for mem, _ in loads:
            self.assert_bool(
                "source range", self.bounded(mem.getLeaAst() - self.src, mem.getSize())
            )
        for mem, data in ins.getStoreAccess():
            off = mem.getLeaAst() - self.dst
            w = mem.getSize()
            self.assert_bool("destination range", self.bounded(off, w))
            self.right_bytes(off, data, w)
            self.hits.append(self.a.bvult(self.j - off, self.bv(w)))

    def coverage(self, interval):
        target = self.a.lor(self.hits) if len(self.hits) > 1 else self.hits[0]
        self.assert_bool("covered index interval", self.a.iff(target, interval))

    def arm_lanes(self, k, install):
        for i in range(8):
            reg = getattr(self.r, f"x{6 + i}")
            off = k + self.bv(16 + 8 * i)
            if install:
                self.reg(reg, self.arbitrary_bytes(off, 8))
            else:
                self.right_bytes(off, self.t.getRegisterAst(reg), 8)

    def pointers(self, k, install):
        for reg, expected in [
            (self.r.x1, self.src + k + self.bv(64)),
            (self.r.x2, self.n - k - self.bv(144)),
            (self.r.x3, self.dst + k),
            (self.r.x4, self.src + self.n),
            (self.r.x5, self.dst + self.n),
        ]:
            if install:
                self.reg(reg, expected)
            else:
                self.add(
                    "large-copy invariant pointer", self.t.getRegisterAst(reg), expected
                )
        self.arm_lanes(k, install)


def small(image, lo, hi):
    s = Copy(image, MEMCPY, lo, hi)
    for _ in range(64):
        pc = s.word("pc").evaluate()
        s.ins(pc)
        if s.static(pc, 4, 5) == bytes.fromhex("c0035fd6"):
            break
    else:
        raise ValueError("small copy did not return")
    s.add("memcpy return", s.word("pc"), s.lr)
    s.coverage(s.a.equal(s.j, s.j))
    s.discharged()
    return len(s.claims)


def large(image):
    # k counts complete 64-byte blocks advanced after the initial 16-byte store.
    s = Copy(image, MEMCPY, 129, LIMIT)
    for off in [0, 4, 8, 12, *range(256, 304, 4)]:
        s.ins(MEMCPY + off)
    s.coverage(s.a.bvult(s.j, s.bv(16)))
    s.pointers(s.bv(0), False)
    s.add(
        "initial large successor",
        s.word("pc"),
        s.a.ite(s.a.bvugt(s.n, s.bv(144)), s.bv(LOOP), s.bv(TAIL)),
    )
    s.discharged()
    counts = {"initialize": len(s.claims)}

    s = Copy(image, LOOP, 145, LIMIT, (145, LIMIT))
    s.pointers(s.k, True)
    for off in range(304, 344, 4):
        s.ins(MEMCPY + off)
    s.coverage(s.a.bvult(s.j - (s.k + s.bv(16)), s.bv(64)))
    nxt = s.k + s.bv(64)
    s.pointers(nxt, False)
    carry = s.a.bvugt(s.n - nxt, s.bv(144))
    s.add("copy loop successor", s.word("pc"), s.a.ite(carry, s.bv(LOOP), s.bv(TAIL)))
    s.assert_bool("decreasing rank", s.a.bvult(s.n - nxt, s.n - s.k))
    s.assert_bool(
        "next offset",
        s.a.land([s.a.bvule(nxt, s.n), s.a.equal(nxt & s.bv(63), s.bv(0))]),
    )
    s.assert_bool("prefetched lanes fit at next entry", s.a.bvuge(s.n - nxt, s.bv(80)))
    s.discharged()
    counts["advance_64"] = len(s.claims)

    s = Copy(image, TAIL, 129, LIMIT, (80, 144))
    s.pointers(s.k, True)
    for off in range(344, 396, 4):
        s.ins(MEMCPY + off)
    # Bytes below k+16 were committed by initialization and earlier iterations.
    complete = s.a.lor([s.a.bvult(s.j, s.k + s.bv(16)), *s.hits])
    s.assert_bool("tail fills all remaining indices", complete)
    s.add("large memcpy return", s.word("pc"), s.lr)
    s.discharged()
    return {**counts, "finish": len(s.claims)}


def copy_rule(image):
    groups = ((1, 3), (4, 7), (8, 15), (16, 32), (33, 64), (65, 96), (97, 128))
    return {
        "short_paths": {f"{lo}-{hi}": small(image, lo, hi) for lo, hi in groups},
        "long_loop": large(image),
    }
