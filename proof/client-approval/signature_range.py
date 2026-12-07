"""Induction over the 48 actual big-endian P-384 scalar bytes in in_range."""

from response_loops import Slice

ENTRY = 0x51F140
HEAD = 0x51F17C
TAIL = 0x51F19C
ORDER_ADDR = 0x306060
ORDER = bytes.fromhex(
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973"
)
CLOBBERS = {"x8", "x9", "x10", "x11", "x12", "x13", "n", "z", "c", "v"}


def boolean(s, p):
    return s.a.ite(p, s.bv(1), s.bv(0))


def rule(image):
    s = Slice(image, ENTRY)
    if s.static(ORDER_ADDR, 48, 4) != ORDER:
        raise ValueError("wrong linked group order")
    s.reg(s.r.x1, s.bv(48))
    s.domain.append(s.a.equal(s.word("x0"), s.word("x0")))
    for pc in range(ENTRY, 0x51F164, 4):
        ins = s.step(pc, CLOBBERS)
        if ins.getStoreAccess() or ins.getLoadAccess():
            raise ValueError("unexpected scalar prologue memory")
    for name, x in [
        ("pc", HEAD),
        ("x8", 0),
        ("x9", 0),
        ("x10", 0),
        ("x12", 0),
        ("x11", ORDER_ADDR),
    ]:
        s.add("initial lexicographic state", s.word(name), x)
    s.discharged()
    obligations = {"initialization": len(s.claims)}
    for relation in ("less", "equal", "greater"):
        s = Slice(image, HEAD)
        src = s.symbol("signature_bytes", 0x66000000)
        i = s.symbol("offset", 5)
        any_bits = s.symbol("prefix_is_nonzero", 0, 1)
        value = s.symbol("input_octet", 2, 8)
        # The transfer holds for *any* bound octet, including the actual one
        # read from the pinned order at ORDER_ADDR+i.
        bound = s.symbol("bound_octet", 4, 8)
        s.reg(s.r.x0, src)
        s.reg(s.r.x8, s.a.zx(63, any_bits))
        s.reg(s.r.x9, i)
        s.reg(s.r.x10, s.bv(int(relation == "less")))
        s.reg(s.r.x12, s.bv(int(relation == "greater")))
        s.reg(s.r.x11, s.bv(ORDER_ADDR))
        s.domain.extend([s.a.bvult(i, s.bv(48)), s.a.bvule(src, src + s.bv(48))])
        s.mem(src.evaluate() + i.evaluate(), value)
        s.mem(ORDER_ADDR + i.evaluate(), bound)
        loads = []
        pcs = [HEAD, HEAD + 4]
        if relation != "less":
            pcs.append(HEAD + 8)
            if relation == "equal":
                pcs.extend(range(HEAD + 12, TAIL, 4))
        for pc in pcs + list(range(0x51F164, HEAD, 4)):
            ins = s.step(pc, CLOBBERS)
            if ins.getStoreAccess():
                raise ValueError("scalar validation writes memory")
            loads.extend(ins.getLoadAccess())
        expected = [src + i] + ([s.bv(ORDER_ADDR) + i] if relation == "equal" else [])
        if len(loads) != len(expected) or any(m.getSize() != 1 for m, _ in loads):
            raise ValueError("wrong scalar read footprint")
        for (m, _), ea in zip(loads, expected):
            s.add("scalar byte read address", m.getLeaAst(), ea)
        s.add("preserved order table", s.word("x11"), ORDER_ADDR)
        lt = (
            boolean(s, s.a.bvult(value, bound))
            if relation == "equal"
            else s.bv(int(relation == "less"))
        )
        gt = (
            boolean(s, s.a.bvugt(value, bound))
            if relation == "equal"
            else s.bv(int(relation == "greater"))
        )
        s.add("next prefix less", s.word("x10"), lt)
        s.add("next prefix greater", s.word("x12"), gt)
        nz = s.a.lor([s.a.equal(any_bits, s.bv(1, 1)), s.a.distinct(value, s.bv(0, 8))])
        s.add("next prefix nonzero", s.word("x8"), boolean(s, nz))
        nxt = i + s.bv(1)
        s.add("one byte progress", s.word("x9"), nxt)
        s.add(
            "last octet or loop",
            s.word("pc"),
            s.a.ite(s.a.equal(nxt, s.bv(48)), s.bv(TAIL), s.bv(HEAD)),
        )
        s.discharged()
        obligations[relation] = len(s.claims)
    s = Slice(image, TAIL)
    lr = s.word("x30")
    lt = s.symbol("less", 1, 1)
    nz = s.symbol("nonzero", 1, 1)
    s.domain.append(s.a.equal(lr, lr))
    s.reg(s.r.x10, s.a.zx(63, lt))
    s.reg(s.r.x8, s.a.zx(63, nz))
    for pc in range(TAIL, TAIL + 12, 4):
        ins = s.step(pc, {"x0", "x8"})
        if ins.getLoadAccess() or ins.getStoreAccess():
            raise ValueError("scalar return accesses memory")
    s.add("valid iff nonzero and below order", s.word("x0"), s.a.zx(63, lt & nz))
    s.add("original scalar return", s.word("pc"), lr)
    s.discharged()
    obligations["return"] = len(s.claims)
    return obligations
