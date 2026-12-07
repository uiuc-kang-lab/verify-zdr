"""A fresh BN_new destination copies every ordinary P-384 coordinate width."""

from key_machine import Proof

RETURN = 0x770000


def coordinate(code, symbols, width):
    m = Proof(code)
    src = m.region("src", 0x3000000, 24, False)
    dst = m.region("dst", 0x3100000, 24)
    # A zero coordinate has no live limbs and may carry a null data pointer.
    if width:
        old_digits = m.region("old_digits", 0x3200000, 8 * width, False)
        new_digits = m.region("new_digits", 0x3300000, 8 * width)
    else:
        old_digits = m.a.bv(0, 64)
    stack = m.region("stack", 0x3400000, 96)
    sp = stack + 96
    m.store("src", 0, 8, old_digits)
    if width == 0:
        m.unknown("src", 0, 8, 0, "unused_zero_input_limb_pointer")
    m.store("src", 8, 4, width)
    cap = m.unknown("src", 12, 4, width + 3, "input_capacity")
    sign = m.unknown("src", 16, 4, 0, "input_sign")
    flag = m.unknown("src", 20, 4, 1, "input_flags")
    m.domain.extend(
        [m.a.bvuge(cap, m.a.bv(width, 32)), m.a.bvule(cap, m.a.bv(0x7FFFFFFF, 32)), (flag & 4) == 0]
    )
    m.store("dst", 0, 8, 0)
    m.store("dst", 8, 8, 0)
    m.store("dst", 16, 4, 0)
    m.store("dst", 20, 4, 1)
    limbs = [m.unknown("old_digits", 8 * i, 8, i + 1, f"limb_{i}") for i in range(width)]
    m.put("sp", sp)
    m.put("x0", dst)
    m.put("x1", src)
    m.put("x30", RETURN)
    saved = {i: m.reg(f"x{i}", 0x6000000 + 64 * i, True) for i in range(19, 30)}
    alloc = []

    def calloc():
        if not width or alloc:
            raise ValueError("unexpected coordinate allocation")
        m.check(m.reg("x0") == width, m.reg("x1") == 8)
        alloc.append(width)
        # No assumption about the initial contents is needed; poison them.
        for i in range(width):
            m.unknown("new_digits", 8 * i, 8, 0x1234, f"old_destination_{i}")
        m.ret(0x3A6590, new_digits)

    m.run(symbols["BN_copy"][0], RETURN, {symbols["CRYPTO_calloc"][0]: calloc})
    if bool(width) != bool(alloc):
        raise ValueError("missing growth of freshly allocated coordinate")
    m.check(
        m.reg("x0") == dst,
        m.reg("sp") == sp,
        m.load("dst", 8, 4) == width,
        m.load("dst", 12, 4) == width,
        m.load("dst", 16, 4) == sign,
        m.load("dst", 20, 4) == 1,
        m.load("dst", 0, 8) == (new_digits if width else 0),
        *(m.reg(f"x{i}") == v for i, v in saved.items()),
        *(m.load("new_digits", 8 * i, 8) == limb for i, limb in enumerate(limbs)),
    )
    return m.finish()
