"""Linked public BN_mod_exp routing, word overflow operators and the spill wrapper."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-compressed-set"))
from native_set import (
    State,
    walk,
    store_bn,
    setmem,
    cell,
    put,
    registers,
    load,
    assign,
    resume,
    P,
    E,
)

ORDINARY, WORD, MONT = 0x3A37F8, 0x3A38F4, 0x3A3D3C


def dispatch(image, n, flags):
    st = State(image, ORDINARY, 64)
    s = st.s
    out = st.obj("candidate")
    base = st.obj("base")
    exp = st.obj("exponent")
    p = st.obj("field")
    ctx = st.obj("context")
    pb = st.obj("prime_words", 48)
    store_bn(st, p, pb, s.bv(P, 384))
    setmem(s, base + 8, s.bv(n, 32))
    setmem(s, base + 16, s.bv(0, 32))
    low = s.symbol("original_low_limb", 9)
    buf = st.obj("input_words", 8 * n)
    setmem(s, base, buf)
    setmem(s, buf, low)
    for j, (obj, bits) in enumerate(zip((exp, base, p), flags, strict=True)):
        word = s.symbol(f"all_descriptor_flags_{j}", bits, 32)
        s.domain.append((word & 4) == bits)
        setmem(s, obj + 20, word)
    st.start(out, base, exp, p, ctx)
    use_word = n == 1 and not any(flags)
    walk(s, WORD if use_word else MONT)
    registers(
        s,
        x0=out,
        x1=low if use_word else base,
        x2=exp,
        x3=p,
        x4=ctx,
        x5=0,
        x30=st.lr,
        sp=st.sp,
        **st.old,
    )
    s.discharged()
    return len(s.claims)


def operators(image, pc):
    st = State(image, pc, 16)
    s = st.s
    w = s.symbol("machine_unsigned_word", 0xE123456789ABCDEF)
    b = s.symbol("machine_base_word", 0xD7EFABFD23210201)
    put(s, "x24", b)
    put(s, "x26", w)
    square = pc in (0x3A3A88, 0x3A3ACC)
    high = pc in (0x3A3A88, 0x3A3B60)
    a = s.a.zx(64, w if square else b)
    z = a * s.a.zx(64, w)
    walk(s, pc + 4)
    s.add(
        "exact selected multiplication half",
        s.word("x8" if high else "x26"),
        s.a.extract(127, 64, z) if high else s.a.extract(63, 0, z),
    )
    s.discharged()
    return len(s.claims)


def mul_word(image, n, carry, moved=False):
    st = State(image, 0x3AEE00, 32)
    s = st.s
    desc = st.obj("spill_accumulator")
    src = st.obj("original_live_words", 8 * (n + 1))
    factor = s.symbol("positive_raw_factor", 3)
    s.domain.append(factor != 0)
    setmem(s, desc, src)
    setmem(s, desc + 8, s.bv(n, 32))
    setmem(s, desc + 16, s.bv(0, 32))
    st.start(desc, factor)
    st.at(0x3A0DA4, 0x3AEE2C, src, src, n, factor)
    # The checked in-place row writes the low n words of the product and
    # returns the remaining high word. This continuation quantifies both.
    low = s.symbol("low_product_words", 9, 64 * n)
    high = s.symbol("row_carry", 2 if carry else 0)
    s.domain.append(high != 0 if carry else high == 0)
    assign(s, src, n, low)
    resume(s, 0x3AEE2C, high)
    dst = src
    if carry:
        st.at(0x3A6838, 0x3AEE44, desc, n + 1)
        if moved:
            dst = st.obj("relocated_spill_words", 8 * (n + 1))
            assign(s, dst, n, load(s, src, n))
            setmem(s, desc, dst)
        resume(s, 0x3AEE44, desc)
    walk(s, st.lr)
    s.add("retained low words", load(s, dst, n), low)
    if carry:
        s.add("retained high word", cell(s, dst + n * 8, 8), high)
    s.add("returned product top", cell(s, desc + 8, 4), n + int(carry))
    s.add("returned nonnegative sign", cell(s, desc + 16, 4), 0)
    return st.finish(1)


def exponent_flag(image, grow):
    st = State(image, 0x3AE288, 80)
    s = st.s
    out = st.obj("result")
    base = st.obj("base")
    exp = st.obj("root_exponent")
    p = st.obj("prime")
    ctx = st.obj("context")
    storage = st.obj("output_limbs", 48)
    mod = st.obj("field_limbs", 48)
    store_bn(st, p, mod, s.bv(P, 384))
    flag = s.symbol("saved_exponent_flags", 0, 32)
    setmem(s, exp + 20, flag)
    setmem(s, exp + 8, s.bv(0, 32))
    setmem(s, exp + 12, s.bv(0 if grow else 6, 32))
    setmem(s, exp + 16, s.bv(0, 32))
    if not grow:
        setmem(s, exp, storage)
    for k, v in dict(x19=ctx, x21=out, x22=p, x23=base, x24=exp, x28=1).items():
        put(s, k, v)
    if grow:
        st.call(0x3A6540, 0x3AD888, exp, exp, 6)
        setmem(s, exp, storage)
        setmem(s, exp + 12, s.bv(6, 32))
    st.at(ORDINARY, 0x3AE2D0, out, base, exp, p, ctx)
    s.add("actual exponent retains CT flag", cell(s, exp + 20, 4) & 4, flag & 4)
    s.add("actual exponent entering dispatch", load(s, storage, 6), E)
    s.discharged()
    return len(s.claims)


def normalized_remainder_flags(image):
    st = State(image, 0x3A7950, 32)
    s = st.s
    dest = st.obj("pooled_base")
    arg = st.obj("canonical_rhs")
    mod = st.obj("prime")
    ctx = st.obj("scratch")
    flags = s.symbol("ordinary_pool_flags", 0, 32)
    setmem(s, dest + 20, flags)
    st.start(dest, arg, mod, ctx)
    st.at(0x3A32D8, 0x3A7984, 0, dest, arg, mod, ctx)
    # The field-specialized divider in spill.py checks writes through the
    # successful nonnegative return and explicitly protects dest+20.
    setmem(s, dest + 16, s.bv(0, 32))
    resume(s, 0x3A7984, 1)
    walk(s, st.lr)
    s.add("nonnegative remainder preserves base flags", cell(s, dest + 20, 4), flags)
    return st.finish(1)


def zero_product(image):
    st = State(image, 0x3AEE00, 32)
    s = st.s
    obj = st.obj("empty_product")
    setmem(s, obj + 8, s.bv(0, 32))
    setmem(s, obj + 16, s.bv(0, 32))
    st.start(obj, s.symbol("word_on_zero", 17))
    walk(s, st.lr)
    s.add("empty product top", cell(s, obj + 8, 4), 0)
    s.add("empty product sign", cell(s, obj + 16, 4), 0)
    return st.finish(1)


def run(path):
    from itertools import product

    image = path.read_bytes()
    table = {
        f"{n}/{flags}": dispatch(image, n, flags)
        for n in range(1, 7)
        for flags in product((0, 4), repeat=3)
    }
    return dict(
        dispatch=table,
        exponent_flags={str(grow): exponent_flag(image, grow) for grow in (True, False)},
        reduction_flags=normalized_remainder_flags(image),
        raw_operators={
            hex(pc): operators(image, pc) for pc in (0x3A3A88, 0x3A3B60, 0x3A3ACC, 0x3A3A74)
        },
        zero_product=zero_product(image),
        spill_products={
            f"{n}/{carry}/{moved}": mul_word(image, n, carry, moved)
            for n in range(1, 7)
            for carry, moved in ((False, False), (True, False), (True, True))
        },
    )


if __name__ == "__main__":
    import json

    print(json.dumps(run(Path(sys.argv[1])), sort_keys=True))
