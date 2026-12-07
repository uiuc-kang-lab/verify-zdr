"""Compose the seven BN_copy cases with the real point, key and verifier callers."""

from dispatch import GROUP_METHOD, KEY_DEFAULT, KEY_METHOD
from key_machine import Proof

ENTRY = 0x38F618  # Native Nitro verifier, prior successful decoder return.
END = 0x3CB98C  # Signature callback after loading the published point into X23.


def route(code, sym, tables):
    m = Proof(code)
    base = {}
    for name, address, size, mutable in [
        ("group", 0x3000000, 184, False),
        ("cloned_group", 0x3100000, 184, False),
        ("point", 0x3200000, 48, False),
        ("duplicate", 0x3300000, 48, True),
        ("key", 0x3400000, 104, True),
        ("stack", 0x3500000, 1536, True),
        ("cofactor", 0x3600000, 24, False),
        ("cofactor_digit", 0x3610000, 8, False),
        ("check_ctx", 0x3620000, 128, True),
    ]:
        base[name] = m.region(name, address, size, mutable)
    for addr, data in tables:
        m.region(f"table_{addr:x}", addr, len(data), False, fixed=True)
        m.t.setConcreteMemoryAreaValue(addr, data)
    stack = base["stack"] + 1280
    # The decoder caller frame places X29 at SP+64; NID is secp384r1.
    m.put("sp", stack)
    m.put("x29", stack + 64)
    m.put("x19", base["group"])
    m.put("x21", base["point"])
    for name in ("point", "group", "cloned_group"):
        m.store(name, 0, 8, GROUP_METHOD)
        m.store(name, 8 if name == "point" else 32, 4, 715)
    m.region("default_key_method", KEY_DEFAULT, 8, False, fixed=True)
    m.store("default_key_method", 0, 8, KEY_METHOD)
    m.store("cloned_group", 24, 8, base["cofactor"])
    m.store("cofactor", 0, 8, base["cofactor_digit"])
    m.store("cofactor", 8, 4, 1)
    m.store("cofactor", 16, 4, 0)
    m.store("cofactor_digit", 0, 8, 1)
    hint = m.unknown("point", 40, 4, 1, "source_z_is_one")
    width, digits = {}, {}
    for i, name in enumerate("xyz"):
        for j, (suffix, size, writable) in enumerate(
            [("src", 24, False), ("dst", 24, True), ("in", 48, False), ("out", 48, True)]
        ):
            k = name + suffix
            base[k] = m.region(k, 0x4000000 + 0x10000 * i + 0x1000 * j, size, writable)
        s = name + "src"
        m.store("point", 16 + 8 * i, 8, base[s])
        n = m.unknown(s, 8, 4, 6 - i, name + "_top")
        unused = m.unknown(s, 0, 8, 0, name + "_unused_zero_pointer")
        m.store(s, 0, 8, m.a.ite(n == 0, unused, base[name + "in"]))
        capacity = m.unknown(s, 12, 4, 6, name + "_capacity")
        flags = m.unknown(s, 20, 4, 1, name + "_flags")
        m.domain.extend(
            [
                m.a.bvule(n, m.a.bv(6, 32)),
                m.a.bvule(n, capacity),
                m.a.bvule(capacity, m.a.bv(0x7FFFFFFF, 32)),
                (flags & 4) == 0,
            ]
        )
        m.store(s, 16, 4, 0)
        width[name] = n
        digits[name] = [m.unknown(name + "in", 8 * j, 8, i + j + 1, f"{name}_w{j}") for j in range(6)]
    hooks, allocations, copies, signature_calls = {}, [], [], []

    def add(label, callback):
        hooks[sym[label][0]] = callback

    def ex_data():
        m.check(m.reg("x0") == 8, m.reg("x1") == base["key"], m.reg("x2") == base["key"] + 64)
        for off in (64, 72):
            m.unknown("key", off, 8, 0, f"new_ex_data_{off}")
        m.ret(0x3C5F68, 1)

    add("CRYPTO_new_ex_data", ex_data)

    def new_group():
        m.check(m.reg("x2") == GROUP_METHOD)
        m.ret(0x3C6884, base["cloned_group"])

    def copy_group():
        m.check(m.reg("x0") == base["cloned_group"], m.reg("x1") == base["group"])
        m.ret(0x3C6894, 1)

    add("ossl_ec_group_new_ex", new_group)
    add("EC_GROUP_copy", copy_group)

    def zalloc():
        k = ["key", "duplicate", "xdst", "ydst", "zdst"][len(allocations)]
        n = m.regions[k].length
        m.check(m.reg("x0") == n)
        for j in range(0, n, 8):
            m.store(k, j, 8, 0)
        returns = {"key": 0x3C5F08, "duplicate": 0x3C66F4}
        m.ret(returns.get(k, 0x3A64FC), base[k])
        allocations.append(k)

    add("CRYPTO_zalloc", zalloc)

    def copy():
        i = len(copies)
        k = "xyz"[i]
        dst, src = k + "dst", k + "src"
        n = width[k]
        m.check(
            m.reg("x0") == base[dst],
            m.reg("x1") == base[src],
            m.load(dst, 0, 8) == 0,
            m.load(dst, 8, 8) == 0,
            m.load(dst, 16, 4) == 0,
            m.load(dst, 20, 4) == 1,
        )
        # The lower BN_copy proof reserves 96 bytes beneath this calling SP.
        offset = m.reg("sp").evaluate() - m.regions["stack"].address
        if offset < 96:
            raise ValueError("no room for the native coordinate-copy frame")
        m.check(m.reg("sp") == base["stack"] + offset)
        # Instantiate the checked coordinate postcondition at this exact call.
        # No bytes past top are required; represent them by an unconstrained word.
        m.store(dst, 0, 8, m.a.ite(n == 0, m.a.bv(0, 64), base[k + "out"]))
        m.store(dst, 8, 4, n)
        m.store(dst, 12, 4, n)
        m.store(dst, 16, 4, m.load(src, 16, 4))
        for j, limb in enumerate(digits[k]):
            poison = m.unknown(k + "out", 8 * j, 8, 0xABB, f"{k}_outside_{j}")
            m.store(k + "out", 8 * j, 8, m.a.ite(m.a.bvult(m.a.bv(j, 32), n), limb, poison))
        m.ret([0x3D3410, 0x3D3420, 0x3D3430][i], base[dst])
        copies.append(k)

    add("BN_copy", copy)

    def new_context():
        m.check(m.reg("x0") == 0)
        m.ret(0x3C5724, base["check_ctx"])

    def quick_check():
        m.check(
            m.reg("x0") == base["key"],
            m.reg("x1") == base["check_ctx"],
            m.load("key", 32, 8) == base["duplicate"],
        )
        m.ret(0x3C5460, 1)

    def free_context():
        m.check(m.reg("x0") == base["check_ctx"])
        m.ret(0x3C57A8, 0)

    add("BN_CTX_new_ex", new_context)
    add("ossl_ec_key_public_check_quick", quick_check)
    add("BN_CTX_free", free_context)

    def signature_input():
        # Successful Rust Result return. Scalar import and signature assembly
        # have independent evidence and frame the live EC key and public point.
        i = len(signature_calls)
        key = ["r", "s", "signature"][i]
        result_offset = [1280, 1280, 1280 + 64 - 24][i]
        m.check(m.reg("x8") == base["stack"] + result_offset)
        m.store("stack", result_offset, 8, 2**64 - 1)
        m.store("stack", result_offset + 8, 8, 0x5500000 + 0x1000 * i)
        m.ret([0x38F6A8, 0x38F6E8, 0x38F724][i], 0)
        signature_calls.append(key)

    add("rust_bn", signature_input)
    add("rust_sig", signature_input)
    m.run(ENTRY, END, hooks)
    if (
        allocations != ["key", "duplicate", "xdst", "ydst", "zdst"]
        or copies != list("xyz")
        or len(signature_calls) != 3
    ):
        raise ValueError("unexpected point or signature allocation sequence")
    m.check(
        m.reg("x23") == base["duplicate"],
        m.reg("x19") == base["key"],
        m.reg("x21") == base["cloned_group"],
        m.load("key", 32, 8) == base["duplicate"],
        m.load("key", 96, 8) == 2,
        m.load("duplicate", 0, 8) == GROUP_METHOD,
        m.load("duplicate", 8, 4) == 715,
        m.load("duplicate", 40, 4) == hint,
    )
    for i, k in enumerate("xyz"):
        n = width[k]
        m.check(
            m.load("duplicate", 16 + 8 * i, 8) == base[k + "dst"],
            m.load(k + "dst", 8, 4) == n,
            m.load(k + "dst", 16, 4) == 0,
            m.load(k + "dst", 12, 4) == n,
            m.load(k + "dst", 0, 8) == m.a.ite(n == 0, m.a.bv(0, 64), base[k + "out"]),
        )

        def value(words, top):
            return m.a.concat(
                [m.a.ite(m.a.bvult(m.a.bv(j, 32), top), words[j], m.a.bv(0, 64)) for j in reversed(range(6))]
            )

        dest_words = [m.load(k + "out", 8 * j, 8) for j in range(6)]
        m.check(value(dest_words, m.load(k + "dst", 8, 4)) == value(digits[k], n))
        for j, limb in enumerate(digits[k]):
            m.check(m.a.lor([m.a.bvule(n, m.a.bv(j, 32)), m.load(k + "out", 8 * j, 8) == limb]))
    return m.finish() | {
        "allocations": allocations,
        "coordinates": copies,
        "start": hex(ENTRY),
        "callback_public_point": hex(END),
    }
