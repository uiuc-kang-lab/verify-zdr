"""Finite CPU-mask iteration and generation-rollover effects of the selected kernel."""

from switching import SwitchCPU, BITS, GEN, MAP, ACTIVE, OFFSETS, PENDING
from image import require
from page import U64

POSSIBLE = 0x97D260
LIMIT = 0x97D384


def mask_scan(img, solver, region, hit):
    # Start is previous CPU + 1, including previous=-1 and the final bit 127.
    k = SwitchCPU(img, solver)
    sample = [12, 77, 128][region]
    start = k.word("start", sample)
    k.unsigned(start, [0, 64, 128][region], [63, 127, 128][region])
    m0 = k.seed(
        k.static(POSSIBLE),
        8,
        k.word("first_possible_mask", 1 << 27 if hit == 0 and region == 0 else 0),
    )
    m1 = k.seed(
        k.static(POSSIBLE) + 8,
        8,
        k.word(
            "second_possible_mask",
            1 << 29 if hit == 1 or (hit == 0 and region == 1) else 0,
        ),
    )
    if region < 2:
        first = m0 if region == 0 else m1
        candidates = first & k.a.bvshl(k.a.bv(U64, 64), start & 63)
        k.domain.append(candidates != 0 if hit == 0 else candidates == 0)
        if region == 0 and hit != 0:
            k.domain.append(m1 != 0 if hit == 1 else m1 == 0)
    k.put("x0", start - 1)
    k.put("x1", k.static(POSSIBLE))
    k.put("x30", 0x810000)
    k.start(img.symbol("cpumask_next"))
    k.to(0x810000)
    got = k.reg("x0")
    test = k.word("any_cpu", 36)
    k.unsigned(test, 0, 127)

    def bit(cpu):
        word = k.a.ite(k.a.bvult(cpu, k.a.bv(64, 64)), m0, m1)
        return k.a.bvlshr(word, cpu & 63) & 1

    k.check(
        k.a.bvuge(got, start),
        k.a.bvule(got, k.a.bv(128, 64)),
        k.a.lor([got == 128, bit(got) == 1]),
        k.a.lor([k.a.bvult(test, start), k.a.bvuge(test, got), bit(test) == 0]),
    )
    k.finish()
    return {"start_region": region, "hit": hit, "steps": k.steps}


def begin(img, solver, bits):
    k = SwitchCPU(img, solver)
    generation = k.word("previous_generation", 1 << bits)
    amount = 1 << bits
    k.domain.extend(
        [
            (generation & (amount - 1)) == 0,
            k.a.bvule(generation, k.a.bv(U64 - amount, 64)),
        ]
    )
    data = k.base("asid_map", 0x1500000)
    k.seed(k.static(GEN), 8, generation)
    k.seed(k.static(MAP), 8, data)
    k.seed(k.static(BITS), 4, bits)
    k.put("x27", k.static(0xA18000))
    k.put("x0", amount // 2)  # Exhausted result of the checked allocation scan.
    k.put("x23", 1)
    k.put("x19", k.static(0x95B000))
    k.put("x21", k.static(0x97A000))
    k.put("x29", k.stack)
    k.start(0x1C478)
    k.to(0x1C620)
    k.check(
        k.reg("x0") == k.static(BITS),
        k.reg("x2") == amount // 2,
        k.reg("x23") == amount,
    )
    k.retry(0x1C634, 0x1C62C, 1, "stxr w1, x3, [x4]")
    k.call(0x1C648, "__bitmap_clear", [data, 0, amount // 2])
    k.to(0x1C718)
    k.check(
        k.at(k.static(GEN), 8) == generation + amount,
        k.at(k.stack + 0x70, 8) == generation + amount,
        k.a.extract(31, 0, k.reg("x0")) == 0xFFFFFFFF,
        k.reg("x1") == k.static(POSSIBLE),
        k.reg("x20") == k.static(ACTIVE) + 8,
        k.reg("x26") == k.static(OFFSETS),
        k.reg("x23") == k.static(LIMIT),
        k.at(k.stack + 0x78, 8) == k.static(ACTIVE),
    )
    k.finish()
    return k.steps


def one_cpu(img, solver, bits, nonzero, more):
    k = SwitchCPU(img, solver)
    cpu = k.word("enumerated_cpu", 72)
    k.unsigned(cpu, 0, 127)
    offset = k.base("its_percpu_offset", 0x1900000)
    bitmap = k.base("live_asid_map", 0x1500000)
    prior = k.word("old_active", 0x68 if nonzero else 0)
    fallback = k.word("old_reservation", 0x82)
    reserved = prior if nonzero else fallback
    k.domain.append(prior != 0 if nonzero else prior == 0)
    k.put("x0", cpu)
    k.put("x20", k.static(ACTIVE) + 8)
    k.put("x23", k.static(LIMIT))
    k.put("x26", k.static(OFFSETS))
    k.put("x27", k.static(0xA18000))
    k.put("x29", k.stack)
    k.seed(k.stack + 0x78, 8, k.static(ACTIVE))
    k.seed(k.stack + 0x80, 8, k.static(POSSIBLE))
    k.seed(k.static(OFFSETS) + 8 * cpu, 8, offset)
    k.seed(k.static(ACTIVE) + offset, 8, prior)
    k.seed(k.static(ACTIVE) + offset + 8, 8, fallback)
    k.seed(k.static(BITS), 4, bits)
    k.seed(k.static(MAP), 8, bitmap)
    index = k.a.bvlshr(reserved & ((1 << bits) - 1), k.a.bv(1, 64))
    bitmap_word = bitmap + 8 * k.a.bvlshr(index, k.a.bv(6, 64))
    old = k.seed(bitmap_word, 8, k.word("previous_reserved_word", 0x22))
    bit = k.a.bvshl(k.a.bv(1, 64), index & 63)
    k.start(0x1C678)
    k.retry(0x1C694, 0x1C690, 10, "stxr w10, x8, [x1]")
    k.call(0x1C718, "cpumask_next", [cpu, k.static(POSSIBLE)])
    k.check(
        k.at(k.static(ACTIVE) + offset, 8) == 0,
        k.at(k.static(ACTIVE) + offset + 8, 8) == reserved,
        k.at(bitmap_word, 8) == old | bit,
        k.reg("x20") == k.static(ACTIVE) + 8,
        k.reg("x26") == k.static(OFFSETS),
    )
    nxt = k.word("iterator_result", 80 if more else 128)
    k.unsigned(nxt, 0, 128)
    nr = k.word("nr_cpu_ids", 128, 32)
    k.unsigned(nr, 1, 128)
    nr64 = k.a.zx(32, nr)
    k.domain.extend(
        [
            k.a.bvult(cpu, nr64),
            k.a.bvugt(nxt, cpu),
            k.a.bvult(nxt, nr64) if more else k.a.bvuge(nxt, nr64),
        ]
    )
    k.put("x0", nxt)
    k.seed(k.static(LIMIT), 4, nr)
    k.to(0x1C678 if more else 0x1C728)
    k.finish()
    return k.steps


def finish(img, solver, bits):
    k = SwitchCPU(img, solver)
    data = k.base("asid_map", 0x1400000)
    k.seed(k.static(BITS), 4, bits)
    k.seed(k.static(MAP), 8, data)
    k.region(k.static(PENDING), 16)
    k.put("x27", k.static(0xA18000))
    k.start(0x1C728)
    k.call(0x1C74C, "find_next_zero_bit", [data, (1 << bits) // 2, 1], enter=True)
    k.check(k.at(k.static(PENDING), 8) == U64, k.at(k.static(PENDING) + 8, 8) == U64)
    k.finish()
    return k.steps
