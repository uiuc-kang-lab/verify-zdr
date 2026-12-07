"""Selected CPU's ordinary scheduler, pending-mask, local invalidate and hardware register writes."""

from page import PageCPU, U64
from image import require

BITS = 0xA18668
GEN = BITS + 8
MAP = BITS + 16
LOCK = BITS + 24
PENDING = BITS + 32
OFFSETS = 0x97AE38
ACTIVE = 0x95B938
FEATURES = 0xA134F8
PERCPU_NUMBER = 0x95A018


class SwitchCPU(PageCPU):
    def __init__(self, img, solver):
        super().__init__(img, solver)
        self.slide = self.word("runtime_image_base", img.base)
        self.domain.append((self.slide & 4095) == 0)
        self.system = {}
        self.events = []

    def static(self, offset):
        return self.slide + offset

    def step(self, pc):
        op = self.img.at(pc)
        if op.mnemonic == "adrp":
            reg, address = op.op_str.split(", ")
            self.put(reg, self.static(int(address[1:], 16)))
        elif op.mnemonic == "mrs":
            reg, special = op.op_str.split(", ")
            require(special in self.system, "unclassified system register")
            self.put(reg, self.system[special])
        elif op.mnemonic == "negs":
            dst, src = op.op_str.split(", ")
            require(
                dst.startswith("w") and src.startswith("w"), "unexpected NEGS width"
            )
            src = self.reg(src)
            result = -src
            self.put("x" + dst[1:], self.a.zx(32, result))
            self.put("n", self.a.extract(31, 31, result))
            for name, test in (
                ("z", result == 0),
                ("c", src == 0),
                ("v", src == 0x80000000),
            ):
                self.put(name, self.a.ite(test, self.a.bv(1, 1), self.a.bv(0, 1)))
        elif op.mnemonic == "asr" and op.op_str.split(", ")[-1] == "#6":
            dst, src, _ = op.op_str.split(", ")
            require(dst.startswith("w") and src.startswith("w"), "unexpected ASR width")
            self.put(
                "x" + dst[1:],
                self.a.zx(32, self.a.bvashr(self.reg(src), self.a.bv(6, 32))),
            )
        elif op.mnemonic == "msr":
            special, reg = op.op_str.split(", ")
            require(
                special in ("daifset", "daif", "ttbr0_el1", "ttbr1_el1"),
                "unclassified system effect",
            )
            if special == "daifset":
                require(reg == "#2", "unexpected IRQ mask")
                self.system["daif"] = self.system["daif"] | 128
            else:
                self.system[special] = self.reg(reg)
            self.events.append((pc, op.mnemonic + " " + special))
        elif op.mnemonic in ("tlbi", "dmb", "dsb", "isb"):
            self.events.append((pc, (op.mnemonic + " " + op.op_str).strip()))
        else:
            return super().step(pc)
        self.steps += 1
        self.visited.append(pc)
        self.start(pc + 4)


def cpu_slot(k, upper):
    c = k.word("cpu_number", 77 if upper else 7)
    k.unsigned(c, 64 if upper else 0, 127 if upper else 63)
    offset = k.base("per_cpu_offset", 0x1900000)
    k.seed(k.static(OFFSETS) + 8 * c, 8, offset)
    idx = k.a.bvlshr(c, k.a.bv(6, 64))
    mask = k.a.bvshl(k.a.bv(1, 64), c & 63)
    return c, offset, k.static(PENDING) + 8 * idx, mask


def switch(img, solver, bits, upper, direct, mode):
    """modes: rollover/slow from zero active, or current generation with live active token."""
    k = SwitchCPU(img, solver)
    c, offset, word, mask = cpu_slot(k, upper)
    prev = k.base("departing_worker_task", 0x1200000)
    after = k.base("incoming_user_task", 0x1300000)
    old_mm = k.base("departing_active_mm", 0x1400000)
    mm = k.base("incoming_user_mm", 0x1500000)
    k.domain.extend([mm != old_mm, mm != k.static(0x99EC78)])
    k.seed(after + 0x3C0, 8, mm)
    k.region(after + 0x40, 4)
    k.seed(prev + 0x3C8, 8, old_mm)
    k.seed(prev + 0x3C0, 8, 0)
    k.system["tpidr_el1"] = offset
    k.seed(k.static(PERCPU_NUMBER) + offset, 4, k.a.extract(31, 0, c))
    k.system["daif"] = k.word("saved_daif", 0x80)
    old_ttbr1 = k.word("old_ttbr1", 0x2345000040000000)
    k.system["ttbr1_el1"] = old_ttbr1
    gen = k.word("generation", 1 << bits)
    k.domain.extend([(gen & ((1 << bits) - 1)) == 0, gen != 0])
    tag = k.word("incoming_numeric_tag", 0x16)
    k.unsigned(tag, 1, (1 << bits) - 1)
    context = gen | tag
    fresh = mode == "fresh"
    if fresh:
        index = k.word("free_allocation_index", 19)
        k.unsigned(index, 1, (1 << (bits - 1)) - 1)
        tag = index * 2
        context = gen | tag
        bitmap = k.base("live_allocation_map", 0x2100000)
        addr = bitmap + 8 * k.a.bvlshr(index, k.a.bv(6, 64))
        selected = k.a.bvshl(k.a.bv(1, 64), index & 63)
        occupied = k.seed(addr, 8, k.word("selected_bitmap_word", 0x100))
        k.domain.append((occupied & selected) == 0)
        k.seed(k.static(MAP), 8, bitmap)
        k.seed(k.static(0x98C708), 4, k.a.extract(31, 0, index))
    k.seed(mm + 0x2E0, 8, 0 if fresh else context)
    k.seed(k.static(GEN), 8, gen)
    k.seed(k.static(BITS), 4, bits)
    k.seed(k.static(LOCK), 4, 0)
    previous = k.word("prior_active", 7 if mode == "fast" else 0)
    k.domain.append(previous != 0 if mode == "fast" else previous == 0)
    k.seed(k.static(ACTIVE) + offset, 8, previous)
    flags = k.word(
        "pending_mask_word", mask.evaluate() if mode in ("rollover", "fresh") else 0
    )
    if mode != "fast":
        k.domain.append(
            (flags & mask) != 0
            if mode in ("rollover", "fresh")
            else (flags & mask) == 0
        )
    k.seed(word, 8, flags)
    other_address = k.static(PENDING) + 8 * (1 - int(upper))
    other = k.seed(other_address, 8, k.word("foreign_pending_word", 0x8088))
    features = k.seed(k.static(FEATURES), 8, k.word("cpu_capabilities", 0))
    k.domain.append((features & (1 << 24)) == 0)
    kimage = k.word("kernel_image_virtual_offset", 0xFFFFFF8000000000)
    physical = k.word("memstart_addr", 0x40000000)
    k.seed(k.static(0x897210), 8, kimage)
    k.seed(k.static(0x897200), 8, physical)
    pgd = k.word("incoming_pgd", 0xFFFFFFC008000000 if direct else 0xFFFFFF800C000000)
    k.domain.extend(
        [
            (pgd & 4095) == 0,
            pgd != k.static(0xCCA000),
            (pgd & (1 << 38)) != 0 if direct else (pgd & (1 << 38)) == 0,
        ]
    )
    k.seed(mm + 0x40, 8, pgd)
    queue = k.base("current_runqueue", 0x1600000)
    k.put("x19", queue)
    k.region(queue + 0x900, 8)
    k.seed(queue + 0x908, 4, k.word("runqueue_flags", 3, 32))
    k.put("x20", after)
    k.put("x22", prev)
    k.put("x24", k.static(0x95A000))
    k.start(0x7173CC)
    k.call(0x717404, "check_and_switch_context", [mm, c], enter=True)
    if not fresh:
        k.retry(0x1C400, 0x1C3FC, 7, "stxr w7, x1, [x0]")
    if mode != "fast":
        k.retry(0x1C2A8, 0x1C29C, 7, "stxr w7, w6, [x3]")
        if fresh:
            k.call(
                0x1C474,
                "find_next_zero_bit",
                [bitmap, 1 << (bits - 1), index],
                enter=True,
            )
            k.to(0x1C478)
            k.check(k.reg("x0") == index)
            k.to(0x1C2D0)
            other_index = k.word("previously_reserved_index", 8)
            k.unsigned(other_index, 0, (1 << (bits - 1)) - 1)
            reserved_bit = k.a.bvshl(k.a.bv(1, 64), other_index & 63)
            sameword = k.a.bvlshr(other_index, k.a.bv(6, 64)) == k.a.bvlshr(
                index, k.a.bv(6, 64)
            )
            k.check(
                k.at(addr, 8) == occupied | selected,
                k.at(mm + 0x2E0, 8) == context,
                k.a.lor(
                    [
                        k.a.land([sameword, (occupied & reserved_bit) == 0]),
                        k.a.land(
                            [
                                other_index * 2 != tag,
                                (other_index * 2 + 1) != tag,
                                other_index * 2 != (tag + 1),
                                (other_index * 2 + 1) != (tag + 1),
                            ]
                        ),
                    ]
                ),
            )
        k.call(0x1C2DC, "test_and_clear_bit", [c, k.static(PENDING)], enter=True)
        k.retry(0x6FAEDC, 0x6FAED0, 5, "stlxr w5, x2, [x1]")
        k.to(0x1C2E0)
        k.check(
            k.reg("x0") == int(mode in ("rollover", "fresh")),
            k.at(word, 8) == flags & ~mask,
        )
    target = (pgd & ((1 << 38) - 1)) + physical if direct else pgd - kimage
    k.call(0x1C428 if direct else 0x1C370, "cpu_do_switch_mm", [target, mm], enter=True)
    k.to(0x1C7FC)
    k.check(
        k.system["ttbr0_el1"] == k.static(0xA12000) - kimage,
        k.system["ttbr1_el1"] == ((old_ttbr1 & ((1 << 48) - 1)) | (context << 48)),
    )
    k.to(0x717408)
    k.check(
        k.system["ttbr0_el1"] == target,
        k.at(k.static(ACTIVE) + offset, 8) == context,
        k.at(other_address, 8) == other,
        k.at(word, 8) == (flags if mode == "fast" else flags & ~mask),
    )
    invalidation = [
        (0x1C2E4, "dsb nshst"),
        (0x1C2E8, "tlbi vmalle1"),
        (0x1C2F4, "dsb nsh"),
        (0x1C2F8, "isb"),
    ]
    regs = [
        (0x1C358, "msr ttbr0_el1"),
        (0x1C35C, "isb"),
        (0x1C7F4, "msr ttbr1_el1"),
        (0x1C7F8, "isb"),
        (0x1C7FC, "msr ttbr0_el1"),
        (0x1C800, "isb"),
    ]
    relevant = [
        (p, n) for p, n in k.events if n not in ("msr daif", "msr daifset", "dmb ish")
    ]
    require(
        relevant == (invalidation if mode in ("rollover", "fresh") else []) + regs,
        "wrong local invalidate/register order",
    )
    k.call(0x717424, "__switch_to", [prev, after], enter=True)
    k.check(k.at(prev + 0x3C8, 8) == 0, k.at(queue + 0x900, 8) == old_mm)
    k.finish()
    return {
        "mode": mode,
        "asid_bits": bits,
        "upper_pending_word": upper,
        "linear_pgd": direct,
        "steps": k.steps,
        "local_vmalle1": sum(n == "tlbi vmalle1" for _, n in relevant),
    }
