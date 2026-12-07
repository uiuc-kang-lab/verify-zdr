"""Checked AArch64 memory effects on the ordinary stack PTE walk and clear."""

from binding import Calls
from image import require
from triton import EXCEPTION, Instruction, MemoryAccess

U64 = (1 << 64) - 1
PHYS = 0x0000FFFFFFFFF000
LINEAR = 0xFFFFFFC000000000
VMEMMAP = 0xFFFFFFBF00000000
STACK = 0x8100000
VA = 0x234567000


class PageCPU(Calls):
    def __init__(self, img, solver):
        super().__init__({})
        self.img = img
        self.t.setSolver(solver)
        for i in range(31):
            self.t.symbolizeRegister(getattr(self.t.registers, f"x{i}"), f"entry_x{i}")
        self.stack = self.reg("sp", STACK, True)
        self.addr = {}
        self.ready = set()
        self.facts = []
        self.fact_sites = []
        self.stores = []

    def word(self, name, value, bits=64):
        var = self.t.newSymbolicVariable(bits, name)
        term = self.a.variable(var)
        self.t.setConcreteVariableValue(var, value)
        return term

    def base(self, name, value):
        v = self.word(name, value)
        self.domain.append(v != 0)
        return v

    def unsigned(self, term, low, high):
        self.domain.extend(
            [
                self.a.bvuge(term, self.a.bv(low, term.getBitvectorSize())),
                self.a.bvule(term, self.a.bv(high, term.getBitvectorSize())),
            ]
        )

    def term(self, value):
        return self.a.bv(value, 64) if isinstance(value, int) else value

    def region(self, p, n):
        term = self.term(p)
        a = term.evaluate()
        for i in range(n):
            self.addr[a + i] = term + i
        return a

    def seed(self, p, n, value):
        a = self.region(p, n)
        self.ready.update(range(a, a + n))
        if isinstance(value, int):
            return self.mem(a, n, value)
        self.mem(a, n, value.evaluate())
        self.t.assignSymbolicExpressionToMemory(
            self.t.newSymbolicExpression(value), MemoryAccess(a, n)
        )
        return value

    def at(self, p, n):
        return self.t.getMemoryAst(MemoryAccess(self.term(p).evaluate(), n))

    def step(self, pc):
        op = self.img.at(pc)
        self.steps += 1
        self.visited.append(pc)
        if op.mnemonic == "prfm":
            require(op.op_str.startswith("pstl1strm, ["), "unexpected prefetch")
            self.start(pc + 4)
            return
        ins = Instruction(pc, bytes(op.bytes))
        require(self.t.processing(ins) == EXCEPTION.NO_FAULT, f"unsupported {pc:#x}")
        for write, access in [
            (False, ins.getLoadAccess()),
            (True, ins.getStoreAccess()),
        ]:
            for cell, _ in access:
                a, n = cell.getAddress(), cell.getSize()
                if STACK - 4096 <= a and a + n <= STACK + 0x200:
                    expect = self.stack + (a - STACK)
                else:
                    require(
                        all(a + i in self.addr for i in range(n)),
                        f"unexpected object {pc:#x}/{a:#x}/{n}",
                    )
                    expect = self.addr[a]
                self.facts.append(cell.getLeaAst() == expect)
                self.fact_sites.append((pc, a, n))
                if write:
                    self.stores.append((pc, a, n))
                    self.ready.update(range(a, a + n))
                else:
                    require(
                        all(i in self.ready for i in range(a, a + n)),
                        f"undefined input {pc:#x}/{a:#x}/{n}",
                    )

    def to(self, stop):
        while (pc := self.t.getConcreteRegisterValue(self.t.registers.pc)) != stop:
            require(
                self.steps < 520 and pc < len(self.img.data),
                f"missing kernel cut {stop:#x}/{pc:#x}",
            )
            self.step(pc)
            if self.reg("pc").isSymbolized():
                self.check(
                    self.reg("pc")
                    == self.t.getConcreteRegisterValue(self.t.registers.pc)
                )

    def retry(self, store, load, status, asm):
        self.to(store)
        self.img.block(store, asm + "\n" + f"cbnz w{status}, #{load:#x}")
        before = len(self.stores)
        kept = [
            (r, self.reg(r))
            for r in [*(f"x{i}" for i in range(31) if i != status), "sp"]
        ]
        self.put(f"x{status}", 1)
        self.start(store + 4)
        self.to(store)
        require(before == len(self.stores), "failed exclusive retry wrote to memory")
        self.check(*(self.reg(r) == v for r, v in kept))

    def call(self, site, name, args, enter=False):
        self.to(site)
        self.step(site)
        self.check(
            self.reg("pc") == self.img.symbol(name),
            self.reg("x30") == site + 4,
            *(self.reg(f"x{i}") == v for i, v in enumerate(args)),
        )
        if not enter:
            self.skip(site + 4, 0)
            self.t.symbolizeRegister(self.t.registers.x0, "callee_result_" + name)

    def finish(self):
        try:
            self.check(*self.facts)
        except ValueError:
            for address, fact in zip(self.fact_sites, self.facts, strict=True):
                try:
                    self.check(fact)
                except ValueError as error:
                    raise ValueError(
                        f"address correspondence failed at {address}"
                    ) from error
            raise


def indices(k, va):
    return tuple(k.a.zx(55, k.a.extract(n + 8, n, va)) for n in (30, 21, 12))


def normal_walk(img, solver, cross_gigabyte):
    k = PageCPU(img, solver)
    va = k.word("aligned_user_va", VA)
    end = k.word(
        "vma_end",
        ((VA >> 30) + 1) * (1 << 30) + 0x1000 if cross_gigabyte else VA + 0x2000,
    )
    g = k.base("gather", 0x1000000)
    v = k.base("vma", 0x2000000)
    m = k.base("saved_mm", 0x3000000)
    root = k.base("pgd", 0x4000000)
    ms = k.word("memstart_addr", 0x40000000)
    d1 = k.word("upper_table_descriptor", 0x54000003)
    d2 = k.word("middle_table_descriptor", 0x56000003)
    i, j, h = indices(k, va)
    k.domain += [
        (va & 0xFFF) == 0,
        (end & 0xFFF) == 0,
        k.a.bvult(va, end),
        k.a.bvule(end, k.a.bv(1 << 39, 64)),
        (ms & 0xFFF) == 0,
    ]
    k.unsigned(ms, 0, 1 << 47)
    for d in (d1, d2):
        k.domain += [
            (d & 3) == 3,
            k.a.bvuge(d & PHYS, ms),
            k.a.bvult((d & PHYS) - ms, k.a.bv(1 << 38, 64)),
        ]
    upper = (va + (1 << 30)) & ~((1 << 30) - 1)
    k.domain.append(k.a.bvult(upper, end) if cross_gigabyte else k.a.bvuge(upper, end))
    middle = (va + (1 << 21)) & ~((1 << 21) - 1)
    pmd = LINEAR + ((d1 & PHYS) - ms) + 8 * j
    pte = LINEAR + ((d2 & PHYS) - ms) + 8 * h
    pt_page = VMEMMAP + (k.a.bvlshr((d2 & PHYS) - ms, k.a.bv(12, 64)) * 64)
    k.seed(0x896D90, 8, k.word("stack_canary", 0x9853))
    k.seed(0x897200, 8, ms)
    k.seed(v + 0x40, 8, m)
    k.seed(g, 8, m)
    k.seed(m + 0x40, 8, root)
    k.seed(root + 8 * i, 8, d1)
    k.seed(pmd, 8, d2)
    k.seed(pt_page + 0x30, 4, 0)
    for n, val in enumerate((g, v, va, end, 0)):
        k.put(f"x{n}", val)
    k.start(img.symbol("unmap_page_range"))
    k.retry(0x143AC0, 0x143AB4, 5, "stxr w5, w3, [x0]")
    k.to(0x143B30)
    k.check(
        k.reg("x27") == pte,
        k.reg("x25") == va,
        k.reg("x20") == g,
        k.reg("x22") == k.reg("x29") + 0xC8,
        k.reg("x23") == ((1 << 58) | 1),
        k.reg("sp") == k.reg("x29"),
        k.reg("x24") == 0,
        k.at(k.reg("x29") + 0xB0, 8) == v,
        k.at(k.reg("x29") + 0x90, 8) == m,
        k.at(pt_page + 0x30, 4) == 1,
        k.reg("x19") == k.a.ite(k.a.bvule(end, middle), end, middle),
    )
    k.finish()
    return k.steps


def cursor(k, more):
    g = k.base("gather", 0x1000000)
    v = k.base("vma", 0x2000000)
    va = k.word("current_va", VA)
    va_end = k.word("segment_end", VA + (8192 if more else 4096))
    table = k.base("linear_pte_table", 0xFFFFFFC010000000)
    k.domain += [
        (va & 4095) == 0,
        k.a.bvult(va, k.a.bv(1 << 39, 64)),
        (table & 4095) == 0,
        k.a.bvule(table, k.a.bv(U64 - 4095, 64)),
        (va_end & 4095) == 0,
        k.a.bvule(va_end, (va + (1 << 21)) & ~((1 << 21) - 1)),
        k.a.bvugt(va_end, va + 4096) if more else va_end == va + 4096,
    ]
    _, _, idx = indices(k, va)
    pte = table + 8 * idx
    for name, term in (
        ("x19", va_end),
        ("x20", g),
        ("x22", k.stack + 0xC8),
        ("x23", (1 << 58) | 1),
        ("x24", 0),
        ("x25", va),
        ("x27", pte),
        ("x29", k.stack),
    ):
        k.put(name, term)
    k.seed(k.stack + 0xB0, 8, v)
    return g, v, va, pte, table


def present_clear(img, solver, more):
    k = PageCPU(img, solver)
    # No use of the loop bound or following VMA/page metadata before this cut.
    g, v, va, pte, _ = cursor(k, more)
    k.put("sp", k.stack)
    old = k.word("resident_user_entry", 0x58000743)
    ms = k.word("physical_base", 0x40000000)
    high = k.word("highest_memmap_pfn", 0xA0000)
    pfn = k.a.bvlshr(old & PHYS, k.a.bv(12, 64))
    k.domain += [
        (old & 0x43) == 0x43,
        (old & (1 << 56)) == 0,
        (ms & 4095) == 0,
        k.a.bvuge(old & PHYS, ms),
        k.a.bvult((old & PHYS) - ms, k.a.bv(1 << 38, 64)),
        k.a.bvule(pfn, high),
    ]
    k.unsigned(ms, 0, (1 << 47) - 4096)
    page = VMEMMAP + 64 * (pfn - k.a.bvlshr(ms, k.a.bv(12, 64)))
    k.seed(0x897200, 8, ms)
    k.seed(0x97D790, 8, high)
    k.seed(pte, 8, old)
    low = k.seed(g + 0x10, 8, k.word("old_gather_start", U64))
    end = k.seed(g + 0x18, 8, k.word("old_gather_end", U64))
    k.start(0x143B30)
    k.call(0x143C54, "_vm_normal_page", [v, va, old, 1], enter=True)
    k.to(0x143C58)
    k.check(k.reg("x0") == page)
    k.retry(0x143C74, 0x143C70, 1, "stxr w1, x0, [x27]")
    k.to(0x143C7C)
    k.check(k.at(pte, 8) == 0, k.reg("x2") == old, k.reg("x28") == page)
    require(
        [n for pc, addr, n in k.stores if addr == pte.evaluate()] == [8],
        "unexpected leaf PTE store count or width",
    )
    k.to(0x143C98)
    k.check(
        k.at(k.stack + 0xB8, 8) == old,
        k.at(g + 0x10, 8) == k.a.ite(k.a.bvule(low, va), low, va),
        k.at(g + 0x18, 8) == k.a.ite(k.a.bvuge(end, va + 4096), end, va + 4096),
        k.reg("x25") == va,
        k.reg("x21") == va + 4096,
        k.reg("x26") == va + 4096,
        k.reg("x27") == pte,
        k.reg("x20") == g,
    )
    k.finish()
    return k.steps


def advance(img, solver, resident, more):
    k = PageCPU(img, solver)
    g, _, va, pte, table = cursor(k, more)
    k.seed(pte, 8, 0)
    if resident:
        # Exact clear's postcondition; this adjacent proof adds the ordinary
        # anonymous noncompound-page and available gather-batch premises.
        page = k.base("normal_page", 0xFFFFFFF010000000)
        batch = k.base("active_batch", 0x3000000)
        k.put("x28", page)
        k.put("x21", va + 4096)
        k.put("x26", va + 4096)
        k.seed(page + 0x20, 8, 0)
        anon = k.seed(page + 8, 8, k.word("anonymous_mapping", 1))
        k.domain.append((anon & 1) == 1)
        flags = k.seed(page, 8, k.word("page_flags", 0))
        k.domain.append((flags & (1 << 15)) == 0)
        rmap = k.seed(page + 0x18, 4, k.word("mapcount_after_rmap", 0xFFFFFFFF, 32))
        k.domain.append(k.a.bvult(rmap + 1, k.a.bv(1 << 31, 32)))
        rss = k.seed(k.stack + 0xC8 + 4, 4, k.word("local_rss_count", 0, 32))
        k.seed(g + 0x28, 8, batch)
        n = k.seed(batch + 8, 4, k.word("batch_count", 1, 32))
        cap = k.seed(batch + 12, 4, k.word("batch_capacity", 8, 32))
        k.domain += [
            k.a.bvule(cap, k.a.bv(512, 32)),
            k.a.bvult(n, k.a.bv(512, 32)),
            k.a.bvult(n + 1, cap),
        ]
        entry = batch + 0x10 + 8 * k.a.zx(32, n)
        k.region(entry, 8)
        k.start(0x143C98)
        k.call(0x143D44, "page_remove_rmap", [page, 0])
        k.check(k.at(k.stack + 0xC8 + 4, 4) == rss - 1)
    else:
        k.start(0x143B30)
    k.to(0x143B30 if more and resident else (0x143B50 if not more else 0x143B38))
    if more and not resident:
        k.to(0x143B30)
    k.check(
        k.reg("x27") == pte + 8,
        k.reg("x25") == va + 4096,
        k.reg("x22") == k.stack + 0xC8,
        k.reg("x23") == ((1 << 58) | 1),
        k.reg("x24") == 0,
        k.reg("x20") == g,
        k.reg("x29") == k.stack,
        k.reg("sp") == k.stack,
    )
    if more:
        k.check(k.reg("x27") == table + indices(k, va + 4096)[2] * 8)
    if resident:
        k.check(k.at(entry, 8) == page, k.at(batch + 8, 4) == n + 1, k.at(pte, 8) == 0)
    k.finish()
    return k.steps


def full_mm_tlb(img, solver, end_nonzero):
    k = PageCPU(img, solver)
    g = k.base("worker_full_mm_gather", 0x1000000)
    flags = k.seed(g + 0x20, 1, k.word("gather_flags", 1, 8))
    k.domain.append((flags & 1) == 1)
    end = k.seed(g + 0x18, 8, k.word("gather_end", U64 if end_nonzero else 0))
    k.domain.append(end != 0 if end_nonzero else end == 0)
    k.seed(g + 0x10, 8, k.word("gather_start", VA))
    k.put("x20", g)
    k.start(0x143B94)
    k.to(0x143C00)
    require(k.visited == [0x143B94, 0x143B98], "changed full-mm range-return branch")
    k.put("x0", g)
    k.put("x30", 0x817000)
    k.start(img.symbol("tlb_flush_mmu_tlbonly"))
    k.to(0x817000)
    require(
        not any(img.at(p).mnemonic == "tlbi" for p in k.visited),
        "unexpected TLBI on full-mm helper arm",
    )
    if end_nonzero:
        k.check(k.at(g + 0x10, 8) == U64, k.at(g + 0x18, 8) == U64)
    k.finish()
    return {
        "steps": k.steps,
        "tlbi_instructions": sum(img.at(p).mnemonic == "tlbi" for p in k.visited),
    }


def retired_page_geometry(img, solver, interval):
    k = PageCPU(img, solver)
    user_sp = k.word("earlier_session_sp", VA + 8192)
    address = k.word("any_retired_byte", VA + 80)
    low = k.word("vm_start", VA - 4096)
    high = k.word("vm_end", VA + 8192)
    a, b = interval
    k.domain += [
        (low & 4095) == 0,
        (high & 4095) == 0,
        k.a.bvult(low, high),
        k.a.bvule(high, k.a.bv(1 << 39, 64)),
        k.a.bvuge(user_sp, k.a.bv(-a, 64)),
        k.a.bvule(low, user_sp + a),
        k.a.bvule(user_sp + b, high),
        k.a.bvule(user_sp + a, address),
        k.a.bvult(address, user_sp + b),
    ]
    page = address & ~4095
    begin = (user_sp + a) & ~4095
    last = (user_sp + b - 1) & ~4095
    k.check(
        k.a.bvule(low, page),
        k.a.bvule(page + 4096, high),
        k.a.bvule(page, address),
        k.a.bvult(address, page + 4096),
        k.a.lor([last - begin == 4096, last - begin == 8192]),
    )
    return {
        "retired_extent_bytes": b - a,
        "possible_pages_intersected": [2, 3],
        "all_bytes_project_to_pages_in_the_qualified_vma": True,
    }
