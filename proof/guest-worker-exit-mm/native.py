"""Local AArch64 transfer proof on the reached current-task and ordinary VMA path."""

from binding import Calls
from triton import EXCEPTION, Instruction, MemoryAccess
from image import require

MASK = (1 << 64) - 1
TASK, MM, LIST, NEXT = 0x1000000, 0x2000000, 0x3000000, 0x4000000
STACK = 0x5000000
RETURN = 0x6000000


class Engine(Calls):
    def __init__(self, img, solver):
        super().__init__({})
        self.img = img
        self.t.setSolver(solver)
        for name in [*(f"x{i}" for i in range(31)), "n", "z", "c", "v"]:
            self.t.symbolizeRegister(getattr(self.t.registers, name), "entry_" + name)
        self.bases = {}
        for i, (base, label) in enumerate(
            ((TASK, "task"), (MM, "mm"), (LIST, "vma"), (NEXT, "next"))
        ):
            term = self.reg("x" + str(9 + i), base, True)
            self.bases[base] = term
            self.domain.append(term != 0)
        self.bases[STACK] = self.reg("sp", STACK, True)
        self.reg("x30", RETURN)
        self.initialized = set()
        self.facts = []
        self.external = []
        self.stores = []

    def seed(self, address, size, value, label=None):
        self.initialized.update(range(address, address + size))
        if isinstance(value, int):
            return self.mem(address, size, value, label)
        self.mem(address, size, value.evaluate())
        mem = MemoryAccess(address, size)
        self.t.assignSymbolicExpressionToMemory(
            self.t.newSymbolicExpression(value), mem
        )
        return self.t.getMemoryAst(mem)

    def at(self, address, size):
        return self.t.getMemoryAst(MemoryAccess(address, size))

    def step(self, pc):
        op = self.img.at(pc)
        if op.mnemonic == "mrs" and op.op_str.endswith(", sp_el0"):
            self.put(op.op_str.split(",")[0], self.bases[TASK])
        elif (op.mnemonic, op.op_str) == ("mrs", "x25, esr_el1"):
            self.put("x25", self.esr)
        elif (op.mnemonic, op.op_str) in (
            ("csdb", ""),
            ("msr", "daifclr, #0xa"),
            ("dmb", "ish"),
            ("prfm", "pstl1strm, [x2]"),
            ("prfm", "pstl1strm, [x4]"),
            ("prfm", "pstl1strm, [x0]"),
            ("prfm", "pstl1strm, [x3]"),
        ):
            pass  # No architectural integer-register or data-byte effect.
        else:
            ins = Instruction(pc, bytes(op.bytes))
            require(
                self.t.processing(ins) == EXCEPTION.NO_FAULT,
                f"unsupported instruction {pc:#x}",
            )
            for writing, accesses in (
                (False, ins.getLoadAccess()),
                (True, ins.getStoreAccess()),
            ):
                for cell, _ in accesses:
                    p, n = cell.getAddress(), cell.getSize()
                    if writing:
                        self.stores.append((pc, p, n))
                        self.initialized.update(range(p, p + n))
                    else:
                        require(
                            all(a in self.initialized for a in range(p, p + n)),
                            f"uninitialized {pc:#x}/{p:#x}",
                        )
                    offsets = [
                        (base, term)
                        for base, term in self.bases.items()
                        if base - 0x800 <= p < base + 0x1000
                    ]
                    if offsets:
                        [(base, term)] = offsets
                        expect = term + (p - base)
                    else:
                        require(
                            p in (0x896D90, 0x731000 + 8 * 94)
                            and n == 8
                            and not writing,
                            "unexpected external memory operand",
                        )
                        expect = p
                    self.facts.append(cell.getLeaAst() == expect)
            self.steps += 1
            self.visited.append(pc)
            return
        self.start(pc + 4)
        self.steps += 1
        self.visited.append(pc)

    def call(self, site, name, args=(), enter=False):
        self.until(site)
        self.step(site)
        self.check(
            self.reg("pc") == self.img.symbol(name),
            self.reg("x30") == site + 4,
            *(self.reg("x" + str(i)) == v for i, v in enumerate(args)),
        )
        if not enter:
            self.external.append(name)
            self.skip(site + 4, 0)
            self.t.symbolizeRegister(self.t.registers.x0, "unspecified_return_" + name)

    def checked(self):
        self.check(*self.facts)

    def finite_stxr(self, site, branch, load, status, expected, live):
        # AArch64 gives a failed store-exclusive no memory effect. Replay the
        # original retry and establish the register/address invariant at the store.
        self.until(site)
        self.img.block(site, expected + "\n" + f"cbnz w{status}, #{load:#x}")
        saved = [self.reg(reg) for reg in live]
        old = len(self.stores)
        self.put("x" + str(status), 1)
        self.start(branch)
        self.until(site)
        self.check(*(self.reg(reg) == v for reg, v in zip(live, saved, strict=True)))
        require(len(self.stores) == old, "exclusive retry wrote memory")


def transfer(img, solver, last_user):
    k = Engine(img, solver)
    task, mm, head, next_vma = (k.bases[b] for b in (TASK, MM, LIST, NEXT))
    k.seed(TASK + 0x3C0, 8, mm)
    k.seed(TASK + 0x3C8, 8, mm)
    k.seed(TASK + 0x6F8, 4, 0)
    k.seed(MM + 0x300, 8, 0)
    count = k.seed(MM + 0x4C, 4, 7, "mm_count")
    users = k.seed(MM + 0x48, 4, 1 if last_user else 7, "mm_users")
    k.domain += [
        k.a.bvugt(count, k.a.bv(0, 32)),
        k.a.bvult(count, k.a.bv(0x7FFFFFFF, 32)),
        k.a.bvule(users, k.a.bv(0x7FFFFFFF, 32)),
        users == 1 if last_user else k.a.bvugt(users, k.a.bv(1, 32)),
    ]
    k.start(0x281FC)
    k.call(0x28200, "taskstats_exit")
    k.call(0x28210, "exit_mm_release", [task, mm])
    k.call(0x28220, "sync_mm_rss", [mm])
    k.call(0x28228, "down_read", [mm + 0x68])
    k.finite_stxr(
        0x28314,
        0x28318,
        0x2830C,
        1,
        "stxr w1, w0, [x2]",
        ["x2", "x0", "x20", "x21", "x25"],
    )
    k.finite_stxr(
        0x28348,
        0x2834C,
        0x2833C,
        5,
        "stxr w5, w4, [x0]",
        ["x0", "x1", "x20", "x21", "x25"],
    )
    k.call(0x28360, "up_read", [mm + 0x68])
    k.check(
        k.at(TASK + 0x3C0, 8) == 0,
        k.at(TASK + 0x3C8, 8) == mm,
        k.at(MM + 0x4C, 4) == count + 1,
    )
    k.call(0x28374, "mm_update_next_owner", [mm])
    k.call(0x2837C, "mmput", [mm], enter=True)
    k.finite_stxr(
        0x21808,
        0x2180C,
        0x21800,
        3,
        "stlxr w3, w2, [x4]",
        ["x0", "x1", "x2", "x4", "x20", "x21"],
    )
    if not last_user:
        k.until(0x28380)
        k.check(k.at(MM + 0x48, 4) == users - 1, k.at(TASK + 0x3C0, 8) == 0)
        require(
            img.symbol("exit_mmap") not in k.visited, "nonfinal user entered exit_mmap"
        )
    else:
        k.seed(0x896D90, 8, 0x712, "stack canary")
        k.seed(MM + 0x2F8, 8, 0, "mm_flags")
        k.domain.append((k.at(MM + 0x2F8, 8) & 0x2030000) == 0)
        k.seed(MM + 0xB8, 8, 0)
        k.seed(MM, 8, head)
        k.call(0x2182C, "exit_aio", [mm])
        k.call(0x2184C, "exit_mmap", [mm], enter=True)
        k.check(k.at(MM + 0x48, 4) == 0)
        k.call(0x14D798, "lru_add_drain")
        k.until(0x14D7AC)
        gather = k.reg("x29") + 0x30
        k.call(0x14D7AC, "tlb_gather_mmu", [gather, mm, 0, MASK], enter=True)
        k.until(0x143018)
        # The gather flags are an arbitrary prior byte in this fresh local.
        gaddr = gather.evaluate()
        k.seed(gaddr + 0x20, 1, 0xAD, "old_gather_flags")
        pending = k.seed(MM + 0x34C, 4, 0, "tlb_flush_pending")
        k.domain.append(k.a.bvult(pending, k.a.bv(0x7FFFFFFF, 32)))
        k.call(0x143018, "arch_tlb_gather_mmu", [gather, mm, 0, MASK], enter=True)
        k.until(0x14301C)
        k.check(k.at(gaddr, 8) == mm, (k.at(gaddr + 0x20, 1) & 1) == 1)
        k.finite_stxr(
            0x143030,
            0x143034,
            0x143028,
            2,
            "stxr w2, w1, [x0]",
            ["x0", "x1", "x19", "x20", "x21"],
        )
        k.call(0x14D7C4, "unmap_vmas", [gather, head, 0, MASK], enter=True)
        k.check(k.at(MM + 0x34C, 4) == pending + 1)
        first = k.seed(LIST, 8, 0x16000, "first_start")
        k.domain.append(k.a.bvult(first, k.a.bv(MASK, 64)))
        k.seed(LIST + 0x10, 8, next_vma)
        other = k.seed(NEXT, 8, 0x3F000, "next_start")
        k.domain.append(k.a.bvult(other, k.a.bv(MASK, 64)))
        k.call(0x1443D4, "unmap_single_vma", [gather, head, 0, MASK, 0])
        k.call(0x1443D4, "unmap_single_vma", [gather, next_vma, 0, MASK, 0], enter=True)
        k.check(k.at(gaddr, 8) == mm, k.at(TASK + 0x3C0, 8) == 0)
    k.checked()
    return {
        "case": "last_user" if last_user else "other_users",
        "instruction_steps": k.steps,
        "ABI_callees": k.external,
    }


def vma_step(img, solver, more):
    # Loop-head lemma for any current VMA. The next pointer is read after the
    # call returns. Compose on the finite stable list starting at mm->mmap.
    k = Engine(img, solver)
    gather, cur, next_vma = k.bases[MM], k.bases[LIST], k.bases[NEXT]
    k.put("x19", cur)
    k.put("x20", MASK)
    k.put("x21", gather)
    k.put("x22", 0)
    begin = k.seed(LIST, 8, 0x10000, "vma_start")
    k.domain.append(k.a.bvult(begin, k.a.bv(MASK, 64)))
    k.seed(LIST + 0x10, 8, next_vma if more else 0)
    k.start(0x1443B4)
    k.call(0x1443D4, "unmap_single_vma", [gather, cur, 0, MASK, 0])
    k.until(0x1443DC)
    k.check(k.reg("x19") == (next_vma if more else 0))
    k.until(0x1443B4 if more else 0x1443E0)
    k.check(
        k.reg("x19") == (next_vma if more else 0),
        k.reg("x20") == MASK,
        k.reg("x21") == gather,
        k.reg("x22") == 0,
    )
    k.checked()
    return k.steps


def range_for_stack(img, solver, interval):
    # Range and byte positions vary symbolically across the entire valid VMA.
    k = Engine(img, solver)
    gather, cur = k.bases[MM], k.bases[LIST]
    k.put("x0", gather)
    k.put("x1", cur)
    k.put("x2", 0)
    k.put("x3", MASK)
    k.put("x4", 0)
    lo = k.seed(LIST, 8, 0x2000000, "vma_start")
    hi = k.seed(LIST + 8, 8, 0x2100000, "vma_end")
    flags = k.seed(LIST + 0x50, 8, 0, "vma_flags")
    k.domain += [(flags & (1 << 22)) == 0, k.a.bvult(lo, hi)]
    # u is a byte in the retired interval relative to the previous userspace
    # close's original SP. No physical address or userspace value is introduced.
    user_sp = k.reg("x13", 0x2050000, True)
    u = k.reg("x14", 0x204E000, True)
    lower, upper = interval
    k.domain += [
        k.a.bvuge(user_sp, k.a.bv(-lower, 64)),
        k.a.bvule(lo, user_sp + lower),
        k.a.bvule(user_sp + upper, hi),
        k.a.bvule(user_sp + lower, u),
        k.a.bvult(u, user_sp + upper),
    ]
    k.start(img.symbol("unmap_single_vma"))
    k.call(0x14409C, "unmap_page_range", [gather, cur, lo, hi, 0], enter=True)
    k.check(k.a.bvule(k.reg("x2"), u), k.a.bvult(u, k.reg("x3")))
    k.checked()
    return {
        "steps": k.steps,
        "ordinary_vma_flag_clear": 22,
        "call": "unmap_page_range",
        "range": ["vm_start", "vm_end"],
        "retired_bytes_in_request": upper - lower,
    }


def syscall_to_exit(img, solver):
    k = Engine(img, solver)
    task, signal = k.bases[TASK], k.bases[LIST]
    k.esr = k.reg("x15", 0x56000000, True)
    k.domain.append(k.a.extract(63, 26, k.esr) == 0x15)
    k.put("x0", 0)
    k.put("x8", 94)
    k.put("x28", task)
    flags = k.seed(TASK, 8, 0, "syscall_work_flags")
    k.domain.append((flags & 0xF80) == 0)
    k.seed(TASK + 0x668, 8, signal)
    k.seed(TASK + 0x520, 8, task + 0x520)
    group_flags = k.seed(LIST + 0x6C, 4, 0, "signal_group_flags")
    k.domain.append((group_flags & 4) == 0)
    k.seed(LIST + 0x60, 8, 0)
    table = 0x731000 + 8 * 94
    k.seed(table, 8, img.u64(table))
    k.start(0x3384)
    entry = img.symbol("sys_exit_group")
    k.until(img.base + entry)
    k.check(k.reg("x0") == 0, k.reg("x26") == 94)
    # Code PCs in the local interpreter are Image offsets; the actual data
    # table contains linked virtual addresses. A normal uniform relocation
    # preserves this offset and the direct call/branch displacement.
    k.start(entry)
    k.until(img.symbol("do_exit"))
    k.check(k.reg("x0") == 0)
    k.checked()
    return k.steps
