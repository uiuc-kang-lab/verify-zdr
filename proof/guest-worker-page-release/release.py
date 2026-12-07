"""The ordinary gather, page reference, per-CPU allocator and immediate reuse in one memory."""

from fault import FaultCPU
from image import require
from page import PHYS, U64, VMEMMAP, cursor


class ReleaseCPU(FaultCPU):
    def __init__(self, img, solver):
        super().__init__(img, solver)
        self.store_targets = []

    def step(self, pc):
        op = self.img.at(pc)
        if (op.mnemonic, op.op_str) == ("csetm", "x0, ne"):
            self.put(
                "x0",
                self.a.ite(self.reg("z") == 0, self.a.bv(U64, 64), self.a.bv(0, 64)),
            )
            self.steps += 1
            self.visited.append(pc)
            self.start(pc + 4)
        else:
            before = len(self.stores)
            super().step(pc)
            for store, addr, size in self.stores[before:]:
                if self.stack.evaluate() - 4096 <= addr < self.stack.evaluate() + 512:
                    term = self.stack + (addr - self.stack.evaluate())
                else:
                    term = self.addr[addr]
                self.store_targets.append((store, term, size))

    def to(self, stop):
        before = self.steps
        while (pc := self.reg("pc").evaluate()) != stop:
            require(
                self.steps - before < 600 and pc < len(self.img.data),
                f"missing native cut {stop:#x}/{pc:#x}",
            )
            self.step(pc)
            if self.reg("pc").isSymbolized():
                self.check(self.reg("pc") == self.reg("pc").evaluate())


def release(img, solver, last, active, reuse):
    k = ReleaseCPU(img, solver)
    g, vma, va, pte, _ = cursor(k, False)
    original_sp = k.base("native_worker_close_sp", va.evaluate() + 0x2200)
    retired_byte = k.word("retired_byte_within_interval", 0xA00)
    k.unsigned(original_sp, 11024, (1 << 39) - 16)
    k.unsigned(retired_byte, 0, 8167)
    k.domain += [
        (original_sp & 15) == 0,
        ((original_sp - 11016 + retired_byte) & ~4095) == va,
    ]
    mm = k.base("worker_mm", 0x3800000)
    k.seed(vma + 0x40, 8, mm)
    k.seed(g, 8, mm)
    # Same PFN-to-vmemmap conversion as the original resident PTE proof.
    old = k.word("resident_stack_pte", 0x58000FD3)
    ms = k.word("memstart_addr", 0x40000000)
    phys = old & PHYS
    shift12 = k.a.bv(12, 64)
    pfn = k.a.bvlshr(phys, shift12)
    k.domain += [
        (old & 0x843) == 0x843,
        (old & (1 << 56)) == 0,
        (ms & 4095) == 0,
        k.a.bvuge(phys, ms),
        k.a.bvult(phys - ms, k.a.bv(1 << 38, 64)),
        (g & 63) == 0,
    ]
    k.unsigned(ms, 0, (1 << 46) - 4096)
    page = VMEMMAP + 64 * (pfn - k.a.bvlshr(ms, shift12))
    k.seed(k.static(0x897200), 8, ms)
    k.seed(k.static(0x97D790), 8, 0xFFFFFFFFF)
    k.seed(pte, 8, old)
    k.seed(g + 0x10, 8, U64)
    k.seed(g + 0x18, 8, 0)
    batch = g + 0x30
    k.seed(g + 0x28, 8, batch)
    k.seed(batch, 8, 0)
    k.seed(batch + 8, 4, 0)
    k.seed(batch + 12, 4, 8)
    k.region(batch + 0x10, 8)
    k.seed(k.stack + 0xCC, 4, 0)
    # Ordinary node zero, zone zero, noncompound anonymous page on the LRU, with no swap cache.
    flags = (1 << 18) | (1 << 5) | ((1 << 6) if active else 0)
    k.seed(page, 8, flags)
    k.seed(page + 8, 8, 0x1100001)
    k.region(page + 0x10, 8)
    k.region(page + 0x30, 8)
    k.seed(page + 0x18, 4, 0)
    refs = k.word("positive_page_refcount", 1 if last else 3, 32)
    k.domain += (
        [refs == 1]
        if last
        else [k.a.bvuge(refs, k.a.bv(2, 32)), k.a.bvule(refs, k.a.bv(0x7FFFFFFF, 32))]
    )
    k.seed(page + 0x1C, 4, refs)
    lru = k.base("source_lru_neighbors", 0x2200000)
    k.domain += [
        (lru & 15) == 0,
        lru != page + 0x20,
        lru != 0xDEAD000000000100,
        lru != 0xDEAD000000000200,
    ]
    k.seed(page + 0x20, 8, lru)
    k.seed(page + 0x28, 8, lru)
    k.seed(lru, 8, page + 0x20)
    k.seed(lru + 8, 8, page + 0x20)
    k.start(0x143B30)
    k.call(0x143C54, "_vm_normal_page", [vma, va, old, 1], enter=True)
    k.to(0x143C98)
    k.check(k.reg("x28") == page, k.at(pte, 8) == 0, k.at(k.stack + 0xB8, 8) == old)
    k.call(0x143D44, "page_remove_rmap", [page, 0])
    k.seed(page + 0x18, 4, 0xFFFFFFFF)
    k.to(0x143B50)
    k.check(k.at(batch + 0x10, 8) == page, k.at(batch + 8, 4) == 1, k.at(pte, 8) == 0)

    # Stopped cut: later invocation must actually occur with this same unconsumed singleton.
    k.seed(g + 8, 8, 0)
    k.seed(g + 0x20, 1, 1)  # full-mm
    k.seed(mm + 0x34C, 4, 1)
    k.put("x0", g)
    k.put("x1", 0)
    k.put("x2", U64)
    k.put("sp", k.stack)
    k.start(img.symbol("tlb_finish_mmu"))
    k.call(0x143060, "arch_tlb_finish_mmu", [g, 0, U64, 0], enter=True)
    k.call(0x142E1C, "tlb_flush_mmu_tlbonly", [g], enter=True)
    k.call(0x142E20, "tlb_flush_mmu_free", [g], enter=True)
    k.call(0x141BD0, "free_pages_and_swap_cache", [batch + 0x10, 1], enter=True)
    k.call(0x15E6B4, "lru_add_drain", [])
    k.seed(k.static(0x896D90), 8, k.word("stack_canary", 9))
    k.seed(k.static(0x97D7E0), 8, 0)
    k.call(0x15E764, "release_pages", [batch + 0x10, 1, 0], enter=True)
    k.retry(0x11E130, 0x11E128, 2, "stlxr w2, w1, [x3]")
    k.to(0x11E13C)
    k.check(
        k.at(page + 0x1C, 4) == refs - 1,
        k.reg("x27") == page,
        k.reg("x3") == page + 0x1C,
    )
    k.step(0x11E13C)
    k.check(k.reg("pc") == (0x11E140 if last else 0x11E340))

    node = k.base("node_zero", 0x2400000)
    lv = k.base("memcg_lruvec", 0x2700000)
    cpu = k.base("cpu_offset", 0x100000)
    current_daif = k.word("original_daif", 0)
    k.system.update({"daif": current_daif, "tpidr_el1": cpu})
    k.seed(k.static(0x97B238), 8, node)
    k.seed(node + 0x19180, 4, 0)
    k.seed(lv + 0x80, 8, node)
    if last:
        k.call(0x11E1DC, "mem_cgroup_page_lruvec", [page, node], enter=True)
        k.skip(0x11E1E0, lv)
        k.call(0x11E248, "__list_del_entry_valid", [page + 0x20], enter=True)
        k.call(0x11E2B0, "__mod_node_page_state", [node, 1 if active else 0, U64])
        k.call(0x11E2D4, "__mod_zone_page_state", [node, 2 if active else 1, U64])
        k.call(
            0x11E2E8,
            "mem_cgroup_update_lru_size",
            [lv, 1 if active else 0, 0, 0xFFFFFFFF],
        )
        k.to(0x11E324)
        head = k.reg("x20")
        k.domain.append(page + 0x20 != head)
        k.call(0x11E324, "__list_add_valid", [page + 0x20, head, head], enter=True)
    k.to(0x11E3EC)
    head = k.reg("x20")
    k.check(k.at(head, 8) == (page + 0x20 if last else head))
    k.call(0x11E3EC, "mem_cgroup_uncharge_list", [head])
    k.call(0x11E3F8, "free_hot_cold_page_list", [head, 0], enter=True)
    # Model-separated ordinary objects and available list storage; the selected physical
    # page remains symbolic. Derive its exact zone/pageblock lookup and PCP destination.
    pcp = k.base("zone_percpu_pageset", 0x5000000)
    pcp_cpu = pcp + cpu
    mt = k.word("ordinary_pageblock_type", 1)
    k.unsigned(mt, 0, 2)
    list_head = pcp_cpu + 16 * (mt + 1)
    next_node = k.base("old_first_free_list_node", 0x6100000)
    k.domain += [
        next_node != list_head,
        next_node != page + 0x20,
        list_head != page + 0x20,
        next_node != 0xDEAD000000000100,
        list_head != 0xDEAD000000000200,
    ]
    k.seed(node + 0x48, 8, pcp)
    k.seed(node + 0x38, 4, 0)
    k.seed(list_head, 8, next_node)
    k.seed(list_head + 8, 8, next_node)
    k.seed(next_node, 8, list_head)
    k.seed(next_node + 8, 8, list_head)
    count = k.word("previous_percpu_page_count", 4, 32)
    high = k.word("percpu_drain_threshold", 12, 32)
    k.unsigned(count, 1, 0x7FFFFFFD)
    k.unsigned(high, 1, 0x7FFFFFFF)
    k.domain.append(k.a.bvult(count + 1, high))
    k.seed(pcp_cpu, 4, count)
    k.seed(pcp_cpu + 4, 4, high)
    if last:
        k.call(0x115CB0, "free_hot_cold_page", [page, 0], enter=True)
        sections = k.base("sparse_memory_sections", 0x6400000)
        section = k.base("selected_memory_section_group", 0x6500000)
        bitmap = k.base("section_pageblock_bitmap", 0x6600000)
        k.seed(k.static(0xC9C7C0), 8, sections)

        def part(lo, hi):
            return k.a.zx(64 - (hi - lo + 1), k.a.extract(hi, lo, pfn))

        k.seed(sections + 8 * k.a.bvlshr(pfn, k.a.bv(26, 64)), 8, section)
        k.seed(section + 16 * part(18, 25) + 8, 8, bitmap)
        bits = k.word(
            "selected_pageblock_bitmap_word",
            mt.evaluate() << (61 - 4 * ((pfn.evaluate() >> 9) & 15)),
        )
        shift = 61 - 4 * part(9, 12)
        k.domain.append(((k.a.bvlshr(bits, shift)) & 7) == mt)
        k.seed(bitmap + 8 * part(13, 17), 8, bits)
        k.seed(k.static(0x961130) + cpu, 8, 0)
        k.call(
            0x1157EC,
            "__list_add_valid",
            [page + 0x20, list_head, next_node],
            enter=True,
        )
        k.to(0x115814)
        k.check(
            k.at(list_head, 8) == page + 0x20,
            k.at(page + 0x20, 8) == next_node,
            k.at(page + 0x28, 8) == list_head,
            k.at(next_node + 8, 8) == page + 0x20,
            k.at(pcp_cpu, 4) == count + 1,
            k.at(page + 0x10, 8) == mt,
        )
    k.to(0x143064)
    k.check(
        k.at(batch + 8, 4) == 0,
        k.at(g + 0x28, 8) == batch,
        k.at(pcp_cpu, 4) == (count + 1 if last else count),
        k.at(pte, 8) == 0,
        k.at(page + 0x1C, 4) == refs - 1,
    )
    require(
        (0x115CB0 in k.visited) == last and 0x1158CC not in k.visited,
        "wrong allocator free route",
    )
    if not last:
        k.check(k.at(list_head, 8) == next_node)
    if reuse:
        require(last, "reallocation needs a formerly freed page")
        task = allocate_head(k, page, node, pcp, cpu, mt, count, pte, phys, ms)
    intervals = [
        (k.stack - 4096, 4608),
        (g, 0x48),
        (pte, 8),
        (page, 64),
        (lru, 16),
        (node + 0x19180, 4),
        (pcp_cpu, 64),
        (next_node, 16),
        (k.static(0x961130) + cpu, 8),
        (k.static(0x9610E8) + cpu, 8),
    ]
    if reuse:
        intervals.append((task + 0x9EC, 4))
    checked_stores = metadata_stores(k, intervals)
    k.finish()
    return {
        "initial_refs": "one" if last else "two_or_more",
        "active_lru": active,
        "percpu_inserted": last,
        "same_frame_returned": reuse,
        "native_metadata_stores": checked_stores,
        "steps": k.steps,
    }


def allocate_head(k, page, zone, pcp, cpu, mt, count, pte, phys, ms):
    # On a later get_page_from_freelist call, choose this CPU, zone, order zero,
    # migration class and available hot head. Preserve all list links from release.
    # Three original caller frames end at the new fault caller's SP.
    local = k.stack - 0x270
    nodemask_sp = local + 0x100
    policy_sp = nodemask_sp + 0x120
    k.put("x25", zone)
    k.put("x26", 0)
    k.put("x29", local)
    k.put("sp", local)
    context = k.base("allocation_context", 0x6700000)
    zoneref = k.base("preferred_zoneref", 0x6800000)
    k.put("x1", zoneref)
    k.put("x24", context)
    k.seed(zoneref, 8, zone)
    k.seed(context + 0x18, 4, k.a.extract(31, 0, mt))
    k.seed(local + 0xD0, 8, 0x14200CA)  # ordinary anonymous fault allocation flags
    k.seed(local + 0xF0, 8, 0)
    k.seed(k.static(0x9610C8 + 32) + cpu, 8, 0)
    k.seed(k.static(0x960D78) + cpu, 4, 0)
    k.start(0x11609C)
    k.call(0x116110, "__list_del_entry_valid", [page + 0x20], enter=True)
    k.call(0x1165F4, "__inc_numa_state", [zone, 0])
    k.call(0x1161C8, "__inc_numa_state", [zone, 4])
    k.to(0x1162C4)
    # This is the return block. Original frame saved by caller, arbitrary restored
    # values do not affect x0.
    for offset in range(0, 0x60, 8):
        k.seed(local + offset, 8, k.word("saved_" + hex(offset), 0x700000 + offset))
    k.seed(local, 8, nodemask_sp)
    k.seed(local + 8, 8, 0x1170B0)
    k.to(0x1162EC)
    k.check(
        k.reg("x0") == page,
        k.at(page + 0x1C, 4) == 1,
        k.at(pcp + cpu, 4) == count,
        k.at(pte, 8) == 0,
    )
    require(0x116228 not in k.visited, "unexpected allocator data clear")

    # Original saved callers of the first successful freelist search and the ordinary
    # policy arm of alloc_pages_vma. They carry the returned pointer all the way into
    # the actual anonymous write-fault clearing call without another page selection.
    policy = k.base("noninterleave_memory_policy", 0x6920000)
    va = k.word("later_private_page_va", 0x45678000)
    k.domain += [(va & 4095) == 0, k.a.bvult(va, k.a.bv(1 << 39, 64))]
    for sp, size in ((nodemask_sp, 0x60), (policy_sp, 0x48)):
        for off in range(0, size, 8):
            k.seed(
                sp + off,
                8,
                k.word("caller_saved_" + hex(sp.evaluate() + off), 0x700000 + off),
            )
    k.seed(nodemask_sp, 8, policy_sp)
    k.seed(nodemask_sp + 8, 8, 0x171CEC)
    k.seed(nodemask_sp + 0x10, 8, policy)
    k.seed(nodemask_sp + 0x118, 8, k.at(k.static(0x896D90), 8))
    k.seed(policy + 6, 2, 0)
    k.seed(policy_sp, 8, k.stack)
    k.seed(policy_sp + 8, 8, 0x147FD0)
    k.seed(policy_sp + 0x28, 8, va)
    task = k.base("later_faulting_task", 0x6990000)
    k.system["sp_el0"] = task
    k.seed(task + 0x9EC, 4, 0)
    for pc in (0x1170B0, 0x171CEC, 0x147FD0):
        k.to(pc)
        k.check(k.reg("x0") == page)
    direct = 0xFFFFFFC000000000 + (phys - ms)
    k.call(0x147FF4, "__cpu_clear_user_page", [direct, va], enter=True)
    k.check((direct & 4095) == 0, direct != 0)

    return task


def metadata_stores(k, areas):
    # Native operations may stop after any instruction. Prove every observed byte
    # write is within a named metadata object. Data preservation additionally needs
    # virtual/physical separation and the explicit contracts of omitted callees.
    where = []
    for pc, term, n in k.store_targets:
        addr = term.evaluate()
        for base, size in areas:
            delta = addr - base.evaluate()
            if 0 <= delta <= size - n:
                where.append(k.a.bvule(term - base, k.a.bv(size - n, 64)))
                break
        else:
            raise ValueError(f"unclassified native store at {pc:#x}: {addr:#x}/{n}")
    k.check(*where)
    return len(where)
