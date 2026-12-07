"""Symbolic execution of the selected private-anonymous write fault and protection sources."""

from image import require
from page import LINEAR, PHYS, VMEMMAP, indices
from switching import SwitchCPU

TABLE = 0x897328
PAGE = 4096


class FaultCPU(SwitchCPU):
    def step(self, pc):
        insn = self.img.at(pc)
        if insn.mnemonic == "asr" and insn.op_str.startswith("x"):
            dst, src, shift = insn.op_str.split(", ")
            self.put(
                dst, self.a.bvashr(self.reg(src), self.a.bv(int(shift[1:], 0), 64))
            )
            self.steps += 1
            self.visited.append(pc)
            self.start(pc + 4)
            return
        super().step(pc)


def exec_stack(img, solver, executable):
    k = FaultCPU(img, solver)
    vma = k.base("exec_stack_vma", 0x1200000)
    mm = k.base("new_exec_mm", 0x1300000)
    task = k.base("exec_task", 0x1800000)
    personality = k.word("personality", (1 << 22) if executable else 0, 32)
    k.domain.append((personality & (1 << 22)) == ((1 << 22) if executable else 0))
    k.system["sp_el0"] = task
    k.put("x28", vma)
    k.put("x22", mm)
    k.put("x29", k.stack)
    k.region(vma, 0x88)
    k.seed(task + 0x428, 4, personality)
    idx = 7 if executable else 3
    flags = 0x118170 | idx
    prot = img.u64(TABLE + idx * 8)
    k.seed(k.static(TABLE + idx * 8), 8, prot)
    k.start(0x1A8FC4)
    k.call(0x1A8FFC, "vm_get_page_prot", [flags], enter=True)
    k.to(0x1A9000)
    k.call(0x1A9018, "insert_vm_struct", [mm, vma], enter=True)
    k.check(
        k.at(vma + 0x40, 8) == mm,
        k.at(vma + 0x48, 8) == prot,
        k.at(vma + 0x50, 8) == flags,
        k.at(vma, 8) == (1 << 39) - PAGE,
        k.at(vma + 8, 8) == 1 << 39,
    )
    k.finish()
    return {"flags": hex(flags), "protection": hex(prot), "steps": k.steps}


def modified_protection(img, solver, index):
    k = FaultCPU(img, solver)
    flags = k.word("new_vma_flags", index)
    k.domain.append(flags & 15 == index)
    old = k.word("old_protection", 0)
    word = img.u64(TABLE + 8 * index)
    k.seed(k.static(TABLE + 8 * index), 8, word)
    k.put("x0", old)
    k.put("x1", flags)
    k.start(img.symbol("vm_pgprot_modify"))
    k.to(0x14AFE8)
    # This helper may adjust cacheability/execute permission for special memory
    # types. No arm may change the table's nG, EL0, type or PFN bits.
    attributes = PHYS | 0x843
    k.check(
        (k.reg("x0") & attributes) == (word & attributes),
        (k.reg("x0") & 0x800) == 0x800,
    )
    k.finish()
    return {"index": index, "image_word": hex(word), "steps": k.steps}


def stack_protection_update(img, solver, old_index, new_index):
    k = FaultCPU(img, solver)
    vma = k.base("stack_vma", 0x1200000)
    flags = k.word("new_stack_vma_flags", new_index)
    k.domain.append((flags & 15) == new_index)
    old = img.u64(TABLE + 8 * old_index)
    new = img.u64(TABLE + 8 * new_index)
    k.seed(vma + 0x48, 8, old)
    k.region(vma + 0x50, 8)
    k.seed(k.static(TABLE + 8 * new_index), 8, new)
    k.put("x20", vma)
    k.put("x22", flags)
    k.start(0x150070)
    k.call(0x15007C, "vma_wants_writenotify", [vma, old], enter=True)
    k.call(0x150088, "vma_set_page_prot", [vma], enter=True)
    k.to(0x15008C)
    k.check(k.at(vma + 0x48, 8) == new, k.at(vma + 0x50, 8) == flags)
    k.finish()
    return {"old_index": old_index, "new_index": new_index, "steps": k.steps}


def clear_iteration(img, solver, exponent):
    k = FaultCPU(img, solver)
    size = 4 << exponent
    base = k.base("direct_map_page", LINEAR + 0x3500000)
    k.domain.append((base & 4095) == 0)
    dczid = k.word("dczid_el0", exponent)
    k.domain.append((dczid & 31) == exponent)  # usable DC ZVA with this block size
    k.system["dczid_el0"] = dczid
    k.put("x0", base)
    k.start(img.symbol("clear_page"))
    k.to(0x6FAF38)
    k.check(k.reg("x1") == size, k.reg("x0") == base)
    byte = k.word("arbitrary_byte_in_page", 177)
    k.unsigned(byte, 0, 4095)
    offset = byte & ~(size - 1)
    k.put("x0", base + offset)
    op = img.at(0x6FAF38)
    require((op.mnemonic, op.op_str) == ("dc", "zva, x0"), "wrong zero-by-VA operation")
    # Architectural write effect of this instruction is its aligned block.
    # Quantifying over each byte gives every possible loop cursor as well.
    k.start(0x6FAF3C)
    for pc in (0x6FAF3C, 0x6FAF40, 0x6FAF44):
        k.step(pc)
    following = offset + size
    k.check(
        (base + offset) & (size - 1) == 0,
        k.a.bvule(offset, byte),
        k.a.bvult(byte, following),
        k.a.bvule(following, k.a.bv(PAGE, 64)),
        k.reg("x0") == base + following,
        k.reg("pc")
        == k.a.ite(following == PAGE, k.a.bv(0x6FAF48, 64), k.a.bv(0x6FAF38, 64)),
    )
    img.block(0x6FAF48, "ret")
    return {"block_bytes": size, "blocks_per_page": PAGE // size}


def fault(img, solver, executable, occupied=False, allocation_failed=False):
    k = FaultCPU(img, solver)
    idx = 7 if executable else 3
    vma = k.base("worker_stack_vma", 0x1200000)
    mm = k.base("worker_mm", 0x1300000)
    root = k.base("worker_root_table", 0x1400000)
    task = k.base("current_worker", 0x1800000)
    va = k.word("stack_fault_byte", 0x23456717C)
    ms = k.word("memstart_addr", 0x40000000)
    phys = k.word("allocated_frame", 0x47130000)
    flags = k.word("vma_flags", 0x173 if idx == 3 else 0x177)
    prot = img.u64(TABLE + 8 * idx)
    old_pte = k.word("occupied_descriptor", 0x12300FD3)
    k.domain.append((root & 4095) == 0)
    k.domain += [
        (flags & (15 | 512 | (1 << 22))) == idx,
        (ms & 4095) == 0,
        (phys & 4095) == 0,
        k.a.bvuge(phys, ms),
        k.a.bvult(phys - ms, k.a.bv(1 << 38, 64)),
        old_pte != 0,
    ]
    k.unsigned(ms, 0, 1 << 46)
    k.unsigned(va, PAGE, (1 << 39) - 1)
    floor = va & ~4095
    vstart = k.word("vma_first_byte", va.evaluate() & ~4095)
    vend = k.word("vma_exclusive_end", (va.evaluate() & ~4095) + 4096)
    k.domain += [
        (vstart & 4095) == 0,
        (vend & 4095) == 0,
        k.a.bvule(vstart, va),
        k.a.bvult(va, vend),
        k.a.bvule(vend, k.a.bv(1 << 39, 64)),
    ]
    frame = VMEMMAP + k.a.bvlshr(phys - ms, k.a.bv(12, 64)) * 64
    direct = LINEAR + (phys - ms)
    i, j, h = indices(k, va)
    d1 = k.word("first_table_descriptor", 0x54000003)
    d2 = k.word("second_table_descriptor", 0x56000003)
    for desc in (d1, d2):
        k.domain += [
            (desc & 3) == 3,
            k.a.bvuge(desc & PHYS, ms),
            k.a.bvult((desc & PHYS) - ms, k.a.bv(1 << 38, 64)),
        ]
    middle = LINEAR + ((d1 & PHYS) - ms) + 8 * j
    slot = LINEAR + ((d2 & PHYS) - ms) + 8 * h
    lock = VMEMMAP + k.a.bvlshr((d2 & PHYS) - ms, k.a.bv(12, 64)) * 64 + 0x30
    k.system["sp_el0"] = task
    per_cpu = k.word("percpu_offset", 0x260000)
    k.system["tpidr_el1"] = per_cpu
    node = k.word("numa_node", 1, 32)
    k.seed(k.static(0x960D78) + per_cpu, 4, node)
    k.seed(k.static(0x896D90), 8, k.word("canary", 23))
    k.seed(k.static(0x897200), 8, ms)
    k.seed(vma, 8, vstart)
    k.seed(vma + 8, 8, vend)
    k.seed(vma + 0x98, 8, 0)
    k.seed(vma + 0x40, 8, mm)
    k.seed(vma + 0x48, 8, prot)
    k.seed(vma + 0x50, 8, flags)
    k.seed(vma + 0x88, 8, k.base("prepared_anon_vma", 0x1900000))
    k.seed(vma + 0x90, 8, 0)
    k.seed(vma + 0xA0, 8, 0)
    k.seed(mm + 0x40, 8, root)
    k.seed(mm + 0x2F8, 8, 0)
    k.seed(task + 0x3C0, 8, mm)
    k.seed(task + 0x400, 4, k.word("rss_count", 1, 32))
    k.seed(task + 0x9EC, 4, 0)
    k.seed(root + 8 * i, 8, d1)
    k.seed(middle, 8, d2)
    k.seed(slot, 8, 0)
    k.seed(lock, 4, 0)
    k.seed(frame, 8, k.word("page_flags", 17))
    regs = k.base("saved_registers", 0x1C00000)
    pstate = k.word("el0_pstate", 0)
    esr = k.word("lower_el_l3_write_translation_fault", 0x90000047, 32)
    k.domain += [(pstate & 15) == 0, (esr & 0xFC00017F) == 0x90000047]
    k.seed(regs + 0x108, 8, pstate)
    k.seed(task, 8, 0)
    k.seed(task + 0x10, 4, 0)
    k.region(task + 0x18, 8)
    k.seed(task + 0x3F8, 4, 0)
    k.seed(task + 0x430, 1, 0)
    k.seed(k.static(0x961150) + per_cpu, 8, k.word("percpu_fault_count", 7))
    css = k.base("css_set", 0x1A00000)
    memcg = k.base("memory_cgroup", 0x1B00000)
    stats = k.base("cgroup_stats", 0x1E00000)
    k.seed(mm + 0x318, 8, task)
    k.seed(task + 0x848, 8, css)
    k.seed(css + 0x20, 8, memcg)
    k.seed(memcg + 0x310, 8, stats)
    k.seed(stats + per_cpu + 0x198, 8, 0)
    k.system["daif"] = k.word("thread_daif", 0)
    k.put("x0", va)
    k.put("x1", k.a.zx(32, esr))
    k.put("x2", regs)
    k.start(img.symbol("do_page_fault"))
    k.call(0x71E68C, "down_read_trylock", [mm + 0x68], enter=True)
    k.skip(0x71E690, 1)
    k.call(0x71E6B8, "find_vma", [mm, va], enter=True)
    k.skip(0x71E6BC, vma)
    k.call(0x71E744, "handle_mm_fault", [vma, floor, 0x55], enter=True)
    k.call(0x14839C, "mem_cgroup_from_task", [task], enter=True)
    k.call(0x148434, "__handle_mm_fault", [vma, floor, 0x55], enter=True)
    k.call(
        0x147FCC,
        "alloc_pages_vma",
        [0x14200CA, 0, vma, floor, k.a.zx(32, node), 0],
        enter=True,
    )
    if allocation_failed:
        k.skip(0x147FD0, 0)
        k.to(0x147878)
        k.check(k.reg("x24") == 1, k.at(slot, 8) == 0)
        require(
            0x147FF4 not in k.visited and 0x147F14 not in k.visited,
            "allocation failure attempted to publish or clear",
        )
        k.finish()
        return {
            "mode": "allocation_failed",
            "clear_calls": 0,
            "pte_writes": 0,
            "steps": k.steps,
        }
    k.skip(0x147FD0, frame)
    k.call(0x147FF4, "__cpu_clear_user_page", [direct, floor], enter=True)
    k.call(0x1B048, "clear_page", [direct], enter=True)
    k.check((direct & 4095) == 0, direct != 0, (frame & 63) == 0)
    # Compose every iteration proved in clear_iteration, then execute the wrapper return.
    k.skip(0x1B04C, direct + PAGE)
    k.to(0x147FF8)
    k.call(
        0x14801C,
        "mem_cgroup_try_charge",
        [frame, mm, 0x14000C0, k.stack - 0x70 - 0x30 - 0xD0 + 0x58, 0],
        enter=True,
    )
    k.skip(0x148020, 0)
    charge = k.base("successful_memcg_charge", 0x1600000)
    k.seed(k.stack - 0x70 - 0x30 - 0xD0 + 0x58, 8, charge)
    if occupied:
        # Another fault may have filled this old empty slot before this CPU takes its lock.
        k.seed(slot, 8, old_pte)
    k.to(0x1480E4)
    k.step(0x1480E4)
    k.check(k.reg("pc") == (0x14825C if occupied else 0x1480E8))
    if occupied:
        k.check(k.at(slot, 8) == old_pte)
        require(
            all(a != slot.evaluate() for _, a, _ in k.stores), "overwrote occupied slot"
        )
        k.finish()
        return {
            "mode": "occupied_after_allocation",
            "clear_calls": 1,
            "pte_writes": 0,
            "steps": k.steps,
        }
    k.call(0x14812C, "page_add_new_anon_rmap", [frame, vma, floor, 0])
    k.call(0x148140, "mem_cgroup_commit_charge", [frame, charge, 0, 0])
    k.call(0x14814C, "lru_cache_add_active_or_unevictable", [frame, vma])
    if executable:
        k.to(0x147F10)
        k.call(0x147F10, "__sync_icache_dcache", [k.reg("x22"), floor])
    k.to(0x147F18)
    descriptor = k.at(slot, 8)
    expected = (phys | prot | (1 << 55) | (1 << 51)) & ~128
    k.check(
        descriptor == expected,
        (descriptor & PHYS) == phys,
        (descriptor & 0x843) == 0x843,
        (descriptor & (1 << 56)) == 0,
    )
    k.finish()
    require(
        [pc for pc, a, n in k.stores if a == slot.evaluate() and n == 8] == [0x147F14],
        "wrong publication count",
    )
    milestones = [
        0x71E744,
        0x148434,
        0x147FCC,
        0x147FF4,
        0x1B048,
        0x14801C,
        0x148028,
        0x1480E0,
        0x14812C,
        0x147F14,
    ]
    require(
        [pc for pc in k.visited if pc in milestones] == milestones,
        "different clear and publish order",
    )
    require((0x148028, "dmb ishst") in k.events, "missing publication ordering barrier")
    return {
        "mode": "executable" if executable else "nonexecutable",
        "clear_calls": 1,
        "pte_writes": 1,
        "steps": k.steps,
        "store": hex(0x147F14),
        "frame_mask": hex(PHYS),
        "nonglobal": True,
        "el0": True,
        "clear_before_store_barrier": True,
    }
