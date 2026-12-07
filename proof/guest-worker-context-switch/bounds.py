"""Control-flow and register provenance for the pending-CPU gate and boot ASID selection."""

from image import require
from switching import BITS, GEN, MAP, PENDING, ACTIVE


def dominated(img, first, end, targets, gates, forced):
    def traverse(block):
        seen = set()
        pending = [first]
        while pending:
            pc = pending.pop()
            if pc in seen or not first <= pc < end:
                continue
            seen.add(pc)
            if pc == block:
                continue
            op = img.at(pc)
            if op.mnemonic == "blr":
                # The linked mitigator hook, when installed, returns by the ABI.
                require(pc == 0x1C3B4, "unknown indirect transfer")
                edges = [pc + 4]
            else:
                edges = img.edges(pc)
            if pc in forced:
                require(forced[pc] in edges, "unavailable selected edge")
                edges = [forced[pc]]
            pending.extend(edges)
        return seen

    possible = traverse(None)
    require(set(targets + gates) <= possible, "unreached native gate")
    for gate in gates:
        require(
            not set(targets) & traverse(gate), f"native context can bypass {gate:#x}"
        )
    return len(possible)


def metadata(img):
    require(img.symbol("__schedule") == 0x717260, "different Linux scheduler")
    img.block(0x717274, "adrp x24, #0x95a000")
    img.block(0x717374, "blr x3\nmov x20, x0")
    img.block(0x7172C8, "ldr x22, [x19, #0x8e0]")
    img.block(0x1C1C8, "call get_cpu_asid_bits")
    img.block(
        0x1C104,
        """call get_cpu_asid_bits
      mov w1, #0x80
      mov w19, w0
      adrp x0, #0x97d000
      str w19, [x20, #0x668]""",
    )
    img.block(
        0x1C0A8,
        """mrs x2, id_aa64mmfr0_el1
      mov w0, #8
      ubfx x2, x2, #4, #4
      cbz x2, #0x1c0c4
      mov w0, #0x10
      cmp w2, #2
      b.ne #0x1c0cc
      ldp x29, x30, [sp], #0x10
      ret""",
    )
    # All normal paths from the literal load to the TCR write only alter the
    # listed disjoint bit fields, for every value of the CPU ID registers.
    expected = {
        0x720518: "ldr x10, #0x7205a8",
        0x720524: "bfxil x10, x9, #0, #6",
        0x72052C: "bfi x10, x9, #0x20, #3",
        0x720590: "orr x10, x10, #0x10000000000",
        0x720594: "orr x10, x10, #0x8000000000",
    }
    for pc, op in expected.items():
        img.block(pc, op)
    for pc in range(0x720518, 0x720598, 4):
        op = img.at(pc)
        if pc not in expected:
            require(
                "x10" not in op.op_str
                and op.mnemonic not in ("bl", "blr", "br", "ret"),
                "other TCR input writer",
            )
    boot_nodes = dominated(
        img,
        img.symbol("__cpu_setup"),
        0x7205A0,
        [0x720598],
        [0x720518, 0x720524, 0x72052C],
        {},
    )
    img.block(0x720598, "msr tcr_el1, x10\nret")
    literal = img.u64(0x7205A8)
    require(
        literal & (1 << 22) and literal & (1 << 36),
        "boot TCR does not select TTBR1 and ASID width",
    )
    require(
        not ((0x3F | (7 << 32) | (3 << 39)) & ((1 << 22) | (1 << 36))),
        "changed ASID-select bits",
    )
    for pc, target in [
        (0x1C474, "find_next_zero_bit"),
        (0x1C718, "cpumask_next"),
        (0x1C74C, "find_next_zero_bit"),
    ]:
        img.block(pc, "call " + target)
    img.block(
        0x1C718,
        """call cpumask_next
        ldr w1, [x23]
        cmp w0, w1
        b.lo #0x1c678""",
    )
    img.block(0x1C408, "cbnz x6, #0x1c328")
    img.block(
        0x1C2DC,
        """call test_and_clear_bit
        cbz w0, #0x1c2fc
        dsb nshst
        tlbi vmalle1
        nop
        nop
        dsb nsh
        isb""",
    )
    # Across the allocator's other ordinary returning paths, x24 still names
    # the selected CPU and x28 its incoming mm at the gate. The only other
    # writes are in epilogues after a switch and immediately before return.
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN

    decoder = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    start = img.symbol("check_and_switch_context")
    end = img.symbol("post_ttbr_update_workaround")
    writes = []
    for op in decoder.disasm(img.data[start:end], start):
        if any(
            op.reg_name(r) in ("x24", "w24", "x28", "w28") for r in op.regs_access()[1]
        ):
            writes.append(op.address)
    require(
        writes == [0x1C23C, 0x1C248, 0x1C37C, 0x1C380, 0x1C434, 0x1C438],
        "other CPU or mm register writer",
    )
    img.block(
        0x1C2D0,
        "add x1, x27, #0x668\nmov w0, w24\nadd x1, x1, #0x20\ncall test_and_clear_bit",
    )
    sites = [0x1C370, 0x1C428]
    gates = [0x1C2DC, 0x1C2E4, 0x1C2E8, 0x1C2F4, 0x1C2F8, 0x1C310]
    nb = dominated(
        img,
        img.symbol("check_and_switch_context"),
        img.symbol("post_ttbr_update_workaround"),
        sites,
        gates,
        {0x1C408: 0x1C40C, 0x1C2E0: 0x1C2E4},
    )
    return {
        "format_bits": [8, 16],
        "boot_tcr_a1": 1,
        "boot_tcr_as": 1,
        "possible_cpu_limit": 128,
        "test_and_clear_call": "0x1c2dc",
        "local_vmalle1": "0x1c2e8",
        "pending_register_install_dominators": [hex(v) for v in gates],
        "overapproximated_cfg_nodes": nb,
        "ttbr_reached_call_sites": [hex(v) for v in sites],
        "boot_tcr_literal": hex(literal),
        "boot_tcr_reachable_nodes": boot_nodes,
    }
