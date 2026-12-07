"""Register provenance for the linked allocator, extending the frozen free-side analysis."""
from capstone.arm64 import ARM64_OP_MEM, ARM64_OP_REG
from machine import require, sequence
from origins import gpr, PARAMETERS as FREE_INPUTS, RESULTS as FREE_RESULTS

PARAMETERS = FREE_INPUTS | {"malloc":1, "slot":2, "meta":0, "map":6, "protect":3, "copy":3}
RESULTS = FREE_RESULTS | {"malloc":1, "slot":1, "meta":1, "map":1, "protect":1, "copy":1}


def defined_inputs(name, code, starts, effect, successors):
    # 'unknown' is a may-set, initially every unrelated incoming GP register.
    # All GP inputs to an address, including index, must be independent of these.
    # Loads from initialized allocator/owner data may introduce typed pointer
    # values under the separately stated metadata invariant. This pass does not
    # establish that pointer arithmetic is in-bounds for arbitrary metadata.
    first = min(code)
    at = {first: frozenset(range(PARAMETERS[name], 31))}
    work = [first]
    indirect = set(effect["indirect"])
    call = {pc: callee for pc, callee, _ in effect["calls"]}
    used = set()
    while work:
        pc = work.pop()
        i = code[pc]
        unknown = set(at[pc])
        reads, writes = i.regs_access()
        uses = {gpr(i.reg_name(r)) for r in reads} - {None}
        defs = {gpr(i.reg_name(r)) for r in writes} - {None}
        # Several Capstone aliases list the destination as an extra implicit input.
        # These ordinary A64 register-result forms overwrite the destination. Every
        # data register they actually read is explicit after it (including self-use).
        if i.mnemonic in {"add", "adr", "adrp", "and", "ands", "csel", "lsl", "lsr",
                          "madd", "mov", "mrs", "mul", "neg", "orr", "sbfiz", "sub",
                          "subs", "sxtb", "sxtw", "ubfiz", "ubfx"}:
            uses = {gpr(i.reg_name(a.reg)) for a in i.operands[1:]
                    if a.type == ARM64_OP_REG} - {None}
        if i.mnemonic == "ret" and RESULTS.get(name):
            require(not (set(range(RESULTS[name])) & unknown), "unbound result for " + name)
        if i.mnemonic in ("cmp", "cmn", "ccmp", "ccmn", "tst"):
            defs.clear()
        if pc in indirect:
            base = next(a.mem for a in i.operands if a.type == ARM64_OP_MEM)
            addr = {gpr(i.reg_name(r)) for r in (base.base, base.index)} - {None}
            require(not (addr & unknown), f"unbound store address at {pc:#x}")
            used.add(pc)
        if pc in call:
            callee = call[pc]
            require(not (set(range(PARAMETERS[callee])) & unknown),
                    f"unbound {callee} argument at {pc:#x}")
            unknown.update(range(19))
            unknown -= set(range(RESULTS.get(callee, 0)))
        elif i.mnemonic == "svc":
            # The Linux interfaces here are brk, mmap and mprotect. Unlike the
            # frozen free-side pass, brk consumes just one initialized argument.
            if pc in (0xB87874, 0xB87900, 0xB87920):
                args = {0, 8}
            elif pc == 0xB897F4:
                args = {0, 1, 2, 3, 4, 5, 8}
            else:
                require(pc == 0xB89898, "unknown allocation syscall")
                args = {0, 1, 2, 8}
            require(not (args & unknown), f"unbound syscall argument at {pc:#x}")
            unknown.discard(0)
        elif any(a.type == ARM64_OP_MEM and i.reg_name(a.mem.base) == "sp" for a in i.operands):
            # A restore may return an original, otherwise unconstrained caller register.
            unknown |= defs
        elif unknown & uses:
            unknown |= defs
        else:
            unknown -= defs
        if name=="map" and pc==0xB89850:
            require(not ({1, 5} & at[pc]), "unbound MAP_FIXED save")
        if name=="map" and pc==0xB89858:
            sequence(code, 0xB89850, ["stp x1, x5, [sp, #0x30]", "bl #0xb8f7a0",
                     "ldp x1, x5, [sp, #0x30]"], "MAP_FIXED save/restore")
            unknown -= {1, 5}
        for dest in successors(code, i, starts):
            merged = at.get(dest, frozenset()) | unknown
            if dest not in at or merged != at[dest]:
                at[dest] = frozenset(merged)
                work.append(dest)
    require(used == indirect, "unvisited data address")
    return len(used)
