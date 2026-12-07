"""Track defined allocator data across each native function's ordinary control paths."""
from machine import successors, require
from capstone.arm64 import ARM64_OP_MEM, ARM64_OP_REG

PARAMETERS = {
    "drop": 1, "reset": 1, "clear": 3, "dealloc": 3, "rdl": 1, "free": 1,
    "libc_free": 1, "group": 2, "lock": 1, "unlock": 1, "unmap": 2,
    "vmwait": 0, "wait": 4, "errno": 0, "sysret": 1,
}
RESULTS = {"group": 2, "errno": 1, "sysret": 1, "unmap": 1}


def gpr(name):
    if name in ("lr", "x30", "w30"):
        return 30
    if name in ("fp", "x29", "w29"):
        return 29
    if name and name[0] in ("x", "w") and name[1:].isdecimal():
        return int(name[1:])
    return None


def defined_inputs(name, code, starts, effect):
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
            require(8 not in unknown and not ({0, 1} & unknown), "unbound syscall arguments")
            unknown.discard(0)
        elif any(a.type == ARM64_OP_MEM and i.reg_name(a.mem.base) == "sp" for a in i.operands):
            # A restore may return an original, otherwise unconstrained caller register.
            unknown |= defs
        elif unknown & uses:
            unknown |= defs
        else:
            unknown -= defs
        for dest in successors(code, i, starts):
            merged = at.get(dest, frozenset()) | unknown
            if dest not in at or merged != at[dest]:
                at[dest] = frozenset(merged)
                work.append(dest)
    require(used == indirect, "unvisited data address")
    return len(used)


def restored_abi(name, code, starts):
    """A matched spill/reload proof for X19..X30 at RET and external tail calls."""
    # A saved byte lane contains its original (register,byte) tag. A write
    # clears overwritten tags. Calls can only touch addresses below the active SP
    # or valid typed data (the allocator proof's own independent obligations).
    entries = {min(code): (0, set(range(19, 31)), {})}
    work = [min(code)]
    exits = set()
    while work:
        pc = work.pop()
        sp, prev, prev_slots = entries[pc]
        current, slots = set(prev), dict(prev_slots)
        i = code[pc]
        operands = i.operands
        data_regs = [gpr(i.reg_name(a.reg)) for a in operands if a.type == ARM64_OP_REG]
        stack = next((a.mem for a in operands if a.type == ARM64_OP_MEM
                      and i.reg_name(a.mem.base) == "sp"), None)
        if stack is not None:
            addr = sp + stack.disp
            for j, num in enumerate(data_regs):
                require(num is not None and i.reg_name(operands[j].reg) in
                        (f"x{num}", "fp", "lr"), "non-word save or restore")
                if i.mnemonic.startswith("st"):
                    for byte in range(8):
                        slot = addr+j*8+byte
                        if num in current:
                            slots[slot] = (num, byte)
                        else:
                            slots.pop(slot, None)
                else:
                    if all(slots.get(addr+j*8+byte) == (num, byte) for byte in range(8)):
                        current.add(num)
                    else:
                        current.discard(num)
            if i.writeback:
                sp += stack.disp if operands[-1].type == ARM64_OP_MEM else operands[-1].imm
        elif i.mnemonic == "svc":
            # Linux AArch64 returns the syscall result in X0; EL1 restores X30.
            current.discard(0)
        elif i.mnemonic not in ("cmp", "cmn", "ccmp", "ccmn", "tst"):
            for r in i.regs_access()[1]:
                current.discard(gpr(i.reg_name(r)))
        if i.mnemonic == "bl":
            current.discard(30)
        outgoing = successors(code, i, starts)
        if not outgoing and i.mnemonic != "brk":
            require(set(range(19,31)) <= current and sp == 0, f"unrestored call ABI in {name}")
            exits.add(pc)
        for q in outgoing:
            # A store in an exited stack frame cannot later justify its reload.
            live_slots = {k:v for k,v in slots.items() if k >= sp}
            if q in entries:
                old_sp, old_regs, old_slots = entries[q]
                require(sp == old_sp, "ambiguous local frame in " + name)
                merged = (sp, current & old_regs,
                          {k:v for k,v in live_slots.items() if old_slots.get(k) == v})
            else:
                merged = (sp, set(current), live_slots)
            if q not in entries or merged != entries[q]:
                entries[q] = merged
                work.append(q)
    return len(exits)
