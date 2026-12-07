"""Recover table arguments on ordinary direct calls to the linked Rust setter."""
import re
import struct


def table_arguments(ops, base, calls):
    predecessors = {off: set() for off in ops}
    for off, (mnemonic, operands) in ops.items():
        if mnemonic == "br":
            raise ValueError("unresolved jump in a registration caller")
        direct = mnemonic.startswith("b.") or mnemonic in ("b", "cbz", "cbnz", "tbz", "tbnz")
        if direct:
            target = int(operands.split("#")[-1], 16) - base
            if target in ops:
                predecessors[target].add(off)
        if mnemonic not in ("b", "br", "ret") and off + 4 in ops:
            predecessors[off + 4].add(off)

    def argument(call):
        pending = [(call, "x0")]
        seen = set()
        values = set()
        while pending:
            off, reg = pending.pop()
            if (off, reg) in seen:
                continue
            seen.add((off, reg))
            if off == 0 or not predecessors[off]:
                raise ValueError(f"unknown registration argument at {base+off:#x}")
            for prev in predecessors[off]:
                op, operands = ops[prev]
                args = operands.split(", ")
                if op == "adr" and args[0] == reg:
                    values.add(int(args[1][1:], 16))
                    continue
                if op == "mov" and args[0] == reg and re.fullmatch(r"x\d+", args[1]):
                    pending.append((prev, args[1]))
                    continue
                if op in ("svc", "hvc", "smc"):
                    raise ValueError("unresolved system-call clobber")
                if op in ("bl", "blr") and not 19 <= int(reg[1:]) <= 29:
                    raise ValueError(f"call clobbers {reg} at {base+prev:#x}")
                uses = re.search(rf"\b[wx]{reg[1:]}\b", operands)
                if uses:
                    read_only = op in ("cmp", "cmn", "tst", "ccmp", "cbz", "cbnz", "tbz", "tbnz", "blr")
                    plain_store = op in ("str", "stur", "stp", "strb", "strh") and operands.endswith("]")
                    single_dest = op in ("add", "sub", "mov", "ldr", "ldrb", "ldrh", "and", "orr", "eor", "csel", "ubfx")
                    source_only = single_dest and args[0] not in (reg, "w"+reg[1:]) and "]!" not in operands and "]," not in operands
                    if not (read_only or plain_store or source_only):
                        raise ValueError(f"unresolved {reg} at {base+prev:#x}: {op} {operands}")
                pending.append((prev, reg))
        if not values:
            raise ValueError("registration table unresolved")
        return values
    return {base+call: argument(call) for call in calls}


def verify(snapshot, data, loads, rows, setter, disassemble, read, decoders, initial_table):
    sites = set()
    for base, (flags, segment, _) in loads(data):
        if flags & 1:
            for offset in range(0, len(segment)-3, 4):
                word = struct.unpack_from("<I", segment, offset)[0]
                if word >> 26 in (0b100101, 0b000101):
                    imm = word & 0x3ffffff
                    delta = (imm ^ (1 << 25)) - (1 << 25)
                    if base + offset + 4*delta == setter:
                        sites.add(base + offset)
    resolved = {}
    control = False
    for row in rows:
        parts = row.split(maxsplit=3)
        if len(parts) != 4 or parts[2].lower() != "t":
            continue
        pc, size = [int(field, 16) for field in parts[:2]]
        calls = {site-pc for site in sites - resolved.keys() if pc <= site < pc+size}
        if calls:
            ops = disassemble(snapshot, pc, size)
            resolved.update(table_arguments(ops, pc, calls))
            for call in calls:
                if not control and ops.get(call-4, ("", ""))[0] == "adr" and ops[call-4][1].startswith("x0, "):
                    changed = dict(ops)
                    changed[call-4] = ("adr", f"x0, #{initial_table:#x}")
                    path = table_arguments(changed, pc, {call})[pc+call]
                    control = initial_table in path and any(
                        struct.unpack("<Q", read(table+8, 8))[0] not in decoders for table in path
                    )
    if not sites or resolved.keys() != sites:
        raise ValueError("unresolved direct setter transfer")
    tables = set.union(*resolved.values())
    for table in tables:
        if struct.unpack("<Q", read(table+8, 8))[0] not in decoders:
            raise ValueError("a direct setter call can register an unverified decoder")
    if not control:
        raise ValueError("missed a direct caller reinstalling the startup decoder")
    return {"startup_reset_control":"rejected", "direct_sites":len(sites), "registered_tables":sorted(hex(t) for t in tables)}
