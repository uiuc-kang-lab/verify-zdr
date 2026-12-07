"""Must-value and stack-slot analysis on the linked worker/stream call graph."""

from collections import deque
from dataclasses import dataclass

from capstone import CS_GRP_JUMP, CS_AC_WRITE
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG
from kv_lifetime_machine import require


@dataclass(frozen=True)
class Address:
    owner: str
    offset: int = 0


def locate(a, delta):
    return Address(a.owner, a.offset + delta) if isinstance(a, Address) else None


def name(r):
    return {"fp": "x29", "lr": "x30", "wsp": "sp"}.get(
        r, "x" + r[1:] if r.startswith("w") else r
    )


def width(r):
    return {"w": 4, "s": 4, "x": 8, "d": 8, "q": 16, "b": 1, "h": 2, "f": 8, "l": 8}[
        r[0]
    ]


def edges(code, pc):
    ins = code[pc]
    if ins.mnemonic == "ret":
        return []
    if ins.mnemonic in ("bl", "blr"):
        # Panic and allocation failure cannot normally return along the local edge.
        if ins.mnemonic == "bl" and ins.operands[0].imm in (
            0xB95330,
            0xB946C0,
            0xB905B0,
        ):
            return []
        return [pc + 4] if pc + 4 in code else []
    if ins.group(CS_GRP_JUMP):
        require(ins.operands[-1].type == ARM64_OP_IMM, "indirect jump in worker")
        exits = [ins.operands[-1].imm]
        if ins.mnemonic != "b":
            exits.append(pc + 4)
        return [x for x in exits if x in code]
    return [pc + 4] if pc + 4 in code else []


def path_to(code, start, end):
    answers = {end}
    while True:
        new = answers | {
            pc for pc in code if any(x in answers for x in edges(code, pc))
        }
        if new == answers:
            break
        answers = new
    seen, pending = set(), [start]
    while pending:
        pc = pending.pop()
        if pc in answers and pc not in seen:
            seen.add(pc)
            if pc != end:
                pending.extend(edges(code, pc))
    require(end in seen, "no path to checked cut")
    return seen


def def_sites(code, register, start, end):
    relevant = path_to(code, start, end)
    work, incoming = [start], {start: {None}}
    while work:
        pc = work.pop()
        if pc == end:
            continue
        ins = code[pc]
        writes = {name(ins.reg_name(r)) for r in ins.regs_access()[1]}
        if ins.mnemonic in ("bl", "blr"):
            writes.update("x" + str(i) for i in range(19))
        values = {pc} if register in writes else incoming[pc]
        for q in edges(code, pc):
            if q not in relevant:
                continue
            prior = incoming.get(q, set())
            if not values <= prior:
                incoming[q] = prior | values
                work.append(q)
    return incoming[end]


def operand(ins, i):
    a = ins.operands[i]
    if a.type == ARM64_OP_IMM:
        return a.imm << a.shift.value
    require(a.type == ARM64_OP_REG, "unexpected operand in address calculation")
    return ins.reg_name(a.reg)


def step(ins, state, slots, unknown_stores, calls, accept):
    old = state.copy()
    value = lambda o: (
        o if isinstance(o, int) else (0 if o in ("xzr", "wzr") else old.get(name(o)))
    )
    op, args = ins.mnemonic, ins.operands
    for r in ins.regs_access()[1]:
        state.pop(name(ins.reg_name(r)), None)

    def put(reg, v):
        if isinstance(v, Address) and reg.startswith("w"):
            return
        if isinstance(v, int):
            v %= 1 << (32 if reg.startswith("w") else 64)
        if v is not None:
            state[name(reg)] = v

    if op in ("bl", "blr"):
        target = args[0].imm if op == "bl" else None
        for i in (*range(19), 30):
            state.pop(f"x{i}", None)
        calls.add((ins.address, target))
        if ins.address == 0xB0F324 and target == 0xB899A4:
            state["x0"] = "accepted"
        if ins.address == 0xB899E8 and target == 0xB8DAB0:
            state["x0"] = "accepted"
        if (
            ins.address == 0xB899EC
            and target == 0xB86B54
            and old.get("x0") == "accepted"
        ):
            state["x0"] = "accepted"
        if accept and ins.address == 0xB0D1F0:
            require(
                (target, old.get("x0"), old.get("x8"))
                == (0xB0F2E8, Address("stack", 0x10294), Address("stack", 0x10350)),
                "listener accept arguments",
            )
            state[("cell", 0x10354)] = "accepted"
        return
    if op == "sxtw":
        v = value(operand(ins, 1))
        if v in ("listener", "accepted"):
            put(operand(ins, 0), v)
        elif isinstance(v, int):
            put(operand(ins, 0), (v % 2**32) - (2**32 if v % 2**32 >= 2**31 else 0))
        return
    if op in ("mov", "movz"):
        put(operand(ins, 0), value(operand(ins, 1)))
        return
    if op == "movk":
        r, cur, imm = operand(ins, 0), value(operand(ins, 0)), args[1]
        if isinstance(cur, int):
            put(r, (cur & ~(0xFFFF << imm.shift.value)) | (imm.imm << imm.shift.value))
        return
    if op in ("add", "sub"):
        a, b = value(operand(ins, 1)), value(operand(ins, 2))
        if isinstance(b, int):
            d = b if op == "add" else -b
            put(operand(ins, 0), a + d if isinstance(a, int) else locate(a, d))
        return
    if not (op.startswith(("ldr", "ldur", "ldp", "str", "stur", "stp"))):
        require(
            not op.startswith("st")
            and not any(
                a.type == ARM64_OP_MEM and a.access & CS_AC_WRITE for a in args
            ),
            "unmodeled explicit store",
        )
        return
    mem = next(a for a in args if a.type == ARM64_OP_MEM)
    base = ins.reg_name(mem.mem.base)
    address = locate(value(base), mem.mem.disp) if not mem.mem.index else None
    if ins.writeback:
        require(not mem.mem.index, "unexpected indexed writeback")
        put(
            base,
            locate(
                value(base),
                args[-1].imm if args[-1].type == ARM64_OP_IMM else mem.mem.disp,
            ),
        )
    n = 2 if op in ("ldp", "stp") else 1
    for i in range(n):
        reg = operand(ins, i)
        size = 1 if op.endswith("b") else 2 if op.endswith("h") else width(reg)
        if op.startswith("st"):
            if address is None:
                unknown_stores.add(ins.address)
            elif address.owner in ("socket", "borrow"):
                raise ValueError("store through borrowed stream")
            elif address.owner == "stack":
                for start, wl in slots.items():
                    if address.offset < start + wl and start < address.offset + size:
                        state.pop(("cell", start), None)
                        if (
                            address.offset == start
                            and size == wl
                            and value(reg) is not None
                        ):
                            state[("cell", start)] = value(reg)
        elif address == Address("listener") and size == 4:
            put(reg, "listener")
        elif address == Address("socket") and size == 4:
            put(reg, "accepted")
        elif address == Address("borrow") and size == 8:
            put(reg, Address("socket"))
        elif address and address.owner == "stack" and slots.get(address.offset) == size:
            put(reg, old.get(("cell", address.offset)))
        if address:
            address = locate(address, size)


def analyze(code, start, end, initial, slots, accept=False):
    relevant = path_to(code, start, end)
    entry = {start: initial}
    queue = deque([start])
    unknown = set()
    calls = set()
    while queue:
        pc = queue.popleft()
        if pc == end:
            continue
        state = entry[pc].copy()
        step(code[pc], state, slots, unknown, calls, accept)
        for nex in edges(code, pc):
            if nex not in relevant:
                continue
            if nex in entry:
                merged = {k: v for k, v in entry[nex].items() if state.get(k) == v}
                if merged == entry[nex]:
                    continue
                entry[nex] = merged
            else:
                entry[nex] = state.copy()
            queue.append(nex)
    return entry, unknown, calls
