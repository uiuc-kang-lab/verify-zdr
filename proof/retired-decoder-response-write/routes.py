"""Checked interprocedural control flow with one stack origin for every call."""

from capstone.arm64 import ARM64_OP_MEM


def need(test, reason):
    if not test:
        raise ValueError(reason)


def text(i):
    return (i.mnemonic + " " + i.op_str).strip()


def expect(code, name, k, s):
    need(text(code[name][k]) == s, f"{name}+{k:#x}: expected {s}")


def sequence(code, name, k, lines):
    for j, s in enumerate(lines):
        expect(code, name, k + 4 * j, s)


def reg(i, op):
    return {"fp": "x29", "lr": "x30"}.get(i.reg_name(op.reg), i.reg_name(op.reg))


def width(i):
    if i.mnemonic.endswith("b"):
        return 1
    if i.mnemonic.endswith("h"):
        return 2
    return {"w": 4, "x": 8, "s": 4, "d": 8, "q": 16}[reg(i, i.operands[0])[0]] * (
        2 if i.mnemonic == "stp" else 1
    )


def branch(op):
    return op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b.")


def writes_reg(i, name):
    aliases = {"x29": {"fp", "x29"}, "sp": {"sp"}}.get(name, {name})
    return bool(aliases & {i.reg_name(r) for r in i.regs_access()[1]})


def assignments(code, name, register, expected, start=0):
    """Track every definition of a held address; include writes to its W alias.
    CMP aliases have no general-register destination. ABI-preserved roles
    survive the ordinary calls which are traversed independently.
    """
    names = {register, "w" + register[1:]}
    if register == "x29":
        names.add("fp")
    actual = set()
    for k, i in code[name].items():
        if k < start or i.mnemonic in ("cmp", "cmn", "ccmp", "ccmn", "tst"):
            continue
        if names & {i.reg_name(r) for r in i.regs_access()[1]}:
            actual.add(k)
    need(actual == set(expected), f"{name} changed the definitions of {register}")


def traverse(code, pcs, start, heap_free_edges, allowed, ceiling):
    """Loops visit a finite set of PC/SP/FP/return-SP states. The caller
    continuation uses the ordinary callee-return ABI. Every direct callee
    is independently visited. Memory-only copy/clear leaves are audited
    separately for every used length.
    """
    work = [(start, 0, 0, None, 0)]
    seen, edges, ends, traps, nonstack = set(), set(), set(), set(), set()
    nav = {p: n for n, p in pcs.items()}
    lowest_sp = lowest_store = 0
    while work:
        name, k, sp, fp, ret = state = work.pop()
        if state in seen:
            continue
        seen.add(state)
        need(-2048 <= sp <= 0 and k in code[name], "unknown stack or control state")
        ins = code[name][k]
        op = ins.mnemonic
        if name in ("copy", "clear"):
            need(k == 0 and sp == ret, "different bounded memory leaf")
            continue
        if op.startswith("st"):
            mem = next(a.mem for a in ins.operands if a.type == ARM64_OP_MEM)
            base = ins.reg_name(mem.base)
            if base in ("sp", "x29", "fp"):
                origin = sp if base == "sp" else fp
                need(origin is not None and not mem.index, "unbound direct stack write")
                lo = origin + mem.disp
                need(lo >= ceiling, "direct stack store overlaps retired suffix")
                lowest_store = min(lowest_store, lo)
            else:
                need((name, k) in allowed, "unclassified indirect store")
                nonstack.add((name, k))
        need(
            op not in ("dc", "br", "hvc", "smc"),
            "unclassified memory or control effect",
        )
        if writes_reg(ins, "sp"):
            if op in ("add", "sub") and ins.op_str.startswith("sp, sp, #"):
                sp += (1 if op == "add" else -1) * ins.operands[2].imm
            elif (
                op in ("ldp", "stp")
                and ins.writeback
                and ins.reg_name(ins.operands[2].mem.base) == "sp"
            ):
                sp += (
                    ins.operands[3].imm
                    if len(ins.operands) == 4
                    else ins.operands[2].mem.disp
                )
            else:
                raise ValueError("unrecognized SP update")
        if writes_reg(ins, "x29"):
            if ins.op_str == "x29, sp":
                fp = sp
            elif op == "add" and ins.op_str.startswith("x29, sp, #"):
                fp = sp + ins.operands[2].imm
            elif op == "ldp":
                fp = None
            else:
                raise ValueError("unrecognized FP update")
        lowest_sp = min(lowest_sp, sp)
        if op == "svc":
            need((name, k) in (("asm", 36), ("cp_c", 0xA0)), "unexpected kernel entry")
            traps.add((name, k))
        if op == "ret":
            need(sp == ret, "callee returned with wrong SP")
            if name == start:
                ends.add(k)
            continue
        if op == "blr":
            need((name, k) == ("classify", 0x64), "unresolved indirect call")
            edges.add((name, k, "decode_kind", sp))
            work.append(("decode_kind", 0, sp, None, sp))
        elif branch(op):
            dest = ins.operands[-1].imm
            local = dest - pcs[name]
            take, fall = heap_free_edges.get((name, k), (True, op != "b"))
            if take and local in code[name]:
                work.append((name, local, sp, fp, ret))
            elif take and dest in nav:
                need(op == "bl" or (op == "b" and sp == ret), "unproved external call")
                other = nav[dest]
                edges.add((name, k, other, sp))
                work.append((other, 0, sp, None, sp))
            elif take:
                need(
                    name in ("asm", "cp_c") and dest == 0xB8DDA8 and op == "b",
                    "unclassified external branch",
                )
                edges.add((name, k, "nonlocal_cancel", sp))
            if not fall:
                continue
        work.append((name, k + 4, sp, fp, ret))
    return dict(
        states=len(seen),
        minimum_sp=lowest_sp,
        lowest_direct_store=lowest_store,
        root_returns=sorted(map(hex, ends)),
        ordinary_calls=sorted([n, hex(k), t, v] for n, k, t, v in edges),
        traps=sorted([n, hex(k)] for n, k in traps),
        indirect_stores=sorted([n, hex(k)] for n, k in nonstack),
    )
