"""Carry every normal last-step stack path in one service-caller coordinate."""

from capstone.arm64 import ARM64_OP_MEM
from check_writes import expect, integration, local, require
from kv_lifetime_machine import register, width
from native_profile import symbol_at
from session_bridge import graph, syscall_slice
from session_lifetime import frame_register

# Each delta is relative to the SP with which serve calls bounded chat.
GEN_SP = -368
CHAT_SP = -208
SUFFIX = (GEN_SP - 8280, GEN_SP - 112)


def is_branch(op):
    return op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b.")


def store_width(i):
    if i.mnemonic.endswith("b"):
        return 1
    if i.mnemonic.endswith("h"):
        return 2
    return width(register(i, i.operands[0])) * (2 if i.mnemonic == "stp" else 1)


def rooted(code, pcs, table, root, initial_sp, initial_fp, caller_sp):
    work = [(root[0], root[1], initial_sp, initial_fp, caller_sp)]
    names = {pc: n for n, pc in pcs.items()}
    seen, direct, addresses, failures, repeated, returns = (
        set(),
        [],
        [],
        set(),
        set(),
        set(),
    )
    lowest = initial_sp
    while work:
        name, k, sp, fp, saved = state = work.pop()
        if state in seen:
            continue
        seen.add(state)
        require(
            k in code[name] and -1200 <= sp <= 0, "unknown terminal instruction or SP"
        )
        i = code[name][k]
        op = i.mnemonic
        if op.startswith("st"):
            mem = next(a.mem for a in i.operands if a.type == ARM64_OP_MEM)
            base = i.reg_name(mem.base)
            if base in ("sp", "fp", "x29"):
                origin = sp if base == "sp" else fp
                require(
                    origin is not None and not mem.index, "unbound direct stack store"
                )
                start = origin + mem.disp
                require(start >= SUFFIX[1], "stack store reaches retired interval")
                direct.append((start, start + store_width(i)))
        # Inspect fixed stack addresses explicitly formed for non-SP destinations.
        if op in ("mov", "add", "sub") and len(i.operands) >= 2:
            operands = i.op_str.split(", ")
            if operands[1] in ("sp", "x29") and operands[0] not in ("sp", "x29"):
                base = sp if operands[1] == "sp" else fp
                require(base is not None, "unbound address-producing FP")
                if len(operands) == 2 or operands[2].startswith("#"):
                    delta = 0 if len(operands) == 2 else i.operands[2].imm
                    v = base + (-delta if op == "sub" else delta)
                    require(
                        v >= SUFFIX[1], "formed stack pointer reaches retired interval"
                    )
                    addresses.append(v)
                else:
                    raise ValueError("unclassified computed stack base")
        if frame_register(i, "sp"):
            if op in ("add", "sub") and i.op_str.startswith("sp, sp, #"):
                sp += (1 if op == "add" else -1) * i.operands[2].imm
            elif (
                op in ("ldp", "stp")
                and i.writeback
                and i.reg_name(i.operands[2].mem.base) == "sp"
            ):
                sp += (
                    i.operands[3].imm
                    if len(i.operands) == 4
                    else i.operands[2].mem.disp
                )
            else:
                raise ValueError("unsupported stack update")
        lowest = min(lowest, sp)
        if frame_register(i, "fp"):
            if op == "ldp":
                fp = None
            elif i.op_str == "x29, sp":
                fp = sp
            elif op == "add" and i.op_str.startswith("x29, sp, #"):
                fp = sp + i.operands[2].imm
            else:
                raise ValueError("unsupported FP update")
        if op == "ret":
            require(sp == saved, "return restores incorrect SP")
            if name == root[0]:
                returns.add(k)
            continue
        require(op not in ("blr", "br"), "unsupported terminal indirect branch")
        if is_branch(op):
            dest = i.operands[-1].imm
            if pcs[name] <= dest < pcs[name] + len(code[name]) * 4:
                work.append((name, dest - pcs[name], sp, fp, saved))
            elif dest == pcs["model_step"] and name == "generate":
                require(k in (0x22C, 0x2F4), "unexpected further decoder attempt")
                repeated.add(k)
                continue
            elif dest in names and names[dest] != "slice_fail":
                require(
                    op in ("bl", "b") and (op != "b" or sp == saved),
                    "unknown external edge",
                )
                work.append((names[dest], 0, sp, None, sp))
            else:
                require(
                    any(
                        off == 0
                        and (
                            "panic" in n
                            or "slice_index_fail" in n
                            or (name in ("cp_asm", "cp_c") and "cancel" in n)
                        )
                        for n, off in symbol_at(table, dest)
                    ),
                    "unclassified nonreturn",
                )
                failures.add((name, hex(k)))
                if op in ("bl", "b"):
                    continue
            if op == "b":
                continue
        work.append((name, k + 4, sp, fp, saved))
    require(
        returns == ({0x148} if root[0] == "generate" else {0x260}),
        "expected final RET missing",
    )
    return {
        "states": len(seen),
        "minimum_sp": lowest,
        "lowest_direct_stack_write": min(a for a, _ in direct),
        "lowest_formed_stack_address": min(addresses),
        "next_step_cutpoints": list(map(hex, sorted(repeated))),
        "exceptional_cutpoints": sorted(map(list, failures)),
        "ret": hex(min(returns)),
    }


def bridge(raw, entries, image, table):
    # This independent, previously checked traversal binds the pollfd/timeout
    # and TLS writes, checks both cancellation paths, and rejects unknown calls.
    shared = graph(raw, entries, image)
    pcs = {n: int(e["pc"], 16) for n, e in entries.items()}
    pcs["cp_asm"] = syscall_slice(raw, entries)
    raw = {
        **raw,
        "cp_asm": integration.native.elf._linked_data(image, pcs["cp_asm"], 48, 5),
    }
    code = {n: local(b, pcs[n]) for n, b in raw.items()}
    expect(code["generate"], 0, "sub sp, sp, #0xa0")
    expect(code["chat_bounded"], 0, "sub sp, sp, #0xd0")
    roots = {}
    for name, k, sp, fp, ret in [
        ("generate", 0x230, GEN_SP, GEN_SP + 64, CHAT_SP),
        ("generate", 0x2F8, GEN_SP, GEN_SP + 64, CHAT_SP),
        ("chat_bounded", 0x368, CHAT_SP, CHAT_SP + 112, 0),
    ]:
        roots[f"{name}+{k:#x}"] = rooted(code, pcs, table, (name, k), sp, fp, ret)
    return {"joint_original_graph": shared, "public_chat_roots": roots}
