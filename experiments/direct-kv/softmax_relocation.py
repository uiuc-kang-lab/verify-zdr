"""Check a control-flow simulation of the two linked, bounded softmax implementations."""

from collections import deque
import re

from kv_lifetime_machine import decoded

REGISTERS = {9: 11, 11: 9, 10: 12, 12: 10, 16: 17, 17: 16}
OLD_START, OLD_END = 0x29C, 0x470
NEW_START, NEW_END = 0x2BC, 0x48C


def require(ok, why):
    if not ok:
        raise ValueError(why)


def rename(text):
    return re.sub(
        r"\b([wx])(\d+)\b",
        lambda m: m[1] + str(REGISTERS.get(int(m[2]), int(m[2]))),
        text,
    )


def is_inf(i):
    return (
        i.mnemonic == "mov"
        and i.op_str == "w13, #0x7f800000"
        and int.from_bytes(i.bytes, "little") == 0x52AFF00D
    )


def target(i):
    return i.operands[-1].imm


def access13(i, idx):
    return any(i.reg_name(r) in ("w13", "x13") for r in i.regs_access()[idx])


def paired(a, b):
    require(
        a.mnemonic == b.mnemonic,
        f"softmax opcode mismatch {a.address:#x} {b.address:#x}: {a.mnemonic}/{b.mnemonic}",
    )
    left = int.from_bytes(a.bytes, "little")
    right = int.from_bytes(b.bytes, "little")
    if a.mnemonic.startswith("b."):
        require(
            not (left ^ right) & ~(0x7FFFF << 5),
            "different conditional branch predicate",
        )
        return
    expected = rename(a.op_str)
    if a.mnemonic == "ldr" and a.op_str in ("s4, [sp, #0x34]", "s4, [sp, #0x30]"):
        expected = a.op_str.replace("0x34", "0x2c").replace("0x30", "0x28")
        require(
            not (left ^ right) & ~(0xFFF << 10), "different FP spill load semantics"
        )
    else:
        # AArch64 GPR operand fields. Only a matching encoded register rename
        # may mask a changed bit. The typed disassembly independently checks
        # that no SIMD lane, condition, immediate or operand class changed.
        mask = 0
        for shift in (0, 5, 16):
            x, y = (left >> shift) & 31, (right >> shift) & 31
            if x != y and REGISTERS.get(x) == y:
                mask |= 31 << shift
        require(
            not (left ^ right) & ~mask,
            f"unmatched instruction bits at {a.address:#x}/{b.address:#x}",
        )
    require(
        expected == b.op_str,
        f"softmax operands differ at {a.address:#x}/{b.address:#x}: {expected} vs {b.op_str}",
    )
    for index in (0, 1):
        old = {rename(a.reg_name(r)) for r in a.regs_access()[index]}
        new = {b.reg_name(r) for r in b.regs_access()[index]}
        require(old == new, "instruction's implicit register effects differ")


def simulation(old, old_pc, new, new_pc):
    aa, bb = decoded(old, old_pc), decoded(new, new_pc)
    # The extra compiled outside guard skips softmax only when n is zero.
    g = bb[new_pc + 0x2B8]
    require(
        g.mnemonic == "cbz"
        and g.reg_name(g.operands[0].reg) == "x17"
        and target(g) == new_pc + NEW_END,
        "wrong outer length guard",
    )
    # At a synchronized instruction, equal compares both W13 contents. Known
    # records whether that side definitely has the infinity constant in W13.
    todo = deque([(old_pc + OLD_START, new_pc + NEW_START, False, False, False)])
    seen = set()
    pairs = set()
    unpaired = set()
    ends = 0
    written = set()
    while todo:
        la, rb, lk, rk, equal = state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        if la == old_pc + OLD_END and rb == new_pc + NEW_END:
            ends += 1
            continue
        require(
            old_pc + OLD_START <= la < old_pc + OLD_END
            and new_pc + NEW_START <= rb < new_pc + NEW_END,
            f"softmax control does not meet at exits: {la:#x}/{rb:#x}",
        )
        a, b = aa[la], bb[rb]
        # Unconditional trampolines and the hoisted/reloaded infinity MOV are
        # the only unpaired instructions. Their exact encodings preserve flags.
        if int.from_bytes(a.bytes, "little") == 0xD503201F:
            unpaired.add(("old", la))
            todo.append((la + 4, rb, lk, rk, equal))
            continue
        if int.from_bytes(b.bytes, "little") == 0xD503201F:
            unpaired.add(("new", rb))
            todo.append((la, rb + 4, lk, rk, equal))
            continue
        if a.mnemonic == "b":
            require(
                int.from_bytes(a.bytes, "little") >> 26 == 5, "old trampoline encoding"
            )
            unpaired.add(("old", la))
            todo.append((target(a), rb, lk, rk, equal))
            continue
        if b.mnemonic == "b":
            require(
                int.from_bytes(b.bytes, "little") >> 26 == 5, "new trampoline encoding"
            )
            unpaired.add(("new", rb))
            todo.append((la, target(b), lk, rk, equal))
            continue
        if is_inf(a):
            unpaired.add(("old", la))
            todo.append((la + 4, rb, True, rk, rk))
            continue
        if is_inf(b):
            unpaired.add(("new", rb))
            todo.append((la, rb + 4, lk, True, lk))
            continue
        paired(a, b)
        pairs.add((la, rb))
        written.update(b.reg_name(r) for r in b.regs_access()[1])
        if access13(a, 0):
            require(equal or (lk and rk), f"unmatched W13 used at {la:#x}/{rb:#x}")
        if access13(a, 1):
            lk = rk = False
            equal = True
        if a.mnemonic.startswith("b."):
            todo.append((target(a), target(b), lk, rk, equal))
        todo.append((la + 4, rb + 4, lk, rk, equal))
    # A one-sided closed loop of stuttering steps could invalidate termination.
    # Each such jump/MOV sequence must reach a paired instruction or the exit.
    for role, pc in unpaired:
        table, end = (aa, old_pc + OLD_END) if role == "old" else (bb, new_pc + NEW_END)
        visited = set()
        while (role, pc) in unpaired:
            require(pc not in visited, "nonterminating unmatched cycle")
            visited.add(pc)
            i = table[pc]
            pc = target(i) if i.mnemonic == "b" else pc + 4
        require(
            pc == end or any(p[0 if role == "old" else 1] == pc for p in pairs),
            "unclosed unmatched path",
        )
    require(ends > 0, "softmax exit unreachable")
    require(
        {pc for pc in range(old_pc + OLD_START, old_pc + OLD_END, 4)}
        == {a for a, _ in pairs} | {pc for side, pc in unpaired if side == "old"},
        "unseen old softmax word",
    )
    require(
        {pc for pc in range(new_pc + NEW_START, new_pc + NEW_END, 4)}
        == {b for _, b in pairs} | {pc for side, pc in unpaired if side == "new"},
        "unseen new softmax word",
    )
    return {
        "paired_instruction_sites": len(pairs),
        "reachable_product_states": len(seen),
        "old_words": (OLD_END - OLD_START) // 4,
        "candidate_words": (NEW_END - NEW_START) // 4,
        "paired_conditional_sites": sum(
            aa[a].mnemonic.startswith("b.") for a, _ in pairs
        ),
        "unpaired_stores_or_fp_ops": 0,
        "all_exits_simulated": True,
        "capstone_reported_register_writes": sorted(written),
        "old_and_new_stutters": sorted(
            f"{side}+{pc - (old_pc if side == 'old' else new_pc):#x}"
            for side, pc in unpaired
        ),
    }
