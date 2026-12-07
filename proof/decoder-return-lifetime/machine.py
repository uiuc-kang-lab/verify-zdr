"""Interprocedural SP footprints over the ordinary exits of the two ARM64 binaries."""
from collections import defaultdict
import hashlib
import struct

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def part(image, pc, size, flags=5):
    offset = struct.unpack_from("<Q", image, 32)[0]
    width, count = struct.unpack_from("<HH", image, 54)
    matches = []
    for index in range(count):
        typ, perm, pos, va, _, n, _, _ = struct.unpack_from(
            "<IIQQQQQQ", image, offset + index * width
        )
        if typ == 1 and perm == flags and va <= pc and pc + size <= va + n:
            matches.append(image[pos + pc - va:pos + pc - va + size])
    require(len(matches) == 1, "selected ELF segment")
    return matches[0]


def decode(data, pc):
    cs = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    cs.detail = True
    nodes = {i.address: i for i in cs.disasm(data, pc)}
    require(len(nodes) * 4 == len(data), "partial ARM64 decode")
    return nodes


def text(i):
    return (i.mnemonic + " " + i.op_str).strip()


def sequence(code, start, instructions, reason):
    actual = [text(code[start + k * 4]) for k in range(len(instructions))]
    require(actual == instructions, reason)


# Start and size come from the linked symbol catalog. Three four-byte wrappers tail-call free.
REGIONS = {
    "drop": (0xB0C41C, 652), "reset": (0xB3F660, 84),
    "clear": (0xB8D3B0, 260), "dealloc": (0xB0F1D8, 4),
    "rdl": (0xB5AD9C, 4), "free": (0xB86E18, 4),
    "libc_free": (0xB873B4, 860), "group": (0xB86F04, 1200),
    "lock": (0xB8D93C, 280), "unlock": (0xB8DA54, 92),
    "unmap": (0xB89938, 56), "vmwait": (0xB8F7A0, 64),
    "wait": (0xB8DC88, 184), "errno": (0xB86804, 12),
    "sysret": (0xB86B54, 60),
}


def successors(code, i, starts):
    pc, op = i.address, i.mnemonic
    if op == "ret" or op == "brk":
        return []
    if op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b."):
        target = i.operands[-1].imm
        if op == "bl":
            require(target in starts, f"unresolved call at {pc:#x}")
            return [pc + 4]
        if op == "b" and target not in code:
            require(target in starts, f"unresolved tail at {pc:#x}")
            return []
        require(target in code, f"external conditional at {pc:#x}")
        return [target] if op == "b" else [target, pc + 4]
    require(op not in ("br", "blr", "eret", "hvc", "smc"), "unclassified control effect")
    return [pc + 4]


def reg(i, op):
    return {"fp": "x29", "lr": "x30"}.get(i.reg_name(op.reg), i.reg_name(op.reg))


def footprint(name, code, starts):
    start = min(code)
    succ = {pc: successors(code, i, starts) for pc, i in code.items()}
    reverse = defaultdict(set)
    work = []
    for pc, outs in succ.items():
        for dest in outs:
            require(dest in code, "missing local successor")
            reverse[dest].add(pc)
        if not outs and code[pc].mnemonic != "brk":
            work.append(pc)
    normal = set()
    while work:
        pc = work.pop()
        if pc not in normal:
            normal.add(pc)
            work.extend(reverse[pc])
    # Removing prefixes ending exclusively in BRK is valid for ordinarily returning calls.
    work = [(start, 0)]
    states = set()
    calls = set()
    indirect = set()
    syscalls = set()
    direct = []
    while work:
        pc, sp = state = work.pop()
        if pc not in normal or state in states:
            continue
        require(-512 <= sp <= 0, "unexpected local frame depth")
        states.add(state)
        i = code[pc]
        op, args = i.mnemonic, i.operands
        mem = [a for a in args if a.type == ARM64_OP_MEM]
        if mem:
            require(len(mem) == 1, "multiple addresses")
            m = mem[0].mem
            base = i.reg_name(m.base)
            require(base not in ("fp", "x29") and i.reg_name(m.index) not in ("sp", "fp", "x29"),
                    "untracked stack alias")
            if base == "sp":
                require(not m.index and op.startswith(("st", "ld")), "stack addressing")
                pre = i.writeback and args[-1].type == ARM64_OP_MEM
                post = i.writeback and args[-1].type == ARM64_OP_IMM
                require(not i.writeback or (pre or post), "stack update")
                address = sp + m.disp
                if pre:
                    sp += m.disp
                width = {"x": 8, "w": 4}[reg(i, args[0])[0]] * (2 if op in ("stp", "ldp") else 1)
                require(sp <= address and address + width <= 0, "out-of-frame stack operand")
                if op.startswith("st"):
                    direct.append(address)
                if post:
                    sp += args[-1].imm
            elif op.startswith("st"):
                indirect.add(pc)
            else:
                require(op.startswith("ld"), "unclassified memory operation")
        # None of these functions takes/publishes a stack-derived data pointer. FP is saved,
        # set and restored only. The two owner descriptors are supplied by the caller.
        reads, writes = i.regs_access()
        special = {i.reg_name(r) for r in reads + writes} & {"sp", "fp", "x29"}
        if special:
            stack_op = bool(mem and i.reg_name(mem[0].mem.base) == "sp")
            require(stack_op or text(i) == "mov x29, sp", "escaped stack address")
            if stack_op:
                require(i.mnemonic in ("str", "ldr", "ldp", "stp"), "stack use")
                require(all(reg(i, a) not in ("sp", "wsp") for a in args if a.type == ARM64_OP_REG),
                        "stack pointer used as data")
        if op == "bl" or (op == "b" and not succ[pc]):
            target = args[-1].imm
            require(op != "b" or sp == 0, "tail left a live private frame")
            calls.add((pc, starts[target], sp))
        if op == "ret":
            require(sp == 0 and not args, "failed ABI stack restore")
        if op == "svc":
            require(i.op_str == "#0", "unexpected supervisor trap")
            syscalls.add(pc)
        if op == "dc":
            require(name == "clear" and i.op_str == "zva, x3", "unknown bulk write")
        work.extend((q, sp) for q in succ[pc])
    require(any(code[pc].mnemonic in ("b", "ret") and not succ[pc] for pc, _ in states),
            "no ordinary exit")
    return {"states": len(states), "direct_min": min([0] + direct),
            "calls": sorted(calls), "indirect": sorted(indirect), "syscalls": sorted(syscalls)}


def max_depth(functions, entry, remaining):
    """Induct over remaining physical groups at the sole recursive call."""
    record = functions[entry]
    depth = -record["direct_min"]
    for pc, name, sp in record["calls"]:
        if name == entry:
            require(entry == "group" and pc == 0xB87304, "unrecognized recursion")
            if remaining == 1:
                continue
            depth = max(depth, -sp + max_depth(functions, name, remaining - 1))
        else:
            depth = max(depth, -sp + max_depth(functions, name, remaining))
    return depth
