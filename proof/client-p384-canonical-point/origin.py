"""Bind the accepted profile's DER slice, result object and frame to the native entry ABI."""

import capstone
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG
from triton import MemoryAccess

from binding import Calls
from profile import DER_RETURN, PROFILE

LOCAL_SIZE = 912
SAVE_SIZE = 96
FIRST_CALL = 0x523A1C

# A scalar value's origin and byte displacement. DER length is a value, not a pointer.
FRAME = ("frame", 0)
DER = ("der", 0)
SIZE = ("der_length", 0)
RESULT = ("profile_result", 0)
CALLEES = {
    0x523A1C: (0x51F764, {"x0": DER, "x1": SIZE, "x8": ("frame", 640)}),  # decode
    0x523A6C: (
        0x51F1C0,
        {"x0": DER, "x1": SIZE, "x2": ("frame", 32), "x8": ("frame", 640)},
    ),  # read_fields
    0x523C34: (0x51F8BC, {"x0": DER, "x1": SIZE, "x2": ("frame", 368)}),  # p384_key
    0x523C50: (0x52294C, {"x0": ("frame", 640), "x1": DER, "x2": SIZE}),  # SEQUENCE
    0x523C70: (0x52294C, {"x0": ("frame", 640), "x1": DER, "x2": SIZE}),  # BIT STRING
}


def register(ins, number):
    name = ins.reg_name(number)
    if name in ("fp", "lr", "wsp"):
        return {"fp": "x29", "lr": "x30", "wsp": "sp"}[name]
    if name.startswith("w") and name[1:].isdigit():
        return "x" + name[1:]
    return name


def prologue(code, solver):
    machine = Calls(code)
    machine.t.setSolver(solver)
    entry = machine.reg("sp", 0x16001000, True)
    der = machine.reg("x0", 0x17000000, True)
    length = machine.reg("x1", 700, True)
    result = machine.reg("x8", 0x18000000, True)
    saved = {i: machine.reg(f"x{i}", 0x19000000 + i * 8, True) for i in range(19, 31)}
    a = machine.a
    frame = entry - LOCAL_SIZE - SAVE_SIZE
    machine.domain += [
        (entry & 15) == 0,
        a.bvuge(entry, a.bv(LOCAL_SIZE + SAVE_SIZE, 64)),
        a.bvugt(result + 496, result),
        a.bvugt(der + length, der),
    ]
    for left, right, other, end in (
        (frame, entry, der, der + length),
        (frame, entry, result, result + 496),
        (der, der + length, result, result + 496),
    ):
        machine.domain.append(a.lor([a.bvule(right, other), a.bvule(end, left)]))
    machine.start(PROFILE)
    machine.until(FIRST_CALL)
    if machine.visited != list(range(PROFILE, FIRST_CALL, 4)) or machine.reads:
        raise ValueError("unexpected certificate profile prologue")
    machine.check(
        machine.reg("sp") == frame,
        machine.reg("x29") == frame + LOCAL_SIZE,
        machine.reg("x19") == result,
        machine.reg("x20") == length,
        machine.reg("x21") == der,
        machine.reg("x0") == der,
        machine.reg("x1") == length,
        machine.reg("x8") == frame + 640,
    )

    # Each saved register has its own original symbolic value. Verify every store
    # covers only the 96-byte save area and each subsequent LDP has its paired value.
    for address, n in machine.writes:
        offset = address.evaluate() - frame.evaluate()
        if not LOCAL_SIZE <= offset <= LOCAL_SIZE + SAVE_SIZE - n:
            raise ValueError("prologue store outside the register save area")
        machine.check(address == frame + offset)
    order = (29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19)
    for index, number in enumerate(order):
        slot = frame.evaluate() + LOCAL_SIZE + 8 * index
        machine.check(machine.t.getMemoryAst(MemoryAccess(slot, 8)) == saved[number])
    return len(machine.visited)


def prefix_cfg(profile_bytes):
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    instructions = {i.address: i for i in decoder.disasm(profile_bytes, PROFILE)}
    if len(instructions) * 4 != len(profile_bytes):
        raise ValueError("partial certificate-profile disassembly")
    graph = {}
    for pc, ins in instructions.items():
        op = ins.mnemonic
        if op == "b":
            targets = (ins.operands[0].imm,)
        elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            targets = (pc + 4, ins.operands[-1].imm)
        elif op == "ret":
            targets = ()
        elif op == "bl" or not (ins.group(capstone.CS_GRP_JUMP) or ins.group(capstone.CS_GRP_CALL)):
            targets = (pc + 4,)
        else:
            raise ValueError("unsupported certificate-profile control flow")
        graph[pc] = targets
    # Even panic BLs are conservatively allowed to return here. Only PCs that
    # can lead to the DER return contribute a state at that cut.
    live = {DER_RETURN}
    while True:
        found = live | {pc for pc, successors in graph.items() if any(dst in live for dst in successors)}
        if found == live:
            break
        live = found
    return instructions, {pc: [dst for dst in graph[pc] if dst in live] for pc in live}


def check_store(ins, values):
    operands = ins.operands
    memory = operands[-1]
    count = 2 if ins.mnemonic == "stp" else 1
    if (
        ins.mnemonic not in ("stp", "str", "stur")
        or len(operands) != count + 1
        or ins.writeback
        or memory.type != ARM64_OP_MEM
        or memory.mem.index
        or memory.shift.value
        or any(op.type != ARM64_OP_REG for op in operands[:-1])
    ):
        raise ValueError("unsupported store before the BIT STRING return")
    pointer = values.get(register(ins, memory.mem.base))
    widths = {"q": 16, "x": 8, "w": 4}
    width = sum(widths[ins.reg_name(op.reg)[0]] for op in operands[:-1])
    if (
        not pointer
        or pointer[0] != "frame"
        or not 0 <= pointer[1] + memory.mem.disp <= LOCAL_SIZE - width
    ):
        raise ValueError(f"store outside the profile frame at {ins.address:#x}")


def verify_origin(code, profile_bytes, solver):
    """Verify entry-to-cut register origins, named helper ABI and all direct store destinations."""
    if bytes(profile_bytes) != b"".join(
        code[pc] for pc in range(PROFILE, PROFILE + len(profile_bytes), 4)
    ):
        raise ValueError("profile origin and downstream cuts have different bytes")
    steps = prologue(code, solver)
    instructions, graph = prefix_cfg(profile_bytes)
    fixed = {"sp": FRAME, "x19": RESULT, "x20": SIZE, "x21": DER}
    states = {
        FIRST_CALL: {**fixed, "x0": DER, "x1": SIZE, "x8": ("frame", 640), "x29": ("frame", LOCAL_SIZE)}
    }
    work = [FIRST_CALL]
    stores, calls = set(), set()
    while work:
        pc = work.pop()
        before = states[pc]
        if any(before.get(reg) != value for reg, value in fixed.items()):
            raise ValueError(f"changed frame or entry arguments at {pc:#x}")
        if pc == DER_RETURN:
            continue
        ins = instructions[pc]
        operands = ins.operands
        # The selected prefix contains only ordinary loads, direct stores,
        # integer arithmetic and direct control flow. Reject exotic operations
        # (including atomics) instead of implicitly treating them as read-only.
        allowed = {
            "add",
            "b",
            "bl",
            "cbz",
            "cmp",
            "ldp",
            "ldr",
            "ldrb",
            "ldrsb",
            "ldur",
            "mov",
            "stp",
            "str",
            "stur",
            "subs",
            "tbnz",
            "tbz",
        }
        if ins.mnemonic not in allowed and not ins.mnemonic.startswith("b."):
            raise ValueError(f"unmodeled profile prefix instruction at {pc:#x}")
        if ins.mnemonic.startswith("st"):
            check_store(ins, before)
            stores.add(pc)
        # Only full 64-bit MOV/ADD-immediate propagates a known location. Any
        # write to its W alias invalidates a previously known X value.
        after = dict(before)
        for reg in ins.regs_access()[1]:
            after.pop(register(ins, reg), None)
        if ins.mnemonic == "bl":
            expected_target, expected_args = CALLEES[pc]
            if operands[0].imm != expected_target or any(
                before.get(r) != v for r, v in expected_args.items()
            ):
                raise ValueError(f"different typed helper arguments or target at {pc:#x}")
            calls.add(pc)
            for reg in (*range(19), 30):
                after.pop(f"x{reg}", None)
        elif (
            ins.mnemonic in ("mov", "add")
            and operands[0].type == ARM64_OP_REG
            and operands[1].type == ARM64_OP_REG
            and ins.reg_name(operands[0].reg).startswith(("x", "sp"))
            and ins.reg_name(operands[1].reg).startswith(("x", "sp"))
        ):
            src = before.get(register(ins, operands[1].reg))
            if src and (ins.mnemonic == "mov" or operands[2].type == ARM64_OP_IMM):
                displacement = 0 if ins.mnemonic == "mov" else operands[2].imm << operands[2].shift.value
                after[register(ins, operands[0].reg)] = (src[0], src[1] + displacement)
        for dst in graph[pc]:
            if dst < FIRST_CALL:
                raise ValueError("profile prefix reenters the native prologue")
            merged = (
                after
                if dst not in states
                else {k: v for k, v in states[dst].items() if after.get(k) == v}
            )
            if states.get(dst) != merged:
                states[dst] = merged
                work.append(dst)
    if DER_RETURN not in states or calls != set(CALLEES):
        raise ValueError("unreached DER cut or helper missing from the entry proof")
    return {
        "prologue_instructions": steps,
        "prefix_instructions": len(states) - 1,
        "local_frame_bytes": LOCAL_SIZE,
        "saved_register_bytes": SAVE_SIZE,
        "prefix_store_instructions": len(stores),
        "calls": [hex(pc) for pc in sorted(calls)],
        "cut": hex(DER_RETURN),
        "registers": {
            "x19": "entry X8 result",
            "x20": "entry X1 DER length",
            "x21": "entry X0 DER bytes",
            "sp": "entry SP - 1008",
        },
    }
