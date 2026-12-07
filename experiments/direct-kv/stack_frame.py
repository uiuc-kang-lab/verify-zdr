"""Bound the decoder's own frame across its decoded local control graph."""

from collections import deque
from capstone import CS_GRP_CALL, CS_GRP_JUMP, CS_GRP_RET, CS_GRP_INT
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG, ARM64_SFT_LSL


def frame(code, entry):
    pending = deque([(entry, 0)])
    depths = {}
    changes = {}
    returns = set()
    escapes = set()
    while pending:
        pc, depth = pending.popleft()
        if pc in depths:
            if depths[pc] != depth:
                raise ValueError("inconsistent stack depth at caller join")
            continue
        ins = code.get(pc)
        if ins is None:
            escapes.add(pc)
            continue
        depths[pc] = depth
        args = ins.operands
        current = depth
        # Capstone includes writeback to SP in the written-register list.
        written = {ins.reg_name(r) for r in ins.regs_access()[1]}
        if "wsp" in written:
            raise ValueError("narrowed native stack pointer")
        if "sp" in written:
            if ins.mnemonic in ("add", "sub") and len(args) == 3:
                if not (
                    args[0].type == args[1].type == ARM64_OP_REG
                    and all(ins.reg_name(x.reg) == "sp" for x in args[:2])
                    and args[2].type == ARM64_OP_IMM
                    and args[2].shift.type in (0, ARM64_SFT_LSL)
                ):
                    raise ValueError("unsupported stack adjustment")
                n = args[2].imm << args[2].shift.value
                current += n if ins.mnemonic == "sub" else -n
            elif ins.mnemonic in ("stp", "ldp", "str", "ldr") and ins.writeback:
                mi = 2 if ins.mnemonic in ("stp", "ldp") else 1
                mem = args[mi]
                if (
                    mem.type != ARM64_OP_MEM
                    or ins.reg_name(mem.mem.base) != "sp"
                    or mem.mem.index
                ):
                    raise ValueError("unsupported stack writeback")
                offset = mem.mem.disp
                if len(args) > mi + 1:
                    if offset or args[-1].type != ARM64_OP_IMM:
                        raise ValueError("unsupported stack postincrement")
                    offset = args[-1].imm
                current -= offset
            else:
                raise ValueError("unrecognized native SP writer")
            if current < 0 or current % 16:
                raise ValueError("invalid stack depth or alignment")
            changes[pc] = current
        if ins.group(CS_GRP_RET):
            if current != 0 or (
                args and ins.reg_name(args[0].reg) not in ("lr", "x30")
            ):
                raise ValueError("normal RET lost incoming SP or LR convention")
            returns.add(pc)
        elif ins.group(CS_GRP_CALL):
            pending.append((pc + 4, current))
        elif ins.group(CS_GRP_JUMP):
            if args[-1].type != ARM64_OP_IMM:
                raise ValueError("unresolved indirect caller branch")
            pending.append((args[-1].imm, current))
            if ins.mnemonic != "b":
                pending.append((pc + 4, current))
        elif ins.group(CS_GRP_INT):
            raise ValueError("unexpected exception in caller")
        else:
            pending.append((pc + 4, current))
    if not returns or not changes:
        raise ValueError("missing caller return or frame")
    return {
        "max_private_frame_bytes": max(changes.values()),
        "reachable_native_caller_instructions": len(depths),
        "stack_adjustments": len(changes),
        "normal_return_sites": len(returns),
        "local_graph_exits": sorted(hex(p) for p in escapes),
    }
