"""Linked BF16 feed-forward caller, parameterized by the current layer base."""

import struct
from copy import deepcopy

from check_matvec import both
from check_norm_call import declared
from matvec_caller import after_return
from matvec_machine import ENTRY
from norm_call_path import STEP, Address, Trace, equal, term
from output_projection import (
    NORM_RETURN,
    PROJECTED,
    WEIGHTS,
    discharge,
    trace_output_calls,
)
from transition import signed

SILU = 0xB3A9D4
SECOND_RESIDUAL, LAYER_DONE, BACK, FINAL_NORM = 0xB3F248, 0xB3F270, 0xB3DED4, 0xB3F28C
GATE, UP, NORMAL = 36968, 49256, 4200
MATRICES = (
    ("gate", 6293760, 1024, 3072, NORMAL, GATE, 0xB3F1D4),
    ("up", 9439488, 1024, 3072, NORMAL, UP, 0xB3F1FC),
    ("down", 12585216, 3072, 1024, GATE, PROJECTED, 0xB3F238),
)
DECL = (
    declared()
    + "(declare-const layer (_ BitVec 64))(declare-const layerbase (_ BitVec 64))(declare-const saved (_ BitVec 64))(assert (bvult layer (_ bv28 64)))"
)


def zero_entry(step, norm, solver):
    _, h, s = trace_output_calls(step, norm, solver)
    # The earlier scalar load establishes the 4-byte guard. Every subsequent
    # store is covered by the geometry checks, including the real norm frame.
    facts = {
        "full_layer_fast_flag": h.slots.get((Address("stack", 140), 4)) == 0,
        "saved_layer": s.slots[Address("stack", 152)] == 0,
        "saved_out_pointer": s.slots[Address("stack", 144)]
        == Address("obj", PROJECTED),
        "saved_rotary_limit": s.slots[Address("stack", 104)] == 262144,
        "decoder_register": s.regs[19] == Address("obj"),
        "approved_layer_pointer": s.regs[20] == Address("model", WEIGHTS),
        "bf16_format": s.regs[24] == 2,
        "caller_sp_and_link": s.sp == Address("stack") and s.regs[30] == NORM_RETURN,
    }
    if not all(facts.values()):
        raise ValueError(f"layer zero norm-to-FFN live state unavailable: {facts}")
    return facts


LAYER_BASE = Address("layerbase")


def caller(step, incoming=None, layer_base=LAYER_BASE):
    # [SP+140] holds the native per-layer short-slice flag. The first 8 bytes
    # are LDR W; TBNZ W,#0. Bind both decoded operands and both edges explicitly.
    ldr, test = struct.unpack_from("<II", step, NORM_RETURN - STEP)
    if (
        (ldr & 0xFFC00000) != 0xB9400000
        or (ldr >> 5) & 31 != 31
        or (test & 0xFF000000) != 0x37000000
    ):
        raise ValueError("unexpected fast-path guard")
    slot = 4 * ((ldr >> 10) & 4095)
    bit = (test >> 19) & 31
    fail = NORM_RETURN + 4 + 4 * signed((test >> 5) & 0x3FFF, 14)
    groups = {
        "entry": {
            "slice_flag": str(
                slot == 140 and ldr & 31 == test & 31 and bit == 0
            ).lower(),
            "short_slice_target": str(fail == 0xB3F56C).lower(),
        }
    }
    if incoming is None:
        s = Trace()
        s.sp = Address("stack")
        s.regs[:] = [f"x{i}" for i in range(31)]
        s.regs[19], s.regs[20], s.regs[24] = Address("obj"), Address("layerbase"), 2
        s.slots = {
            Address("stack", 144): Address("obj", PROJECTED),
            Address("stack", 152): "layer",
            Address("stack", 104): "saved",
        }
    else:
        s = incoming
        if s.pc != NORM_RETURN:
            raise ValueError("FFN caller did not receive the original normal return")
    s.pc = NORM_RETURN + 8
    live = {k: s.regs[k] for k in (21, 25, 29)}
    saved = s.slots[Address("stack", 104)]
    index = s.slots[Address("stack", 152)]
    incoming_slots = dict(s.slots)
    for name, start, cols, rows, src, dst, bl in MATRICES:
        if name == "down":
            s.execute(step, [], {SILU, SILU + 4})
            groups["silu_call"] = {
                "args": both(
                    *(
                        equal(a, b)
                        for a, b in zip(
                            s.regs,
                            [Address("obj", GATE), 3072, Address("obj", UP), 3072],
                        )
                    )
                ),
                "target_and_link": str(
                    s.calls[-1] == (0xB3F210, SILU) and s.regs[30] == 0xB3F214
                ).lower(),
                "untouched_memory": str(not s.stores).lower(),
            }
            if s.pc != SILU:
                return groups
            after_return(s, SILU)
        s.execute(step, [], {ENTRY, ENTRY + 4})
        d = Address("stack", 272)
        args = [d, Address("obj", src), cols, Address("obj", dst), rows]
        groups[name] = {
            "args": both(*(equal(a, b) for a, b in zip(s.regs, args))),
            "target_and_link": str(
                s.calls[-1] == (bl, ENTRY) and s.regs[30] == bl + 4
            ).lower(),
            "packed_source": both(
                equal(s.slots[d], 2),
                equal(s.slots[d.plus(8)], layer_base.plus(2 * start)),
                equal(s.slots[d.plus(16)], 2 * cols * rows),
            ),
            "descriptor_stores": str(
                sorted(a.offset for a in s.stores if a.region == "stack")
                == [272, 280, 288]
                and len(s.stores) == 3
            ).lower(),
        }
        if s.pc != ENTRY:
            return groups
        after_return(s, ENTRY)
    s.execute(step, [], {SECOND_RESIDUAL})
    groups["residual_entry"] = {
        "hidden_base": equal(s.regs[8], Address("obj")),
        "projected_input": equal(s.regs[22], Address("obj", PROJECTED)),
        "length": equal(s.regs[10], 1024),
        "next_norm_buffer": equal(s.regs[27], NORMAL),
    }
    before_branch = s
    for take, end, name in [
        (True, BACK, "next_layer"),
        (False, FINAL_NORM, "last_layer"),
    ]:
        s = deepcopy(before_branch)
        s.pc = LAYER_DONE
        s.path.clear()
        for k in (8, 10, 22):
            s.regs[k] = f"x{k}"
        s.execute(step, [take], {BACK, FINAL_NORM})
        cond = f"(bvult {term(index)} {term(27)})" if take else equal(index, 27)
        groups[name] = {
            "target": str(s.pc == end).lower(),
            "exact_branch": f"(= {both(*s.path)} {cond})",
            "next_index": equal(s.regs[17], f"(bvadd {term(index)} {term(1)})"),
            "restored_live": both(
                equal(s.sp, Address("stack")),
                equal(s.regs[19], Address("obj")),
                equal(s.regs[20], Address("stack", 272)),
                equal(s.regs[22], Address("stack", 272)),
                equal(s.regs[27], NORMAL),
                equal(s.regs[28], saved),
            ),
        }
        if incoming is not None:
            groups[name].update(
                {
                    "persistent_registers": both(
                        *(equal(s.regs[k], v) for k, v in live.items())
                    ),
                    "persistent_slots": str(
                        all(
                            s.slots[k] == v
                            for k, v in incoming_slots.items()
                            if k.region == "stack"
                            and (8 <= k.offset < 272 or 8464 <= k.offset < 8576)
                        )
                    ).lower(),
                }
            )
    return groups


def solve_caller(step, solver):
    return {g: discharge(DECL, [], goals, solver) for g, goals in caller(step).items()}
