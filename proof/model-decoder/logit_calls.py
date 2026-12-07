"""Decode the final two BF16 call sites from the normal 28-layer exit."""

from collections import Counter

from check_norm_call import MODEL_BYTES, VOCAB, WIDTH, both, declared
from logit_return import START, read_word, require
from matvec_caller import after_return
from matvec_machine import ENTRY
from norm_body import logical_immediate
from norm_call_path import NORM, Address, Trace, equal
from output_projection import discharge

LAYER_EXIT = 0xB3F28C
NORM_RETURN = 0xB3F3A8
WEIGHT_END = MODEL_BYTES - 2 * WIDTH
EMBED_BYTES = 2 * VOCAB * WIDTH
DESCRIPTOR = Address("stack", 272)
MASK64 = (1 << 64) - 1


def extended(code, s):
    """Decode immediate forms used in the BF16 end-slice arithmetic."""
    op = read_word(code, s.pc)
    d = op & 31
    if op & 0xFF800000 == 0x92000000:  # AND Xd,Xn,#logical-immediate
        s.regs[d] = s.read((op >> 5) & 31) & logical_immediate(op)
    elif op & 0xFF800000 in (0x92800000, 0xF2800000):  # MOVN/MOVK Xd,#imm,LSL #shift
        shift = 16 * ((op >> 21) & 3)
        bits = ((op >> 5) & 65535) << shift
        if op >> 24 == 0x92:
            s.regs[d] = MASK64 ^ bits
        else:
            s.regs[d] = (s.read(d) & ~(65535 << shift)) | bits
    else:
        raise ValueError("unsupported final descriptor immediate")
    s.pc += 4


def call(s, pc, callee, args, ptr, length):
    require(s.pc == callee and s.calls[-1] == (pc, callee), "wrong linked target")
    fields = [2, ptr, length]
    return {
        "all_guards": both(*s.path),
        "abi_and_link": both(
            equal(s.regs[30], pc + 4), *(equal(a, b) for a, b in zip(s.regs, args))
        ),
        "descriptor": both(
            *(equal(s.slots[DESCRIPTOR.plus(8 * i)], v) for i, v in enumerate(fields))
        ),
        "only_descriptor_writes": str(
            Counter(s.stores) == Counter(DESCRIPTOR.plus(i) for i in (0, 8, 16))
        ).lower(),
        "caller_sp": equal(s.sp, Address("stack")),
    }


def check_calls(code, solver):
    # The loop-exit interface supplies X19 and X27. The object descriptor,
    # incoming logits save and nonvolatile-register saves survive all layers.
    s = Trace()
    s.execute(code, [True, False, False, False, True, False], {0xB3A488})
    require(
        s.slots[Address("stack", 16)] == Address("logits"), "wrong entry logits save"
    )
    s.pc = LAYER_EXIT
    s.regs = [f"x{i}" for i in range(31)]
    s.regs[19], s.regs[27] = Address("obj"), 4200
    s.slots[Address("obj", 16)] = MODEL_BYTES
    s.stores.clear()
    s.reads.clear()
    s.path.clear()
    s.execute(code, [False, True], {0xB3F368})
    extended(code, s)
    s.execute(code, [False], {0xB3F378})
    extended(code, s)
    extended(code, s)
    s.execute(code, [], {NORM})
    nrm = call(
        s,
        NORM_RETURN - 4,
        NORM,
        [Address("obj", 104), WIDTH, DESCRIPTOR, Address("obj", 4200), WIDTH],
        Address("model", WEIGHT_END),
        2 * WIDTH,
    )
    nrm["uses_original_weight_fields"] = str(
        s.reads == [Address("obj", i) for i in (0, 8, 16)]
    ).lower()
    after_return(s, NORM)
    s.path.clear()
    s.execute(code, [False, True, False], {ENTRY})
    mat = call(
        s,
        START - 4,
        ENTRY,
        [DESCRIPTOR, Address("obj", 4200), WIDTH, Address("logits"), VOCAB],
        Address("model"),
        EMBED_BYTES,
    )
    mat["original_logits_and_weight_fields"] = str(
        s.reads == [Address("obj", i) for i in (0, 8, 16)] + [Address("stack", 16)]
        and s.regs[20] == Address("logits")
    ).lower()
    return {
        name: discharge(declared(), [], g, solver)
        for name, g in (("norm", nrm), ("matvec", mat))
    }
