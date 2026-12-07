"""Recover BF16 operands and preserved loop state at every decoder layer entry."""

from copy import deepcopy

from check_heads import result as head_results
from check_large_zero import solve
from check_norm_call import LAYER_SIZE, MODEL_BYTES, WEIGHTS, WIDTH, declared
from head_path import BEGIN, Heads, position_facts
from matvec_caller import PROJECTIONS, after_return
from matvec_machine import ENTRY
from norm_call_path import EMBED, NORM, Address, Trace

HEADER = 0xB3DED4
PERSISTENT = (
    16,
    24,
    32,
    40,
    48,
    56,
    64,
    72,
    80,
    88,
    104,
    112,
    128,
    144,
    176,
    184,
    192,
    200,
    208,
    216,
)
LIVE = (17, 19, 20, 21, 22, 25, 27, 28, 29)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def initial(code, solver):
    s = Trace()
    s.execute(code, [True, False, False, False, True, False], {EMBED})
    s.embedding_return()
    s.execute(code, [], {HEADER})
    require(
        s.regs[17] == 0
        and s.regs[19] == Address("obj")
        and s.regs[25] == Address("obj", 8296),
        "bad decoder loop header",
    )
    prior, replacements, results = position_facts(code, solver)
    require(
        all(v == "unsat" for v in results.values()), "unproved position replacements"
    )
    for table, key, expected, value in replacements:
        target = s.slots if table is prior.slots else s.regs
        require(
            table[key] == target[key], "position data did not originate at loop setup"
        )
        target[key] = value
    require(
        s.regs[28] == 262144
        and s.regs[27] == 4200
        and s.regs[20] == s.regs[22] == Address("stack", 272),
        "wrong true entry registers",
    )
    s.regs = [v if i in LIVE else f"x{i}" for i, v in enumerate(s.regs)]
    s.slots = {
        k: v
        for k, v in s.slots.items()
        if k.region == "obj" or k.offset in PERSISTENT or k.offset >= 8480
    }
    return s, results


def abi(s, pc, callee, args, at, byte_length):
    d = Address("stack", 272)
    require(
        s.pc == callee and s.calls[-1] == (pc, callee) and s.regs[30] == pc + 4,
        "wrong callee or return",
    )
    require(s.regs[:5] == args, "wrong BF16 operands")
    require(
        [s.slots[d.plus(i)] for i in (0, 8, 16)]
        == [2, Address("model", at), byte_length],
        "wrong layer weight descriptor",
    )


def layer(code, norm, solver, template, index, run_heads=True):
    # For iteration l use the coordinate B = model + l*LAYER_SIZE. Physical
    # model[0] thus has offset -l*LAYER_SIZE, making the reused head template's
    # indexed weights land on the actual immutable rows for this iteration.
    s = deepcopy(template)
    s.regs[17] = index
    delta = index * LAYER_SIZE
    s.slots[Address("obj", 8)] = Address("model", -delta)
    s.slots[Address("obj", 16)] = MODEL_BYTES
    s.stores.clear()
    s.path = []
    s.execute(code, [False, True, False], {NORM})
    d = Address("stack", 272)
    abi(
        s,
        0xB3E3F0,
        NORM,
        [Address("obj", 104), WIDTH, d, Address("obj", 4200), WIDTH],
        WEIGHTS,
        2048,
    )
    args = [(0, WIDTH, WEIGHTS, WEIGHTS + 2048)]
    for _, offset, count, dst, pc in PROJECTIONS:
        after_return(s, NORM if len(args) == 1 else ENTRY)
        s.execute(code, [], {ENTRY})
        abi(
            s,
            pc,
            ENTRY,
            [d, Address("obj", 4200), WIDTH, Address("obj", dst), count],
            WEIGHTS + 2 * offset,
            2 * WIDTH * count,
        )
        args.append(
            (
                offset,
                count,
                WEIGHTS + 2 * offset,
                WEIGHTS + 2 * (offset + WIDTH * count),
            )
        )
    after_return(s, ENTRY)
    require(s.pc == BEGIN, "wrong QKV return")
    # Check all the actual range tests for the chosen fixed layer. Their operands
    # are independent of arbitrary numeric input and of the hidden activation.
    require(
        solve(
            solver,
            declared()
            + "(check-sat)(assert (not (and "
            + " ".join(s.path)
            + ")))(check-sat)",
        )
        == ["sat", "unsat"],
        "invalid BF16 guard",
    )
    require(
        all(
            WEIGHTS + delta
            <= start + delta
            < end + delta
            <= WEIGHTS + (index + 1) * LAYER_SIZE
            <= MODEL_BYTES - 2048
            for _, _, start, end in args
        ),
        "interval outside selected layer",
    )
    if not run_heads:
        return s, args
    h = Heads(s, code, norm).run()
    claims = head_results(h)
    require(all(claims.values()), "incorrect normalized or rotated head")
    regs = {
        19: Address("obj"),
        20: Address("model", WEIGHTS),
        21: Address("index"),
        22: d,
        23: 4200,
        24: 2,
        25: Address("obj", 8296),
        26: index,
        27: 16488,
    }
    require(
        all(h.x[k] == v for k, v in regs.items()) and h.sp == Address("stack"),
        "wrong cache/attention/projection live register",
    )
    slots = {
        140: (4, 0),
        144: (8, Address("obj", 32872)),
        152: (8, index),
        160: (8, Address("model", WEIGHTS)),
        224: (8, 2),
        232: (8, Address("model", WEIGHTS + 2 * 4195328)),
        240: (8, 4194304),
    }
    require(
        all(
            h.slots.get((Address("stack", k), size)) == v
            for k, (size, v) in slots.items()
        ),
        "wrong saved FFN or attention output descriptor",
    )
    require(
        all(
            h.slots.get((Address("stack", k), 8)) == template.slots[Address("stack", k)]
            for k in PERSISTENT
        ),
        "lost persistent decoder stack slot",
    )
    require(
        all(
            h.slots.get((a, 8)) == v
            for a, v in template.slots.items()
            if a.region == "stack" and a.offset >= 8480
        ),
        "lost saved outer register",
    )
    return {
        "layer": index,
        "weight_byte_base": WEIGHTS + delta,
        "normalized_query_key_words": 3072,
        "preserved_value_words": 1024,
        "head_calls": len(h.calls),
        "all_qkv_rows": sum(r[1] for r in args[1:]),
        "norm_bytes": [WEIGHTS + delta, WEIGHTS + delta + 2048],
        "qkv_bytes": [[start + delta, end + delta] for _, _, start, end in args[1:]],
        "output_matrix_descriptor": [2, WEIGHTS + delta + 2 * 4195328, 4194304],
    }
