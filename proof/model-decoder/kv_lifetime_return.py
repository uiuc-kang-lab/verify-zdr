"""Compose the last BF16 layer's caller writes through the original RET."""

from collections import Counter

from capstone.arm64 import ARM64_OP_MEM
from kv_lifetime_machine import (
    A,
    ATTENTION_RETURN,
    MATVEC,
    Machine,
    NORM,
    Opaque,
    SILU,
    STEP,
    VOCAB,
    WEIGHTS,
    decoded,
    register,
    require,
    vector_only,
)

LOGITS = 0xB3F444
NEXT = 0xB3F438
EPILOGUE = 0xB3F318
RETURN = 0x12345678
S = A("stack")
D = A("decoder")
W = A("weights")
L = A("logits")


def check_scalar_silu(code):
    # The scalar polynomial can branch on its floating input. Prove each route
    # returns to the same bounds check without touching memory or pointer state.
    first, join = 0xB3AC94, 0xB3AD8C
    todo = [first]
    seen = set()
    general = {
        "fmov",
        "and",
        "cmp",
        "cmn",
        "mov",
        "csel",
        "lsl",
        "fcvtzs",
        "add",
        "fcmp",
    }
    while todo:
        pc = todo.pop()
        if pc == join or pc in seen:
            continue
        seen.add(pc)
        ins = code[pc]
        if ins.mnemonic.startswith("b."):
            following = [pc + 4, ins.operands[0].imm]
        elif ins.mnemonic == "b":
            following = [ins.operands[0].imm]
        else:
            require(
                vector_only(ins) or ins.mnemonic in general,
                f"unexpected scalar SiLU operation {pc:#x}",
            )
            require(
                all(op.type != ARM64_OP_MEM for op in ins.operands),
                "SiLU scalar polynomial memory effect",
            )
            for reg in ins.regs_access()[1]:
                name = ins.reg_name(reg)
                require(
                    name == "nzcv"
                    or name.startswith(("v", "s", "d", "q", "h", "b"))
                    or name in ("w14", "w15"),
                    f"SiLU scalar polynomial changes address state {name}",
                )
            following = [pc + 4]
        require(
            all(pc < at <= join for at in following),
            "SiLU scalar decision does not rejoin",
        )
        todo.extend(following)
    return len(seen)


def silu_frame(raw):
    code = decoded(raw, SILU)
    pure = check_scalar_silu(code)
    s = Machine({"stack": (-80, 0), "gate": (0, 12288), "up": (0, 12288)})
    for i, v in enumerate((A("gate"), 3072, A("up"), 3072)):
        s.put(f"x{i}", v)
    s.put("x30", RETURN)
    s.go(code, SILU, 0xB3AC94)
    # Fixed valid lengths select the vector loop followed by four scalar lanes.
    while s.value("x8") < 3072:
        s.flags = None
        s.put("w14", Opaque("polynomial result"))
        s.put("w15", Opaque("polynomial intermediate"))
        s.go(code, 0xB3AD8C, 0xB3ADB0)
        target = s.instruction(code[0xB3ADB0])
        if target == 0xB3ADB4:
            break
        require(target == 0xB3AC90, "SiLU scalar continuation")
        s.go(code, target, 0xB3AC94)
    s.go(code, 0xB3ADB4, RETURN)
    require(
        s.value("sp") == S
        and all(s.value(f"x{i}") == Opaque(f"initial x{i}") for i in range(19, 30)),
        "SiLU ABI or stack not restored",
    )
    wrote = Counter()
    for (r, off, n), count in s.stores.items():
        require(
            r == "stack" or r == "gate", "SiLU wrote outside gate and private frame"
        )
        if r == "gate":
            for i in range(off, off + n):
                wrote[i] += count
    require(wrote == Counter(range(12288)), "SiLU write coverage")
    return {
        "scalar_polynomial_cfg_instructions": pure,
        "gate_bytes_written_once": len(wrote),
        "vector_iterations": s.visits[0xB3ABE0],
        "scalar_iterations": s.visits[0xB3ADA4],
        "private_frame_bytes": 80,
    }


def logits_group(code):
    # Each FP lane has exactly two relevant classifications after the BIC:
    # (bits & 0x7fffffff) exceeds 0x7f800000 or it does not. Enumerate all
    # simultaneous classifications; the SMT check binds the split to all words.
    seen = set()
    for mask in range(256):
        pc, vector, reg, flags = LOGITS, None, None, None
        writes = []
        for _ in range(80):
            if pc == NEXT:
                break
            seen.add(pc)
            ins = code[pc]
            op, args = ins.mnemonic, ins.operands
            n = pc + 4
            if op in ("ldur", "ldr"):
                require(
                    register(ins, args[0]) == "q0"
                    and args[1].type == ARM64_OP_MEM
                    and ins.reg_name(args[1].mem.base) == "x8"
                    and not args[1].mem.index
                    and not ins.writeback,
                    "logits group load",
                )
                require(
                    16 + args[1].mem.disp in (0, 16),
                    "unaligned/out-of-group logits vector",
                )
                vector = (16 + args[1].mem.disp, False)
            elif op == "bic":
                require(
                    ins.op_str == "v0.4s, #0x80, lsl #24" and vector is not None,
                    "logits bitmask",
                )
                vector = (vector[0], True)
            elif op in ("mov", "fmov"):
                require(
                    register(ins, args[0]) == "w11" and vector[1],
                    "logits classification register",
                )
                src = register(ins, args[1])
                lane = 0 if src == "s0" else args[1].vector_index
                require(src in ("s0", "v0") and lane in range(4), "logits lane")
                reg = vector[0] // 4 + lane
                require(reg in range(8), "logits input outside group")
            elif op == "cmp":
                require(
                    ins.op_str == "w11, w9" and reg is not None,
                    "logits classification threshold",
                )
                flags = bool(mask & (1 << reg))
            elif op in ("b.hi", "b.ls"):
                require(flags is not None, "missing logits predicate")
                if (op == "b.hi") == flags:
                    n = args[0].imm
            elif op == "b":
                n = args[0].imm
            elif op in ("str", "stur"):
                m = args[1].mem
                require(
                    register(ins, args[0]) == "w10"
                    and ins.reg_name(m.base) == "x8"
                    and not m.index
                    and not ins.writeback,
                    "unexpected logits store",
                )
                writes.append(16 + m.disp)
            else:
                raise ValueError(f"unsupported logits instruction {pc:#x}")
            pc = n
        require(
            pc == NEXT and writes == [4 * i for i in range(8) if mask & (1 << i)],
            "logits branch wrote outside exactly the classified lanes",
        )
    return len(seen)


def last_layer(raw):
    code = decoded(raw, STEP)
    reachable = logits_group(code)
    s = Machine(
        {
            "stack": (-304, 8576),
            "decoder": (0, 69736),
            "weights": (0, WEIGHTS),
            "projection": (0, 4194304),
            "layer": (0, 31461888),
            "logits": (0, 4 * VOCAB),
        }
    )
    layer = A("layer")
    for i, v in {0: 255, 19: D, 20: layer, 22: 24680, 23: 4200, 24: 2}.items():
        s.put(f"x{i}", v)
    # These are explicit caller premises at the final successful attention
    # return. The projection descriptor's model offset is irrelevant to its frame.
    for off, v, n in [
        (16, L, 8),
        (104, Opaque("saved cursor"), 8),
        (140, 0, 4),
        (144, D.plus(32872), 8),
        (152, 27, 8),
        (224, 2, 8),
        (232, A("projection"), 8),
        (240, 4194304, 8),
    ]:
        s.cells[S.plus(off), n] = v
    for i, off in [
        (19, 8568),
        (20, 8560),
        (21, 8552),
        (22, 8544),
        (23, 8536),
        (24, 8528),
        (25, 8520),
        (26, 8512),
        (27, 8504),
        (28, 8496),
        (29, 8480),
        (30, 8488),
    ]:
        s.cells[S.plus(off), 8] = RETURN if i == 30 else Opaque(f"saved x{i}")
    for off, v in ((0, 2), (8, W), (16, WEIGHTS)):
        s.cells[D.plus(off), 8] = v
    calls = []
    mats = [
        (24680, 2048, D.plus(32872), 1024),
        (4200, 1024, D.plus(36968), 3072),
        (4200, 1024, D.plus(49256), 3072),
        (36968, 3072, D.plus(32872), 1024),
        (4200, 1024, L, VOCAB),
    ]
    pc, mat_index = ATTENTION_RETURN, 0
    while pc != LOGITS:
        require(
            pc in code and sum(s.visits.values()) < 10000,
            f"unexpected last-layer path {pc}",
        )
        ins = code[pc]
        if ins.mnemonic != "bl":
            pc = s.instruction(ins)
            continue
        target = ins.operands[0].imm
        x = [s.value(f"x{i}") for i in range(5)]
        if target == MATVEC:
            source, cols, dest, rows = mats[mat_index]
            require(
                x
                == [
                    S.plus(224 if not mat_index else 272),
                    D.plus(source),
                    cols,
                    dest,
                    rows,
                ],
                "matrix projection arguments",
            )
            desc, count = x[0], 2 * rows * cols
            require(
                s.read(desc, 8) == 2 and s.read(desc.plus(16), 8) == count,
                "BF16 matrix extent",
            )
            s.span(s.read(desc.plus(8), 8), count)
            s.span(x[1], 4 * cols)
            s.span(dest, 4 * rows)
            mat_index += 1
        elif target == NORM:
            require(
                x == [D.plus(104), 1024, S.plus(272), D.plus(4200), 1024],
                "norm pointers",
            )
            require(
                s.read(x[2], 8) == 2 and s.read(x[2].plus(16), 8) == 2048,
                "norm BF16 descriptor",
            )
            s.span(s.read(x[2].plus(8), 8), 2048)
        elif target == SILU:
            require(
                x[:4] == [D.plus(36968), 3072, D.plus(49256), 3072], "SiLU pointers"
            )
        else:
            raise ValueError(f"unexpected last-layer call at {pc:#x}")
        calls.append(target)
        # The independently replayed operators write only to the declared output
        # and their own private stack below S. Their frames preserve this caller.
        s.abi_return(pc)
        pc += 4
    require(
        calls == [MATVEC, NORM, MATVEC, MATVEC, SILU, MATVEC, NORM, MATVEC],
        "wrong last-layer calls",
    )
    require(
        [s.value("x8"), s.value("x9"), s.value("x10"), s.value("x12"), s.value("w0")]
        == [L.plus(16), 0x7F800000, 0x7FC00000, VOCAB, 255],
        "logits loop initial state",
    )
    for left in range(VOCAB, 0, -8):
        group = (VOCAB - left) * 4
        s.span(L.plus(group), 32)
        require(
            s.value("x8") == L.plus(group + 16) and s.value("x12") == left,
            "logits loop induction",
        )
        pc = NEXT
        for _ in range(3):
            pc = s.instruction(code[pc])
        require(pc == (LOGITS if left > 8 else EPILOGUE), "logits backedge or exit")
    s.go(code, EPILOGUE, RETURN)
    require(
        s.value("sp") == S.plus(8576) and s.value("w0") == 255, "decoder success ABI"
    )
    for i in range(19, 30):
        require(s.value(f"x{i}") == Opaque(f"saved x{i}"), "saved decoder register")
    require(
        [s.read(S.plus(off), 8) for off in (272, 280, 288)] == [2, W, 311164928],
        "wrong final 24-byte weight descriptor",
    )
    stack_writes = sorted(
        (off, n, count) for (r, off, n), count in s.stores.items() if r == "stack"
    )
    require(
        stack_writes == [(272, 8, 6), (280, 8, 6), (288, 8, 6)],
        "unanticipated caller stack footprint",
    )
    residuals = sorted(
        (off, n, count) for (r, off, n), count in s.stores.items() if r == "decoder"
    )
    require(
        residuals == [(off, 16, 2) for off in range(104, 4200, 16)],
        "wrong residual stores",
    )
    require(
        sum(s.visits[pc] for pc in (0xB3F088, 0xB3F260)) == 256, "residual loop bounds"
    )
    return {
        "caller_descriptor_stores": stack_writes,
        "weight_descriptor": [2, "model_base", 311164928],
        "canonicalizer_classifications": 256,
        "canonicalizer_distinct_group_instructions": reachable,
        "canonicalizer_groups": VOCAB // 8,
        "native_calls": [hex(t) for t in calls],
        "unchanged_record_offsets": [24, 8192],
        "restored_stack_bytes": 8576,
    }
