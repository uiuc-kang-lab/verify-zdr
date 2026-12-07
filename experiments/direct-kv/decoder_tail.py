"""Execute the opt-in BF16 decoder's feed-forward and terminal call sites."""

from capstone.arm64 import ARM64_OP_IMM
from check_large_zero import solve
from matvec_machine import add, word_at
from numerical_caller import Caller, LAYER_BYTES, MODEL_START, WEIGHTS
from publish_proof import both, eq, field, footprint, le, lo
from transition import bv


class Machine(Caller):
    def step(self, choices):
        i = self.ins[self.pc]
        if i.mnemonic not in ("and", "tbnz"):
            return super().step(choices)
        self.pcs.append(self.pc)
        self.pc += 4
        a = i.operands
        if i.mnemonic == "and":
            if a[2].type != ARM64_OP_IMM:
                raise ValueError("expected AND immediate")
            self.write_reg(
                self.reg(i, a[0].reg),
                f"(bvand {self.get(self.reg(i, a[1].reg))} {bv(a[2].imm)})",
            )
        else:
            b = a[1].imm
            val = self.get(self.reg(i, a[0].reg))
            take = next(choices)
            self.guard.append(f"(= ((_ extract {b} {b}) {val}) #b{int(take)})")
            if take:
                self.pc = a[2].imm


def run(code, entries, solver, select=None):
    step, norm, mat, silu, embed = (
        int(entries[k]["pc"], 16)
        for k in ("model_step", "norm", "matvec", "silu", "embedding")
    )
    names = [
        "sp",
        "owner",
        "model",
        "layer",
        "logits",
        "saved24",
        "token",
        "pos",
        "cap",
        *(f"x{i}" for i in range(31)),
        *(f"clobber{i}" for i in range(19, 31)),
    ]
    decl = (
        "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
        + "".join(f"(declare-const {n} (_ BitVec 64))\n" for n in names)
    )
    answers = {}
    obj = lambda i: add("owner", i)
    slot = lambda i: add("sp", i)
    layerbase = add("model", add(bv(MODEL_START), f"(bvmul layer {bv(LAYER_BYTES)})"))
    base_pre = [
        lo("layer", bv(28)),
        le("sp", slot(912)),
        le("owner", obj(69736)),
        f"(or {le(slot(912), 'owner')} {le(obj(69736), 'sp')})",
    ]
    pre = []

    def start(off):
        nonlocal pre
        pre = base_pre.copy()
        s = Machine(code, step + off)
        s.x[19] = "owner"
        return s

    def save(name, s, goals):
        if select and name != select[0]:
            return
        if select:
            goals = {select[1]: goals[select[1]]}
        script = (
            decl
            + "\n".join(s.defs)
            + f"\n(assert {both(*pre)})(check-sat)\n"
            + "".join(
                f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
            )
        )
        feasible, *values = solve(solver, script)
        if feasible != "sat" or len(values) != len(goals):
            raise ValueError("invalid native cut " + name)
        answers[name] = dict(zip(goals, values, strict=True))

    def args(s, vals):
        return both(*(eq(s.x[i], v) for i, v in enumerate(vals)))

    def call(name, s, bl, vals, weights=None, reads=(), extra=None):
        goals = {
            "actual_arguments": args(s, vals),
            "return_link": eq(s.x[30], bv(step + bl + 4)),
            "stack_and_owner": both(eq(s.sp, "sp"), eq(s.x[19], "owner")),
            "all_guards": both(*s.guard) if s.guard else "true",
            "read_addresses": footprint(s.reads, list(reads))
            if reads
            else str(not s.reads).lower(),
            "read_before_any_write": str(not any(s.store_count_at_reads)).lower(),
        }
        if weights:
            goals["packed_slice"] = both(
                *(
                    eq(word_at(s.mem, slot(288 + j * 8), 8), v)
                    for j, v in enumerate((bv(2), *weights))
                )
            )
            goals["descriptor_footprint"] = footprint(
                s.stores, [(slot(off), 8) for off in [296, 304, 288]]
            )
        else:
            goals["no_writes"] = str(not s.stores).lower()
        if extra:
            goals.update(extra)
        save(name, s, goals)

    def slot_field(k, value, width=8):
        pre.append(field(slot(k), width, value))

    # Recover the saved public output and live layer slots at their actual
    # producers. Their intervening lifetime across rotary transforms is a
    # separate caller invariant.
    s = start(0)
    s.sp = slot(912)
    s.x[:4] = ["owner", "token", "logits", bv(151936)]
    pre.extend(
        [
            lo("token", bv(151936)),
            lo("pos", "cap"),
            le("cap", bv(2048)),
            field(obj(40), 8, "pos"),
            field(obj(96), 8, "cap"),
            field("owner", 8, bv(2)),
            field(obj(8), 8, "model"),
            field(obj(16), 8, bv(WEIGHTS)),
        ]
    )
    s.trace(embed, [True, False, False, False, True, False])
    save(
        "incoming_output",
        s,
        {
            "nominal_guards": both(*s.guard),
            "saved_logits": eq(word_at(s.mem, slot(16), 8), "logits"),
            "saved_pos": eq(word_at(s.mem, slot(152), 8), "pos"),
            "only_owner_reads": footprint(
                s.reads, [(obj(i), 8) for i in (40, 96, 0, 8, 16)]
            ),
            "embedding_return": eq(s.x[30], bv(step + 0xEC)),
            "setup_registers": both(
                eq(s.x[19], "owner"), eq(s.x[21], obj(16384)), eq(s.x[22], slot(288))
            ),
        },
    )
    s = start(0xEC)
    s.x[21], s.x[22] = obj(16384), slot(288)
    pre.append(lo("pos", bv(2048)))
    slot_field(152, "pos")
    s.trace(step + 0x1E4, [])
    save(
        "setup_slots",
        s,
        {
            "saved_output_projection": eq(word_at(s.mem, slot(168), 8), obj(32872)),
            "query_pointer": eq(word_at(s.mem, slot(104), 8), obj(8296)),
            "layer_zero": eq(s.x[22], bv(0)),
            "normal_offset": eq(s.x[25], bv(4200)),
            "original_position_read_first": str(s.store_count_at_reads == [0]).lower(),
        },
    )
    s = start(0x1E4)
    s.x[22], s.x[25], s.x[27] = "layer", bv(4200), obj(8296)
    pre.extend(
        [
            field("owner", 8, bv(2)),
            field(obj(8), 8, "model"),
            field(obj(16), 8, bv(WEIGHTS)),
        ]
    )
    s.trace(norm, [False, True, False])
    save(
        "current_layer_saves",
        s,
        {
            "nominal_guards": both(*s.guard),
            "saved_tag": eq(word_at(s.mem, slot(200), 8), bv(2)),
            "saved_index": eq(word_at(s.mem, slot(184), 8), "layer"),
            "weight_cursor": eq(s.x[23], layerbase),
            "only_owner_reads": footprint(s.reads, [(obj(i), 8) for i in (16, 0, 8)]),
        },
    )
    s = start(0x900)
    s.trace(step + 0x904, [])
    save(
        "bf16_flag",
        s,
        {
            "full_layer": eq(word_at(s.mem, slot(164), 4), bv(0, 32)),
            "just_flag": footprint(s.stores, [(slot(164), 4)]),
        },
    )
    s = start(0x994)
    s.trace(step + 0x998, [])
    save("post_attention_offset", s, {"physical_offset": eq(s.x[21], bv(4200))})
    s = start(0x11F8)
    slot_field(200, bv(2))
    s.trace(step + 0x11FC, [])
    save(
        "post_attention_format",
        s,
        {
            "physical_format": eq(s.x[25], bv(2)),
            "only_tag": footprint(s.reads, [(slot(200), 8)]),
        },
    )
    for name, start_pc, stop in [
        ("projected_residual_setup", 0x1334, 0x133C),
        ("ffn_residual_setup", 0x150C, 0x1518),
    ]:
        s = start(start_pc)
        s.x[20] = obj(32872)
        s.trace(step + stop, [])
        save(
            name,
            s,
            {
                "addend_cursors": both(
                    eq(s.x[8], "owner"), eq(s.x[20], obj(32872)), eq(s.x[10], bv(1024))
                ),
                "next_normal_offset": eq(s.x[25], bv(4200))
                if name == "ffn_residual_setup"
                else eq(s.x[25], "x25"),
                "no_memory": str(not s.reads and not s.stores).lower(),
            },
        )
    s = start(0x1364)
    s.x[25], s.x[21] = bv(2), bv(4200)
    slot_field(192, layerbase)
    s.trace(norm, [False, True])
    call(
        "post_attention_normalization",
        s,
        0x144C,
        [obj(104), bv(1024), slot(288), obj(4200), bv(1024)],
        (add(layerbase, 0xC00A00), bv(2048)),
        [(slot(192), 8)],
        {"layer_base": eq(s.x[20], layerbase)},
    )

    def set_matrix(s):
        s.x[20], s.x[21], s.x[22], s.x[23], s.x[24], s.x[25], s.x[27] = (
            layerbase,
            bv(0x1801200),
            bv(4200),
            bv(0x600000),
            bv(2),
            bv(0x1201200),
            bv(36968),
        )

    s = start(0x1450)
    s.x[20] = layerbase
    slot_field(164, bv(0, 32), 4)
    slot_field(200, bv(2))
    s.trace(mat, [False])
    preserved = both(
        *(
            eq(s.x[i], v)
            for i, v in [
                (20, layerbase),
                (21, bv(0x1801200)),
                (22, bv(4200)),
                (23, bv(0x600000)),
                (24, bv(2)),
                (25, bv(0x1201200)),
                (27, bv(36968)),
            ]
        )
    )
    call(
        "gate_matrix",
        s,
        0x14A4,
        [slot(288), obj(4200), bv(1024), obj(36968), bv(3072)],
        (add(layerbase, 0xC01200), bv(0x600000)),
        [(slot(164), 4), (slot(200), 8)],
        {"following_calls": preserved},
    )
    s = start(0x14A8)
    set_matrix(s)
    s.trace(mat, [])
    call(
        "up_matrix",
        s,
        0x14CC,
        [slot(288), obj(4200), bv(1024), obj(49256), bv(3072)],
        (add(layerbase, 0x1201200), bv(0x600000)),
        extra={
            "up_and_gate_offsets": both(eq(s.x[22], bv(49256)), eq(s.x[27], bv(36968))),
            "retained_down": both(
                eq(s.x[20], layerbase),
                eq(s.x[21], bv(0x1801200)),
                eq(s.x[23], bv(0x600000)),
                eq(s.x[24], bv(2)),
            ),
        },
    )
    s = start(0x14D0)
    s.x[27], s.x[22] = bv(36968), bv(49256)
    s.trace(silu, [])
    call(
        "silu",
        s,
        0x14E0,
        [obj(36968), bv(3072), obj(49256), bv(3072)],
        extra={"retained_down": both(*(eq(s.x[i], f"x{i}") for i in (20, 21, 23, 24)))},
    )
    s = start(0x14E4)
    set_matrix(s)
    s.x[22] = bv(49256)
    slot_field(168, obj(32872))
    s.trace(mat, [])
    call(
        "down_matrix",
        s,
        0x1508,
        [slot(288), obj(36968), bv(3072), obj(32872), bv(1024)],
        (add(layerbase, 0x1801200), bv(0x600000)),
        [(slot(168), 8)],
        {"residual_vector": eq(s.x[20], obj(32872))},
    )
    for last in (True, False):
        s = start(0x1540)
        s.x[25] = bv(4200)
        slot_field(184, "layer")
        slot_field(104, obj(8296))
        slot_field(112, "saved24")
        pre.append(eq(eq("layer", bv(27)), str(last).lower()))
        s.trace(step + (0x1558 if last else 0x1E4), [not last])
        save(
            "final_layer" if last else "next_layer",
            s,
            {
                "edge": both(*s.guard),
                "index": eq(s.x[22], add("layer", 1)),
                "next_layer_registers": both(
                    eq(s.x[19], "owner"),
                    eq(s.x[25], bv(4200)),
                    eq(s.x[27], obj(8296)),
                    eq(s.x[24], "saved24"),
                    eq(s.x[20], slot(288)),
                ),
                "frame": str(not s.stores).lower(),
                "reloads": footprint(s.reads, [(slot(o), 8) for o in (184, 104, 112)]),
            },
        )

    def model_fields():
        for o, v in [(0, bv(2)), (8, "model"), (16, bv(WEIGHTS))]:
            pre.append(field(obj(o), 8, v))

    s = start(0x1558)
    s.x[25] = bv(4200)
    model_fields()
    s.trace(norm, [False, True, False])
    call(
        "final_norm",
        s,
        0x166C,
        [obj(104), bv(1024), slot(288), obj(4200), bv(1024)],
        (add("model", WEIGHTS - 2048), bv(2048)),
        [(obj(o), 8) for o in (0, 8, 16)],
    )
    s = start(0x1670)
    s.x[25] = bv(4200)
    model_fields()
    slot_field(16, "logits")
    s.trace(mat, [False, True, False])
    call(
        "tied_vocabulary",
        s,
        0x16E0,
        [slot(288), obj(4200), bv(1024), "logits", bv(151936)],
        ("model", bv(311164928)),
        [(obj(o), 8) for o in (0, 8, 16)] + [(slot(16), 8)],
        {"logit_cursor": eq(s.x[20], "logits")},
    )
    s = start(0x16E4)
    s.x[20] = "logits"
    s.trace(step + 0x170C, [])
    save(
        "logit_setup",
        s,
        {
            "pointer": eq(s.x[8], add("logits", 16)),
            "count": eq(s.x[12], bv(151936)),
            "success": eq(s.x[0], bv(255)),
            "threshold": eq(s.x[9], bv(0x7F800000)),
            "replacement": eq(s.x[10], bv(0x7FC00000)),
            "no_memory": str(not s.reads and not s.stores).lower(),
        },
    )
    s = start(0x1700)
    s.x[12] = bv(8)
    s.trace(step + 0x15E4, [True])
    save(
        "logit_last_group",
        s,
        {
            "branch": both(*s.guard),
            "zero_count": eq(s.x[12], bv(0)),
            "next_address": eq(s.x[8], add("x8", 32)),
            "no_memory": str(not s.reads and not s.stores).lower(),
        },
    )
    s = start(0x1700)
    pre.extend([lo(bv(8), "x12"), le("x12", bv(151936))])
    s.trace(step + 0x170C, [False])
    save(
        "logit_next_group",
        s,
        {
            "branch": both(*s.guard),
            "count": eq(s.x[12], f"(bvsub x12 {bv(8)})"),
            "next_address": eq(s.x[8], add("x8", 32)),
            "no_memory": str(not s.reads and not s.stores).lower(),
        },
    )
    pairs = [
        (816, 29, 30),
        (832, 28, 27),
        (848, 26, 25),
        (864, 24, 23),
        (880, 22, 21),
        (896, 20, 19),
    ]
    s = start(0)
    s.x[19] = "x19"
    s.sp = slot(912)
    s.trace(step + 0x20, [])
    save(
        "entry_saves",
        s,
        {
            "active_sp": eq(s.sp, "sp"),
            "register_saves": both(
                *(
                    eq(word_at(s.mem, slot(off + 8 * i), 8), f"x{r}")
                    for off, a, b in pairs
                    for i, r in enumerate((a, b))
                )
            ),
            "only_saves": footprint(
                s.stores,
                [(slot(off + 8 * i), 8) for off, a, b in pairs for i in (0, 1)],
            ),
        },
    )
    s = start(0x15E4)
    for i in range(19, 31):
        s.x[i] = f"clobber{i}"
    s.x[0] = bv(255)
    for off, a, b in pairs:
        slot_field(off, f"x{a}")
        slot_field(off + 8, f"x{b}")
    s.trace(step + 0x1600, [])
    s.step(iter(()))
    save(
        "public_return",
        s,
        {
            "original_pc": eq(s.pc, "x30"),
            "original_sp": eq(s.sp, slot(912)),
            "nonvolatile_registers": both(
                *(eq(s.x[i], f"x{i}") for i in range(19, 31))
            ),
            "success": eq(s.x[0], bv(255)),
            "only_saves": footprint(
                s.reads,
                [
                    (slot(off + 8 * i), 8)
                    for off, a, b in reversed(pairs)
                    for i in (0, 1)
                ],
            ),
            "no_store": str(not s.stores).lower(),
        },
    )
    return answers
