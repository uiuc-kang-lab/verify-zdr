"""Reconstruct the decoder's layer cursor, attention and projection calls."""

from check_large_zero import solve
from matvec_machine import add, word_at
from numerical_caller import Caller, LAYER_BYTES, MODEL_START
from publish_proof import both, eq, field, footprint, le, lo
from transition import bv


class Status(Caller):
    def step(self, choices):
        i = self.ins[self.pc]
        if i.mnemonic != "bics":
            return super().step(choices)
        if (
            len(i.operands) != 3
            or i.op_str != "wzr, w8, w0"
            or int.from_bytes(i.bytes, "little") != 0x6A20011F
        ):
            raise ValueError("different native status mask")
        self.pcs.append(self.pc)
        self.pc += 4
        self.zero = eq(f"(bvand {self.get('w8')} (bvnot {self.get('w0')}))", bv(0))
        self.carry = "false"


def inspect(code, entry, callee, matrix, solver, selection=None):
    groups = {}
    params = ["sp", "owner", "pos", "layer", "model", *(f"x{i}" for i in range(31))]
    decl = (
        "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
        + "".join(f"(declare-const {v} (_ BitVec 64))\n" for v in params)
    )

    def save(name, s, pre, goals):
        if selection:
            if selection[0] != name:
                return
            goals = {selection[1]: goals[selection[1]]}
        script = (
            decl
            + "\n".join(s.defs)
            + f"\n(assert {both(*pre)})(check-sat)\n"
            + "".join(
                f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
            )
        )
        feasible, *result = solve(solver, script)
        if feasible != "sat" or len(result) != len(goals):
            raise ValueError("empty attention caller cut: " + name)
        groups[name] = dict(zip(goals, result))

    layerptr = add("model", add(bv(MODEL_START), f"(bvmul layer {bv(LAYER_BYTES)})"))
    s = Status(code, entry + 0x780)
    s.x[23] = layerptr
    s.x[22] = bv(2)
    s.trace(entry + 0x7A4, [])
    slot = add("sp", 240)
    save(
        "prepare_output_weights",
        s,
        [lo("layer", bv(28))],
        {
            "packed_descriptor": both(
                eq(word_at(s.mem, slot, 8), bv(2)),
                eq(word_at(s.mem, add(slot, 8), 8), add(layerptr, 0x800800)),
                eq(word_at(s.mem, add(slot, 16), 8), bv(4194304)),
            ),
            "saved_layer_base": eq(word_at(s.mem, add("sp", 192), 8), layerptr),
            "only_frame_writes": footprint(
                s.stores, [(add("sp", k), 8) for k in (192, 240, 248, 256)]
            ),
            "previous_saves_intact": footprint(s.reads, [(add("sp", 136), 8)])
            if s.store_count_at_reads == [0]
            else "false",
        },
    )
    for last in (False, True):
        s = Status(code, entry + 0x129C)
        s.x[0], s.x[19], s.x[22], s.x[23], s.x[27] = (
            bv(255),
            "owner",
            "layer",
            bv(24680),
            add("owner", 8296),
        )
        pre = [
            lo("layer", bv(28)),
            lo("pos", bv(2048)),
            le("sp", add("sp", 912)),
            le("owner", add("owner", 69736)),
            f"(or {le(add('owner', 69736), 'sp')} {le(add('sp', 912), 'owner')})",
            eq(eq("layer", bv(27)), "true" if last else "false"),
            field(add("owner", 24), 8, bv(28)),
            field(add("owner", 48), 8, "layer"),
            field(add("owner", 40), 8, "pos"),
            field(add("sp", 88), 8, add("owner", 40)),
            field(add("sp", 152), 8, "pos"),
        ]
        s.trace(callee, [False, not last])
        reads = [(add("owner", 24), 8), (add("owner", 48), 8)]
        if last:
            reads += [(add("sp", 88), 8), (add("owner", 40), 8)]
        reads += [(add("sp", 152), 8)]
        # Reads of mutable cursor fields precede writes to them. The final
        # position reload is in the separated caller frame.
        stores = [(add("owner", 40), 8)] if last else []
        stores += [(add("owner", 48), 8), ("sp", 8)]
        order = [0, 0, 0, 0, 2] if last else [0, 0, 1]
        vals = [
            add("owner", 24),
            "layer",
            "pos",
            add("owner", 8296),
            bv(2048),
            add("owner", 61544),
            bv(2048),
            add("owner", 24680),
        ]
        save(
            "last_layer_publication" if last else "earlier_layer_publication",
            s,
            pre,
            {
                "guard": both(*s.guard),
                "native_arguments": both(*(eq(s.x[i], v) for i, v in enumerate(vals))),
                "ninth_argument": eq(word_at(s.mem, "sp", 8), bv(2048)),
                "next_cursor": eq(
                    word_at(s.mem, add("owner", 48), 8),
                    bv(0) if last else add("layer", 1),
                ),
                "next_position": eq(
                    word_at(s.mem, add("owner", 40), 8),
                    add("pos", 1) if last else "pos",
                ),
                "only_declared_stores": footprint(s.stores, stores),
                "all_reads": footprint(s.reads, reads),
                "read_order": str(s.store_count_at_reads == order).lower(),
                "actual_return": eq(s.x[30], bv(entry + 0x130C)),
            },
        )
    s = Status(code, entry + 0x130C)
    s.x[0], s.x[19], s.x[23] = bv(255), "owner", bv(24680)
    pre = [field(add("sp", 168), 8, add("owner", 32872))]
    s.trace(matrix, [False])
    save(
        "output_matrix",
        s,
        pre,
        {
            "success_route": both(*s.guard),
            "caller_arguments": both(
                *(
                    eq(s.x[i], v)
                    for i, v in enumerate(
                        (
                            slot,
                            add("owner", 24680),
                            bv(2048),
                            add("owner", 32872),
                            bv(1024),
                        )
                    )
                )
            ),
            "only_saved_target_load": footprint(s.reads, [(add("sp", 168), 8)]),
            "no_writes": str(not s.stores).lower(),
            "return": eq(s.x[30], bv(entry + 0x1334)),
        },
    )
    return groups
