"""Bind the generated-token and logits allocations to the production producer descriptors."""

import struct

from chat_input_handoff import ALLOC, Service, TEMP, W
from check_decoder import integration
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq, join
from kv_lifetime_machine import require
from prefill_machine import Stack, bits, declarations, plus, uf_declarations


def geometry(workspace, session, image, solver):
    owner = Service(workspace, 0xB12C7C)
    owner.x[19] = Stack(W)
    owner.walk({0xB12D74})
    allocations = [(args[0], args[1]) for dest, args, _ in owner.calls if dest == ALLOC]
    require(len(allocations) == 6, "incorrect number of allocation calls")
    scope = Service(session, 0xB0D268)
    scope.sp, scope.x[24], scope.x[26] = Stack(0), Stack(TEMP), Stack(W)
    scope.cells = owner.cells.copy()
    scope.walk({0xB3DC04})
    context = scope.x[4]
    scope = scope.returned(0xB0D2E8)
    scope.walk({0xB8D220})
    copy = (scope.x[0], scope.x[1], scope.x[2])
    scope = scope.returned(0xB0D31C)
    scope.walk({0xB0D350})
    base = Stack(W + 0x11068)
    facts = {
        "context": eq(context, bv(2048)),
        "generated_allocation": join(
            eq(allocations[0][0], bv(4 * 256)), eq(allocations[0][1], bv(4))
        ),
        "logits_allocation": join(
            eq(allocations[-1][0], bv(4 * 151936)), eq(allocations[-1][1], bv(4))
        ),
        "constructor_copy": join(
            eq(bits(copy[0]), bits(Stack(W + 24))),
            eq(bits(copy[1]), bits(Stack(0x21440 + 24))),
            eq(copy[2], bv(0x11050)),
        ),
    }
    for name, offset, call, count in (
        ("generated", 32, 0xB12C88, 256),
        ("logits", 80, 0xB12D04, 151936),
    ):
        facts[name + "_pointer"] = eq(
            scope.read(plus(base, offset), 64), f"call_{call:x}_0"
        )
        facts[name + "_count"] = eq(scope.read(plus(base, offset + 8), 64), bv(count))
    # Select the actual little-endian SIMD constants used in publishing the Vec fields.
    literal_facts = []
    for address in (0x200270, 0x200370, 0x2004B0, 0x2006D0):
        raw = integration.native.elf._linked_data(image, address, 16, 4)
        literal_facts.append(
            eq(app("read128", bv(address)), bv(int.from_bytes(raw, "little"), 128))
        )
    domain = join(*owner.conditions, *scope.conditions)
    names = {"frame", *(f"r{i}" for i in range(31)), *owner.fresh, *scope.fresh}
    smt = (
        uf_declarations()
        + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
        + declarations(names)
        + f"(assert {join(*literal_facts)})\n(assert {domain})\n"
    )
    goals = {"ordinary_route": "true", **{k: app("not", v) for k, v in facts.items()}}
    smt += "".join(
        f"(push)(assert {goal})(check-sat)(pop)\n" for goal in goals.values()
    )
    return dict(zip(goals, solve(solver, smt), strict=True))


def check(raw, layout, image, solver):
    def run(data):
        tables = [
            decode(data[n], int(layout[n]["pc"], 16)) for n in ("workspace", "session")
        ]
        return geometry(*tables, image, solver)

    good = run(raw)
    require(
        all(
            v == ("sat" if k == "ordinary_route" else "unsat") for k, v in good.items()
        ),
        str(good),
    )
    controls = []
    for name, unit, pc, word, field in (
        (
            "halve_generated_allocation",
            "workspace",
            0xB12C80,
            0x52804000,
            "generated_allocation",
        ),
        (
            "use_prompt_as_generated",
            "session",
            0xB0D330,
            0xA908A137,
            "generated_pointer",
        ),
        ("short_logits_extent", "workspace", 0xB12D68, 0x72A00028, "logits_count"),
    ):
        copy = bytearray(raw[unit])
        at = pc - int(layout[unit]["pc"], 16)
        require(
            struct.unpack_from("<I", copy, at)[0] != word, "stale descriptor mutation"
        )
        struct.pack_into("<I", copy, at, word)
        bad = run(raw | {unit: copy})
        require(
            bad["ordinary_route"] == "sat" and bad[field] == "sat",
            "ineffective mutation: " + name,
        )
        controls.append(name)
    return {"checks": good, "rejected_controls": controls}
