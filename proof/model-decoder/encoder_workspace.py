"""Propagate successful allocator returns through the real workspace and producer slice descriptors."""

import struct
from chat_format_cuts import bank
from chat_input_handoff import Service, ALLOC, W, TEMP
from check_decoder import integration
from check_large_zero import solve
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import require
from prefill_machine import Stack, declarations, plus, uf_declarations


def check(programs, image, solver, mutated=False):
    workspace = Service(programs["workspace"], 0xB12C98)
    workspace.x[19] = Stack(W)
    workspace.walk({0xB12D74})
    mem = [args for target, args, _ in workspace.calls if target == ALLOC]
    expected = [(32768, 1), (524288, 4), (131072, 1), (8192, 4), (607744, 4)]
    require(len(mem) == len(expected), "unexpected number of allocator calls")
    sites = [0xB12CA0, 0xB12CB8, 0xB12CD0, 0xB12CE8, 0xB12D04]
    ptr = [f"call_{pc:x}_0" for pc in sites]
    good = join(*(app("distinct", p, bv(0)) for p in ptr))
    conditions = join(*workspace.conditions)
    facts = {"allocator_route": eq(conditions, good)}
    for i, (size, align) in enumerate(expected):
        facts[f"allocation_{i}"] = join(
            eq(mem[i][0], bv(size)), eq(mem[i][1], bv(align))
        )
    s = Service(programs["session"], 0xB0D268)
    s.sp = Stack(0)
    s.x[24] = Stack(TEMP)
    s.x[26] = Stack(W)
    s.cells = workspace.cells.copy()
    s.walk({0xB3DC04})
    # The constructor writes to SP+0x21440; its normal copy destination
    # starts at W+0x18. The saved pointer/length bank in SP+[0,64) is disjoint.
    facts["constructor_destination"] = bank(s, {8: Stack(0x21440)})
    s = s.returned(0xB0D2E8)
    s.walk({0xB8D220})
    facts["workspace_copy"] = bank(
        s, {0: Stack(W + 0x18), 1: Stack(0x21440 + 0x18), 2: bv(0x11050)}
    )
    normal = join(*s.conditions)
    s = s.returned(0xB0D31C)
    s.walk({0xB0D350})
    base = Stack(W + 0x11068)
    for name, at, value, n in (
        ("template", 0, ptr[0], 32768),
        ("tokens", 16, ptr[3], 2048),
        ("scratch", 48, ptr[1], 131072),
        ("normalized", 64, ptr[2], 131072),
    ):
        facts[name] = join(
            eq(s.read(plus(base, at), 64), value),
            eq(s.read(plus(base, at + 8), 64), bv(n)),
        )
    literals = []
    for offset in (0x270, 0x370, 0x4B0, 0x6D0):
        at = 0x200000 + offset
        lo, hi = struct.unpack(
            "<2Q", integration.native.elf._linked_data(image, at, 16, 4)
        )
        literals.append(eq(app("read128", bv(at)), bv(lo + (hi << 64), 128)))
    common = (
        uf_declarations() + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
    )
    common += declarations(
        {"frame"} | set(workspace.fresh) | set(s.fresh) | {f"r{i}" for i in range(31)}
    )
    query = common + f"(assert {join(*literals)})\n"
    qs = {
        "feasible": conditions,
        "constructor_return_feasible": join(conditions, normal),
        **{
            k: join(good, app("not", v)) if k != "allocator_route" else app("not", v)
            for k, v in facts.items()
        },
    }
    answers = dict(
        zip(
            qs,
            solve(
                solver,
                query
                + "".join(f"(push)(assert {v})(check-sat)(pop)\n" for v in qs.values()),
            ),
            strict=True,
        )
    )
    if not mutated:
        require(
            all(
                v == ("sat" if k.endswith("feasible") else "unsat")
                for k, v in answers.items()
            ),
            "workspace capacity mismatch: " + str(answers),
        )
    return answers
