"""Bind the real workspace allocation and packet parse to the verified formatter and encode caller."""

from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, bits, plus, rd
from kv_lifetime_machine import require
from format_machine import FormatTrace
from chat_format_cuts import same, bank, stores, le

ALLOC, HOOK = 0xB0F1E0, 0xB0F1E4
UTF, CORE, CHAT = 0xB3C408, 0xB950C0, 0xB0B57C
W = 0x10350
TEMP = 0x10258


class Service(FormatTrace):
    def __init__(self, p, pc):
        super().__init__(p, pc)
        self.cells = {}

    def store(self, ptr, n, v):
        if isinstance(ptr, Stack):
            for k in range(n // 8):
                self.cells[ptr.offset + k] = app(
                    f"(_ extract {8 * k + 7} {8 * k})", bits(v)
                )
            self.stores.append((ptr, n, v))
        else:
            super().store(ptr, n, v)

    def read(self, ptr, n):
        if not isinstance(ptr, Stack):
            return rd(ptr, n)
        lanes = [
            self.cells.get(ptr.offset + k, rd(plus(ptr, k), 8))
            for k in reversed(range(n // 8))
        ]
        return app("concat", *lanes) if len(lanes) > 1 else lanes[0]

    def call(self, target, site):
        if target not in (HOOK, ALLOC):
            return super().call(target, site)
        self.calls.append((target, tuple(self.x[:4]), ()))
        for i in (*range(19), 30):
            name = f"call_{site:x}_{i}"
            self.x[i] = name
            self.fresh.add(name)
        self.flags = {}

    def returned(self, pc):
        t = self.at(pc)
        for i in (*range(19), 30):
            t.x[i] = f"r{i}"
        t.flags = {}
        return t


def evidence(programs):
    groups = {}

    def save(label, t, pre, route, **facts):
        groups[label] = (pre, join(*t.conditions), route, facts)

    p = programs["workspace"]
    entry = FormatTrace(p, 0xB12BD4)
    entry.sp = Stack(144)
    entry.x[8] = Stack(W)
    entry.walk({0xB3BB70})
    save(
        "workspace_public_entry",
        entry,
        "true",
        "true",
        owner=bank(entry, {19: Stack(W)}),
    )
    require(
        all(
            "x19" not in [ins.reg_name(r) for r in ins.regs_access()[1]]
            for pc, ins in p.items()
            if 0xB12C10 <= pc < 0xB12C98
        ),
        "workspace owner overwritten before target allocation",
    )
    w = Service(p, 0xB12C98)
    w.x[19] = Stack(W)
    w.walk({ALLOC})
    save(
        "template_allocation",
        w,
        "true",
        "true",
        abi=bank(w, {0: bv(32768), 1: bv(1), 30: bv(0xB12CA4)}),
    )
    w = w.returned(0xB12CA4)
    w.x[0] = "heap"
    w.walk({0xB12D74})
    allocated = join(
        *(
            app("distinct", name, bv(0))
            for name in (
                "heap",
                "call_b12cb8_0",
                "call_b12cd0_0",
                "call_b12ce8_0",
                "call_b12d04_0",
            )
        )
    )
    save(
        "workspace_returns_template",
        w,
        "true",
        allocated,
        pointer=eq(w.read(Stack(W + 0x38), 64), "heap"),
        capacity=eq(w.read(Stack(W + 0x40), 64), bv(32768)),
    )
    p = programs["session"]
    # These are the two frame-relative bases initialized on this normal session
    # path. The constructor and memcpy calls below retain the ABI save bank.
    b = Service(p, 0xB0CB48)
    b.sp = Stack(0)
    b.x[8] = bv(0)
    b.walk({0xB0CB58})
    save(
        "session_temporary_base",
        b,
        "true",
        "true",
        temporary=bank(b, {24: Stack(TEMP)}),
    )
    b = b.at(0xB0CC08)
    b.walk({0xB0CC18})
    save("session_workspace_base", b, "true", "true", workspace=bank(b, {26: Stack(W)}))
    b = b.at(0xB0D24C)
    b.walk({0xB12BD4})
    save(
        "session_calls_workspace",
        b,
        "true",
        "true",
        destination=bank(b, {8: Stack(W), 30: bv(0xB0D25C)}),
    )
    session = Service(p, 0xB0D268)
    session.sp = Stack(0)
    session.cells = w.cells.copy()
    session.x[24] = Stack(TEMP)
    session.x[26] = Stack(W)
    session.walk({0xB3DC04})
    save(
        "session_keeps_template_across_decoder",
        session,
        "true",
        "true",
        slot=eq(session.read(Stack(56), 64), "heap"),
        capacity=bank(session, {22: bv(32768)}),
    )
    session = session.returned(0xB0D31C)
    session.walk({0xB0D350})
    pair = Stack(W + 0x11068)
    save(
        "producer_borrows_template",
        session,
        "true",
        "true",
        pointer=eq(session.read(pair, 64), "heap"),
        capacity=eq(session.read(plus(pair, 8), 64), bv(32768)),
    )

    # The worker's x3 is the session producer, saved across its normal I/O
    # path in a private 8-byte slot at sp+48. Verify both physical endpoints.
    session = session.at(0xB0D364)
    session.walk({0xB05778})
    save(
        "session_passes_producer_to_worker",
        session,
        "true",
        "true",
        owner=bank(session, {3: Stack(W), 30: bv(0xB0D380)}),
    )
    worker = Service(programs["worker"], 0xB057B4)
    worker.sp = Stack(0)
    worker.x[3] = "owner"
    worker.walk({0xB057BC})
    save(
        "worker_preserves_producer_argument",
        worker,
        "true",
        "true",
        reg=bank(worker, {24: "owner"}),
    )
    worker = worker.at(0xB058B0)
    worker.walk({0xB058B4})
    save(
        "worker_producer_spill",
        worker,
        "true",
        "true",
        slot=eq(worker.read(Stack(48), 64), "owner"),
    )
    worker = worker.at(0xB05CC0)
    worker.x[29] = Stack(0x820)
    worker.walk({0xB0E054})
    save(
        "worker_serves_with_saved_producer",
        worker,
        "true",
        "true",
        arg=bank(worker, {2: "owner", 30: bv(0xB05CF8)}),
    )
    p = programs["serve"]
    start = Service(p, 0xB0E0E0)
    start.x[2] = "owner"
    start.walk({0xB0E0E4})
    save("serve_keeps_producer", start, "true", "true", arg=bank(start, {28: "owner"}))
    t = Service(p, 0xB0E1C8)
    t.sp = Stack(0)
    t.x[29] = Stack(96)
    t.x[26] = "pkt"
    t.x[27] = "wirelen"
    t.x[28] = "owner"
    t.x[21] = "reply"
    t.x[23] = "outlen"
    length = join(le(bv(17), "wirelen"), le("wirelen", bv(16401)))
    q = t.at(t.pc).walk({0xB0E1E0})
    save("packet_size_reject", q, "true", app("not", length), writes=stores(q, []))
    magic = [eq(rd(plus("pkt", 9 + j), 8), bv(b, 8)) for j, b in enumerate(b"ZNR1")]
    # REV reads the four big-endian budget octets as one little-endian load.
    word = rd(plus("pkt", 13), 32)
    tok = app(
        "concat", *(app(f"(_ extract {k + 7} {k})", word) for k in (0, 8, 16, 24))
    )
    budget = join(le(bv(1, 32), tok), le(tok, bv(256, 32)))
    for k, pc in enumerate((0xB0E214, 0xB0E220, 0xB0E22C, 0xB0E238)):
        q = t.at(t.pc).walk({0xB0E2E0}, [0xB0E1DC, pc])
        save(
            "packet_magic_failure_" + str(k),
            q,
            length,
            join(*magic[:k], app("not", magic[k])),
            writes=stores(q, []),
        )
    q = t.at(t.pc).walk({0xB0E2E0}, [0xB0E1DC, 0xB0E24C])
    save(
        "packet_budget_reject",
        q,
        length,
        join(*magic, app("not", budget)),
        writes=stores(q, []),
    )
    q = t.at(t.pc).walk({UTF}, [0xB0E1DC])
    save(
        "producer_utf8_payload",
        q,
        "true",
        join(length, *magic, budget),
        abi=bank(
            q,
            {
                0: plus("pkt", 17),
                1: plus("wirelen", -17),
                8: Stack(64),
                30: bv(0xB0E264),
            },
        ),
        saved_budget=eq(q.read(Stack(32), 64), app("(_ zero_extend 32)", tok)),
    )
    z = q.returned(0xB0E264)
    z.store(Stack(64), 64, bv(0))
    reject = z.at(z.pc).walk({0xB0E3A8}, [0xB0E268])
    save("producer_utf8_reject", reject, "true", "true", writes=stores(reject, []))
    z = q.returned(0xB0E264)
    z.store(Stack(64), 64, plus("pkt", 17))
    z.store(Stack(72), 64, plus("wirelen", -17))
    z = z.at(z.pc).walk({CHAT})
    save(
        "producer_chat_no_system",
        z,
        app("distinct", plus("pkt", 17), bv(0)),
        "true",
        args=bank(
            z,
            {
                0: "owner",
                1: bv(0),
                3: plus("pkt", 17),
                4: plus("wirelen", -17),
                5: plus("owner", 0x11068),
                6: plus("reply", 10),
                7: "outlen",
                8: Stack(40),
                30: bv(0xB0E2BC),
            },
        ),
        limits=same(
            (z.read(Stack(0), 64), Stack(64)),
            (z.read(Stack(64), 64), bv(16384)),
            (z.read(Stack(72), 64), bv(2048)),
            (z.read(Stack(80), 64), bv(61440)),
        ),
        budget=eq(z.read(Stack(8), 64), app("(_ zero_extend 32)", tok)),
    )

    p = programs["token_utf8"]
    u = FormatTrace(p, UTF)
    u.sp = Stack(64)
    u.x[0] = "strptr"
    u.x[1] = "bytes"
    u.x[8] = "res"
    u.walk({CORE})
    save(
        "utf8_calls_core",
        u,
        "true",
        "true",
        abi=bank(u, {0: "strptr", 1: "bytes", 8: Stack(8), 30: bv(0xB3C424)}),
    )
    for good in (False, True):
        v = u.at(0xB3C424)
        for i in (*range(19), 30):
            v.x[i] = f"call_utf_return_{i}"
        v.store(Stack(8), 64, bv(0 if good else 1))
        if good:
            v.store(Stack(16), 64, "strptr")
            v.store(Stack(24), 64, "bytes")
        v = v.at(v.pc).walk({None}, [0xB3C428] if good else [])
        want = (
            [("res", 64, "strptr"), (plus("res", 8), 64, "bytes")]
            if good
            else [(plus("res", 8), 8, bv(3, 8)), ("res", 64, bv(0))]
        )
        save(
            "utf8_" + ("accept" if good else "reject"),
            v,
            "true",
            "true",
            result=stores(v, want),
            abi=same(
                (v.sp, Stack(64)),
                (v.ret, "r30"),
                *[(v.x[i], f"r{i}") for i in range(19, 30)],
            ),
        )
    return groups


def worker_spill(program):
    """Find every direct store that can occur between the producer spill and reload."""
    from collections import defaultdict
    from capstone.arm64 import ARM64_OP_MEM

    first, last = 0xB058B4, 0xB05CC0
    succ = {}
    pred = defaultdict(list)
    for pc, ins in program.items():
        op = ins.mnemonic
        dest = [] if op == "ret" else [ins.operands[0].imm] if op == "b" else [pc + 4]
        if op.startswith("b.") or op in ("tbz", "tbnz", "cbz", "cbnz"):
            dest.append(ins.operands[-1].imm)
        succ[pc] = dest
        for d in dest:
            pred[d].append(pc)

    def reachable(edges, root):
        seen = set()
        todo = [root]
        while todo:
            pc = todo.pop()
            if pc in seen:
                continue
            seen.add(pc)
            todo.extend(edges.get(pc, []))
        return seen

    active = reachable(succ, first) & reachable(pred, last)
    stores_seen = []
    calls = []
    for pc in sorted(active):
        ins = program[pc]
        require(
            "sp" not in [ins.reg_name(r) for r in ins.regs_access()[1]],
            "worker changed SP before producer reload",
        )
        if ins.mnemonic in ("bl", "blr"):
            calls.append(hex(pc))
        if not ins.mnemonic.startswith("st"):
            continue
        mem = next(x for x in ins.operands if x.type == ARM64_OP_MEM)
        require(
            ins.reg_name(mem.mem.base) == "sp"
            and not mem.mem.index
            and not ins.writeback,
            "nonlocal worker store",
        )
        src = ins.reg_name(ins.operands[0].reg)
        count = 2 if ins.mnemonic == "stp" else 1
        width = (
            1 if ins.mnemonic == "strb" else {"d": 8, "q": 16, "x": 8, "w": 4}[src[0]]
        )
        low = mem.mem.disp
        high = low + count * width
        stores_seen.append((hex(pc), low, high))
    return dict(
        cfg_instructions=len(active),
        external_calls=calls,
        direct_store_count=len(stores_seen),
        spill_preserved=all(hi <= 48 or lo >= 56 for _, lo, hi in stores_seen),
    )
