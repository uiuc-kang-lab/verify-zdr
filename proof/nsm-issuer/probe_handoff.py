"""Propagate a worker's five live handle bytes into the actual evidence call."""

from accepted_socket_machine import Address, analyze
from kv_lifetime_machine import decoded, require
from request_execution import Request

# Coordinates relative to the bottom of LinuxPlatform::session's completed
# frame. The checked callees grow the machine stack towards lower addresses.
WORKER, PROTOCOL, SERVER, EVIDENCE = 0xB0CA58, 0xB05778, 0xB0E428, 0xB139A4
FD, POISON, BORROW = 72, 76, -2112
ISSUER_SP, BINDING, OUTPUT = -3312, -2768, -2280


def handoff(image, elf):
    table, _ = elf.machine.symbols(image)
    state = {
        "sp": Address("stack"),
        "x29": Address("stack", 0x324C0),
        ("cell", FD): "kernel openat fd",
        ("cell", POISON): 0,
    }
    slots = {FD: 4, POISON: 1, BORROW: 8}
    stages = (
        (WORKER, 0xB0CAB0, 0xB0D37C, PROTOCOL, {"sp": 0, "x2": FD}),
        (PROTOCOL, PROTOCOL, 0xB0599C, SERVER, {"sp": -2176, "x0": BORROW}),
        (
            SERVER,
            SERVER,
            0xB0E77C,
            EVIDENCE,
            {"sp": ISSUER_SP, "x0": FD, "x1": BINDING, "x8": OUTPUT},
        ),
    )
    results = []
    for base, start, stop, callee, expected in stages:
        matches = [s for s in table if s["address"] == base]
        require(len(matches) == 1, "ambiguous caller symbol")
        code = decoded(elf._linked_data(image, base, matches[0]["size"], 5), base)
        p = code[stop]
        require(
            p.mnemonic == "bl" and p.operands[0].imm == callee,
            "incorrect native handoff target",
        )
        states, unknown, calls = analyze(code, start, stop, state, slots)
        require(not unknown, "unclassified explicit memory write before evidence")
        state = states[stop].copy()
        for reg, off in expected.items():
            require(
                state.get(reg) == Address("stack", off),
                f"incorrect {reg} entering {callee:#x}",
            )
        require(
            state.get(("cell", FD)) == "kernel openat fd"
            and state.get(("cell", POISON)) == 0,
            "worker handle overwritten on a reaching path",
        )
        if base != WORKER:
            require(
                state.get(("cell", BORROW)) == Address("stack", FD),
                "wrong handle stored in server receiver",
            )
        if base == SERVER:
            nested = []
            for call_site, target in ((0xB0E6A0, 0xB0837C), (0xB0E720, 0xB080E0)):
                require(
                    dict(calls).get(call_site) == target, "wrong Noise primitive target"
                )
                entry = states[call_site].copy()
                require(entry["x0"] == Address("stack", BORROW), "wrong Noise receiver")
                symbol = next(s for s in table if s["address"] == target)
                body = decoded(
                    elf._linked_data(image, target, symbol["size"], 5), target
                )
                for pc, i in body.items():
                    if i.mnemonic != "ret":
                        continue
                    inside, writes, leaves = analyze(body, target, pc, entry, slots)
                    require(not writes, "unknown store in Noise primitive adapter")
                    out = inside[pc]
                    require(
                        all(out.get(("cell", k)) == state[("cell", k)] for k in slots),
                        "Noise adapter damages evidence handle or its borrow",
                    )
                    nested.append(
                        {
                            "entry": hex(target),
                            "ret": hex(pc),
                            "sites": len(inside),
                            "callees": [[hex(k), hex(t)] for k, t in sorted(leaves)],
                        }
                    )
        results.append(
            {
                "caller": hex(base),
                "entry": hex(start),
                "call_pc": hex(stop),
                "target": hex(callee),
                "relevant_instructions": len(states),
                "ordinary_calls": [[hex(pc), hex(t)] for pc, t in sorted(calls)],
            }
        )
    results[-1]["noise_adapter_returns"] = nested
    # The receiver passed to generate and build_responder contains the evidence
    # handle before the Noise state. Inspect both actual field selections.
    for addr, expected in {
        0xB08390: "ldr x9, [x0, #8]!",
        0xB080FC: "ldr x8, [x0, #8]",
    }.items():
        ins = decoded(elf._linked_data(image, addr, 4, 5), addr)[addr]
        require(
            (ins.mnemonic + " " + ins.op_str) == expected,
            "Noise primitive subobject differs",
        )
    return results


class RequestAtWorker(Request):
    """Instantiate the existing complete request proof at the three derived pointers."""

    def region(self, name, witness, size, writable=True):
        if name == "stack":
            self.worker_witness = witness + size - ISSUER_SP
        off = {"issuer": FD, "binding": BINDING, "result": OUTPUT}.get(name)
        if off is not None:
            witness = self.worker_witness + off
        area = super().region(name, witness, size, writable)
        if off is not None:
            self.domain.append(
                self.a.equal(area.pointer, self.worker_base + self.bv(off % (1 << 64)))
            )
        if name == "stack":
            self.worker_base = area.pointer + self.bv(size - ISSUER_SP)
        return area

    def symbol(self, name, witness, bits=64):
        if name == "descriptor":
            fd = super().symbol("nonnegative_openat_fd", 37, 32)
            self.domain.append(self.a.bvsge(fd, self.bv(0, 32)))
            return fd
        return super().symbol(name, witness, bits)

    def initialize(self):
        super().initialize()
        self.domain.append(
            self.a.bvuge(self.worker_base, self.bv(-ISSUER_SP + self.stack.size))
        )
        self.reg(self.r.x30, self.bv(0xB0E780))
