"""Resolve one AVX2/ERMS loader class and replay the entire authenticated entry."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from functools import partial
from types import SimpleNamespace
from triton import Instruction

from check_startup_descriptor import read_rows
from check_complete_auth_entry import execute
from check_auth_first_read import prepare, extend
from check_auth_record_handoff import deliver_record
from check_entry_environment import CACHE
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_guest_vdso_clock import extract, enrolled_elf
from check_recipient_slot_count import Machine, substitute

# Read-only after startup. These are effective loader-policy words, not raw
# CPUID leaves. All four linked resolutions must agree on the SAME record.
FEATURES = {0xebe648: (4, 0x328), 0xebe66c: (1, 0x20), 0xebe754: (4, 0x200),
            0xebe62d: (1, 0), 0xebe62e: (1, 0)}
TARGETS = {0xeacaf8: (0xdc04c0, 0xdc3b40), 0xeacb20: (0xdc1290, 0xdd40a0),
           0xeacb30: (0xdc1370, 0xdda600), 0xeacb00: (0xdc0e60, 0xdc7800)}


class Avx2:
    def __init__(self, image, tail=None, features=None):
        self.tail = tail
        self.features = FEATURES if features is None else features
        self.slots = {}
        for slot, (resolver, target) in TARGETS.items():
            require(image.irelative.get(slot) == resolver, "different linked IFUNC slot")
            raw = bytes(resolver)+image.load(resolver, image.sizes[resolver], 5)+bytes(15)
            m = Machine(raw)
            m.setreg("rsp", 0x51112228)
            m.put(0x51112228, 8, 0x60000000)
            for addr, (width, value) in self.features.items():
                m.put(addr, width, value)
            pc = resolver
            while resolver <= pc < resolver+image.sizes[resolver]:
                pc = m.step(pc)
            require(pc == 0x60000000 and m.get("rax") == target, "different AVX2 resolver decision")
            self.slots[slot] = target

    def prepare(self, m, readable, writable):
        for addr, (width, value) in self.features.items():
            m.put(addr, width, value)
        # The linked glibc uses these public tuning values for memset.
        for addr in (0xeb3700, 0xeb8cd8):
            m.put(addr, 8, 4096)
        for slot, target in self.slots.items():
            m.put(slot, 8, target)
        if self.tail:
            self.tail.prepare(m, readable, writable)

    def extend(self, m, image, readable, writable):
        if self.tail:
            return self.tail.extend(m, image, readable, writable)
        require(m.fixed(m.mem(CACHE, 2)) == 0 and m.fixed(m.mem(CACHE+128, 8)) == 0,
                "different terminal allocator state")


def register_instruction(m, ins):
    if ins.getOpcode()[:5] == bytes.fromhex("c4e268f5c1"):
        m.cpu.disassembly(ins)
        require(ins.getDisassembly() == "bzhi eax, ecx, edx", "different BZHI")
        a, cpu, r = m.a, m.cpu, m.r
        index = a.zx(24, cpu.getRegisterAst(r.dl))
        source = cpu.getRegisterAst(r.ecx)
        full = a.bvuge(index, a.bv(32, 32))
        mask = (a.bv(1, 32) << index) - 1
        result = a.ite(full, source, source & mask)
        for reg, value in ((r.rax, a.zx(32, result)), (r.sf, a.extract(31, 31, result)),
                           (r.zf, a.ite(result==0, a.bv(1, 1), a.bv(0, 1))),
                           (r.cf, a.ite(full, a.bv(1, 1), a.bv(0, 1)))):
            cpu.assignSymbolicExpressionToRegister(cpu.newSymbolicExpression(value), reg)
        for reg in (r.af, r.pf):
            cpu.symbolizeRegister(reg)
        m.setreg("of", 0)
        m.setreg("rip", ins.getAddress()+5)
        return True
    if ins.getOpcode()[:3] != bytes.fromhex("c5f877"):
        return False
    m.cpu.disassembly(ins)
    require(ins.getDisassembly() == "vzeroupper" and not ins.getOperands(), "different VZEROUPPER")
    for index in range(16):
        reg = getattr(m.r, f"zmm{index}")
        low = m.cpu.getRegisterAst(getattr(m.r, f"xmm{index}"))
        value = m.a.zx(384, low)
        m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value), reg)
    m.setreg("rip", ins.getAddress()+3)
    return True


def isa_controls():
    m = Machine(b"")
    a, cpu, r = m.a, m.cpu, m.r
    x = a.variable(cpu.symbolizeRegister(r.rcx))
    y = a.variable(cpu.symbolizeRegister(r.rdx))
    require(register_instruction(m, Instruction(0x100, bytes.fromhex("c4e268f5c1"))), "missing BZHI model")
    result = cpu.getRegisterAst(r.rax)
    index = a.extract(7, 0, y)
    for bit in range(32):
        preserved = a.ite(a.bvugt(index, a.bv(bit, 8)), a.extract(bit, bit, x), a.bv(0, 1))
        m.require(a.extract(bit, bit, result) == preserved, "wrong indexed result bit")
    m.require(a.land([a.extract(63, 32, result) == 0,
                      (cpu.getRegisterAst(r.cf) == 1) == a.bvuge(index, a.bv(32, 8)),
                      (cpu.getRegisterAst(r.zf) == 1) == (result == 0),
                      cpu.getRegisterAst(r.sf) == a.extract(31, 31, result),
                      cpu.getRegisterAst(r.of) == 0]), "wrong BZHI result or flags")
    require(m.get("rip") == 0x105 and all(cpu.getRegisterAst(reg).isSymbolized() for reg in (r.af, r.pf)),
            "undefined BZHI flags must remain unconstrained")
    registers = [getattr(r, f"zmm{i}") for i in range(32)]
    old = [a.variable(cpu.symbolizeRegister(reg)) for reg in registers]
    require(register_instruction(m, Instruction(0x200, bytes.fromhex("c5f877"))), "missing VZEROUPPER model")
    for i, (reg, before) in enumerate(zip(registers, old)):
        expected = before & ((1 << 128)-1) if i < 16 else before
        m.require(cpu.getRegisterAst(reg) == expected, "wrong vector lane clear")
    require(m.get("rip") == 0x203, "wrong VZEROUPPER width")
    require(not register_instruction(m, Instruction(0x100, bytes.fromhex("c4e268f5c0"))),
            "accepted a different BZHI encoding")


def digest(trace):
    return sha256(json.dumps(trace, separators=(",", ":")).encode()).hexdigest()


def through_record(m, image, readable, writable):
    arguments = (m, image, readable, writable)
    before, events = extend(*arguments, instruction_model=register_instruction)
    _, handoff = deliver_record(*arguments, before, events, instruction_model=register_instruction)
    return before, events, handoff


def check(client, kernel):
    image = Image(client)
    require(sha256(image.data).hexdigest() == DIRECT_CLIENT, "different client")
    vdso = extract(enrolled_elf(kernel))
    isa_controls()
    archive = Path(__file__).resolve().parent / "startup-census-fixture"
    census = "8eaab429f58c5d3caba4b5cfe08c7b293881cdc02489d71a9de9bc85b2db8f2d"
    signed = [read_rows(archive/arm/"reply.bin", census)[-5:] for arm in ("admitted", "refused")]
    profile = Avx2(image)
    for match in (False, True):
        expected = dict(entry=273, first_copy=52, clock=68, deadline=475,
                        free=80 if match else 66, role=581, second_copy=64)
        a, parts, _ = execute(image, vdso, 0, match, profile, register_instruction)
        b, fees, _ = execute(image, vdso, 1, match, profile, register_instruction)
        require(a == b and parts == fees == expected, "different initial AVX2 schedule")
        expected_hash = ("4de78f083741025bc4fcd7ad2051489e232eefb7ec4475492fcecd5fc1fc2e95" if match else
                         "541291caedd1bd28631087466ed4aad464f1f55fda1ecf2ce1176328b12a71de")
        require(digest(a) == expected_hash, "different AVX2 schedule digest")
        print(json.dumps({"key_match": match, "count": len(a), "parts": parts, "trace": digest(a)}), flush=True)
    extended = {
        (False, False): "2d5adbbd8b0e063b5a4d6ee3cf13f6463d81afdfaa457645a03d658120cfcbf6",
        (False, True): "55bbbe90f320ccef805d2885e30cac65d64adae46b70c7b58be5c50c78943fd3",
        (True, False): "52998a591e8f96ece6d835d5d62c7d20ba3756e50a301d4c47684f39d40ab6bb",
        (True, True): "c7629be36c81254cc3086f171e69ba01bc978932a584ee5bf7c5340b7a19aaa9",
    }
    for warm in (False, True):
        tail = SimpleNamespace(prepare=partial(prepare, warm=warm, resolved_memset=0xdc7800),
                               extend=through_record)
        active = Avx2(image, tail)
        for match in (False, True):
            a, parts, (b, events, handoff) = execute(image, vdso, 0, match, active, register_instruction)
            c, fees, (d, other, other_handoff) = execute(image, vdso, 1, match, active, register_instruction)
            require(a == c and b == d and fees == parts and other == events and handoff == other_handoff
                    and all(s == events for s in signed),
                    "different native first-read schedule or census")
            require((len(a), len(b)) == (1612 if match else 1579, 1449-int(warm))
                    and digest(a+b) == extended[warm, match], "different composed AVX2 schedule")
            require(len(handoff) == 212 and digest(handoff) ==
                    "83a1a12af3fe9504f7da386ff2b2c48b66d583a23c7438a1be7564436e9132fb",
                    "different AVX2 record handoff")
            print(json.dumps({"statx_warm": warm, "key_match": match, "prefix": len(a), "suffix": len(b),
                              "pre_read": len(a+b), "trace": digest(a+b), "handoff": len(handoff),
                              "handoff_digest": digest(handoff), "through_prepare_call": len(a+b+handoff)}), flush=True)

    # Require a consistent data and code identity independently of the top-level ELF pin.
    no_bmi2 = {**FEATURES, 0xebe648: (4, 0x228)}
    changed = substitute(image, 0xdda656, bytes.fromhex("c1"), bytes.fromhex("c0"))
    shifted = substitute(image, 0xa793e8, b"\x39", b"\x3a")
    for run, expected in ((lambda: execute(shifted, vdso, 0, False, active, register_instruction),
                           "different private bytes passed into prepare"),
                          (lambda: Avx2(image, features=no_bmi2), "different AVX2 resolver decision"),
                          (lambda: execute(changed, vdso, 0, False, profile, register_instruction),
                           "unsupported dda652")):
        try:
            run()
        except ValueError as error:
            require(str(error).startswith(expected), f"wrong AVX2 control rejection: {error}")
        else:
            raise ValueError("accepted changed AVX2 configuration")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("kernel", type=Path)
    args = parser.parse_args()
    check(args.client, args.kernel)
