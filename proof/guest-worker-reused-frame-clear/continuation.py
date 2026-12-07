"""Continue the original resident-page release through the selected clearing wrapper."""
from types import FunctionType

from fault import FaultCPU
from image import require
from page import LINEAR, PHYS
from release import ReleaseCPU, allocate_head, release

PAGE = 4096
HEADER = 0x6FAF38
WORD_BELOW_SP = 3144


def projected_zva(cpu, address, cursor, block, old_byte):
    """Architectural normal-memory effect on one arbitrary byte of the selected frame."""
    op = cpu.img.at(HEADER)
    require((op.mnemonic, op.op_str) == ("dc", "zva, x0"), "different ZVA operation or operand")
    # The cursor is block-aligned. Unsigned subtraction works throughout the
    # mapped page and excludes every byte below the start of the selected block.
    return cpu.a.ite(cpu.a.bvult(address - cursor, block), cpu.a.bv(0, 8), old_byte)


def induction(img, solver, exponent):
    k = FaultCPU(img, solver)
    size = 4 << exponent
    base = k.base("aligned_page", LINEAR + 0x12000)
    k.domain.append((base & (PAGE - 1)) == 0)
    k.unsigned(base, 4096, (1 << 64) - 4096)
    ctl = k.word("dczid", exponent)
    k.domain.append((ctl & 31) == exponent)
    k.system["dczid_el0"] = ctl
    k.put("x0", base)
    k.start(img.symbol("clear_page"))
    k.to(HEADER)
    k.check(k.reg("x1") == size, k.reg("x0") == base)
    # Inductive hypothesis at an arbitrary reachable header, including the first.
    offset = k.word("completed_bytes", 0)
    k.unsigned(offset, 0, PAGE - size)
    k.domain.append((offset & (size - 1)) == 0)
    probe = k.word("arbitrary_byte_in_frame", 991)
    k.unsigned(probe, 0, PAGE - 1)
    initial = k.word("arbitrary_clear_entry_byte", 101, 8)
    zero = k.a.bv(0, 8)
    before = k.a.ite(k.a.bvult(probe, offset), zero, initial)
    k.put("x0", base + offset)
    after = projected_zva(k, base + probe, k.reg("x0"), k.reg("x1"), before)
    k.start(HEADER + 4)
    for pc in (HEADER + 4, HEADER + 8, HEADER + 12):
        k.step(pc)
    next_offset = offset + size
    k.check((base + offset) & (size - 1) == 0,
            k.reg("x0") == base + next_offset, k.reg("x1") == size,
            k.a.bvule(next_offset, k.a.bv(PAGE, 64)),
            after == k.a.ite(k.a.bvult(probe, next_offset), zero, initial),
            k.reg("pc") == k.a.ite(next_offset == PAGE, k.a.bv(HEADER + 16, 64), k.a.bv(HEADER, 64)))
    img.block(HEADER + 16, "ret")
    # The complete leaf contains no other memory write, call or LR/SP change.
    img.block(img.symbol("clear_page"), """
        mrs x1, dczid_el0
        and w1, w1, #0xf
        mov x2, #4
        lsl x1, x2, x1
        dc zva, x0
        add x0, x0, x1
        tst x0, #0xfff
        b.ne #0x6faf38
        ret""")
    require(not k.facts, "unexpected explicit memory access inside clear_page")
    return {"bytes_per_block": size, "blocks_to_complete": PAGE // size}


class LiveCPU(ReleaseCPU):
    def __init__(self, img, solver):
        self.named_inputs = {}
        self.continuation = None
        super().__init__(img, solver)

    def word(self, name, value, bits=64):
        # A concrete valuation selects the word's page in the parent trace.
        # The symbolic SP and PFN retain all values in the imposed domains.
        if name == "native_worker_close_sp":
            value = self.named_inputs["current_va"].evaluate() + 0x1200
        if name == "retired_byte_within_interval":
            value = 11016 - WORD_BELOW_SP
        term = super().word(name, value, bits)
        if name == "retired_byte_within_interval":
            self.domain.append(term == value)
        self.named_inputs[name] = term
        return term


def continue_allocation(k, page, zone, pcp, cpu, mt, count, pte, phys, ms):
    # This is the original allocator, still on the same CPU state and memory
    # produced by the original PTE removal and reference-count/free instructions.
    task = allocate_head(k, page, zone, pcp, cpu, mt, count, pte, phys, ms)
    direct = k.reg("x0")
    prior_sp = k.reg("sp")
    original = k.named_inputs["resident_stack_pte"]
    old_va = k.named_inputs["current_va"]
    word_va = k.named_inputs["native_worker_close_sp"] - WORD_BELOW_SP
    offset = word_va - old_va
    k.check(k.reg("pc") == k.img.symbol("__cpu_clear_user_page"),
            phys == (original & PHYS), direct == LINEAR + (phys - ms),
            (word_va & ~(PAGE - 1)) == old_va, (offset & 15) == 8,
            k.a.bvule(offset + 8, k.a.bv(PAGE, 64)),
            direct + offset - LINEAR + ms == phys + (word_va & (PAGE - 1)),
            k.at(pte, 8) == 0, k.at(page + 0x1C, 4) == 1)
    k.call(0x1B048, "clear_page", [direct], enter=True)
    k.check(k.reg("x30") == 0x1B04C)
    control = k.word("reached_dczid", 4)
    k.domain.append(k.a.bvule(control & 31, k.a.bv(9, 64)))
    k.system["dczid_el0"] = control
    k.to(HEADER)
    block = k.a.bvshl(k.a.bv(4, 64), control & 15)
    k.check(k.reg("x0") == direct, k.reg("x1") == block)
    # Instantiate the checked induction at its final iteration. The loop writes
    # only X0 and flags, preserves LR, and performs exactly PAGE / block ZVAs.
    # Track arbitrary contents at entry to the clear, without assuming old data.
    probe = k.word("reacquired_frame_byte", 301)
    k.unsigned(probe, 0, PAGE - 1)
    entry = k.word("byte_at_actual_clear_entry", 127, 8)
    last = k.a.bv(PAGE, 64) - block
    previous = k.a.ite(k.a.bvult(probe, last), k.a.bv(0, 8), entry)
    k.put("x0", direct + last)
    after = projected_zva(k, direct + probe, k.reg("x0"), k.reg("x1"), previous)
    k.start(HEADER + 4)
    k.to(0x1B050)
    k.check(k.reg("x30") == 0x147FF8)
    k.step(0x1B050)
    k.check(after == 0, k.reg("x0") == direct + PAGE, k.reg("sp") == prior_sp,
            k.reg("pc") == 0x147FF8, k.at(pte, 8) == 0, k.at(page + 0x1C, 4) == 1)
    k.continuation = True
    return task


def joined(img, solver, active):
    cpus = []
    def create(*args):
        k = LiveCPU(*args)
        cpus.append(k)
        return k
    # Substitute only a machine observer and a continuation after allocate_head.
    # No instruction or branch in release() or allocate_head() is replaced.
    checked = FunctionType(release.__code__, {**release.__globals__, "ReleaseCPU": create,
                                              "allocate_head": continue_allocation})
    row = checked(img, solver, last=True, active=active, reuse=True)
    require(len(cpus) == 1 and cpus[0].continuation, "same-frame live continuation not reached")
    return row
