"""Refine the enrolled reducer's compact and gather loops to record_piece_merges.rs."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_rounds import FAMILIES
from check_token import Lift, bv, resize
from check_wipe import block


class Slots(Lift):
    """Two fields per aligned eight-byte Slot; stack spills are separate words."""

    def __init__(self, index):
        super().__init__()
        self.lines[0] = "(set-logic QF_AUFBV)"
        self.index_reg = index
        self.fields = {field: self.array(field) for field in ("groups", "tokens")}
        self.original = self.fields.copy()

    def array(self, name):
        self.lines.append(f"(declare-const {name} (Array (_ BitVec 64) (_ BitVec 32)))")
        return name

    def cell(self, operand, bits):
        if "(" not in operand:
            return None
        if operand in ("-0xc(%rsp)", "-0x8(%rsp)", "-0x4(%rsp)"):
            assert bits == 32
            return None
        address = re.fullmatch(r"(0x[48c])?\(%rdi(?:,(%\w+),8)?\)", operand)
        assert bits == 32 and address, operand
        displacement = int(address[1] or "0", 16)
        index = bv(0, 64)
        if address[2]:
            assert address[2] == self.index_reg
            index = super().read(self.index_reg, 64)
        if displacement >= 8:
            index = f"(bvadd {index} {bv(1,64)})"
        return ("tokens" if displacement % 8 else "groups"), index

    def read(self, operand, bits):
        cell = self.cell(operand, bits)
        if cell:
            field, index = cell
            return f"(select {self.fields[field]} {index})"
        return super().read(operand, bits)

    def write(self, operand, value, bits):
        cell = self.cell(operand, bits)
        if cell:
            field, index = cell
            self.fields[field] = f"(store {self.fields[field]} {index} {value})"
        else:
            super().write(operand, value, bits)

    def assume(self, predicate):
        self.lines.append(f"(assert {predicate})")

    def expect(self, actual, expected):
        self.checks.append(f"(= {actual} {expected})")

    def loop_body(self, body, start, end):
        # Slot addresses use the unchanged input pointer and physical loop
        # index. Incrementing that index is the last instruction of the body.
        for pc, (nxt, asm) in body.items():
            if start <= pc < end:
                op, args = asm.split(maxsplit=1)
                dst = re.split(r",(?![^()]*\))", args)[-1]
                if op != "cmp" and dst.startswith("%"):
                    register = FAMILIES[dst[1:]]
                    assert register not in ("rdi", "rsp")
                    if register == self.index_reg[1:]:
                        assert asm == f"inc {self.index_reg}" and nxt == end
        self.block(body, start, end)

    def script(self):
        return "\n".join(self.lines + ["(check-sat)", f"(assert (not (and {' '.join(self.checks)})))",
                                      "(check-sat)"])


def compact_step(body):
    start = min(body)
    # Entry loads slot 0 into the carried registers and zero-extends the
    # u32 pivot. The red-zone mask spills never overlap the slot array.
    assert block(body, start, """push %rbp
push %r15
push %r14
push %r12
push %rbx
mov %esi,%eax
mov (%rdi),%ecx
mov 0x4(%rdi),%r8d
xor %r10d,%r10d
lea -0xc(%rsp),%rsi
lea -0x8(%rsp),%r9
lea -0x4(%rsp),%r11
data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)""") == start+0x30
    block(body, start+0x98, f"""cmp $0x105,%r10
jne {start+0x30:x}
pop %rbx
pop %r12
pop %r14
pop %r15
pop %rbp
ret""")
    m = Slots("%r10")
    pos, j = m.var("pos"), m.var("j")
    pivot = resize(m.var("pivot",32),32,64)
    token = m.var("replacement",32)
    m.assume(f"(bvult {pos} {bv(261,64)})")
    m.assume(f"(bvule {pivot} {bv(261,64)})")
    m.assume(f"(bvule {j} {bv(261,64)})")
    successor = f"(bvadd {pos} {bv(1,64)})"

    def updated(field, index):
        old = f"old_{field}"
        same = f"(select {old} {index})"
        shifted = f"(select {old} (bvadd {index} {bv(1,64)}))"
        keep = f"(ite (= {index} {pivot}) {token} {same})" if field == "tokens" else same
        return f"(ite (bvugt {index} {pivot}) {shifted} {keep})"

    m.write("%rax", pivot, 64)
    m.write("%edx", token, 32)
    m.write("%r10", pos, 64)
    for field, reg in (("groups","%ecx"), ("tokens","%r8d")):
        old = m.array("old_" + field)
        # Instantiate the source's loop invariant at the arbitrary observed
        # slot j and at the two slots consumed by this native iteration.
        for index in (pos, successor, j):
            want = f"(ite (bvult {index} pos) {updated(field,index)} (select {old} {index}))"
            m.assume(f"(= (select {field} {index}) {want})")
        m.write(reg, f"(select {old} pos)", 32)
    base, stack = m.read("%rdi",64), m.read("%rsp",64)
    m.loop_body(body, start+0x30, start+0x98)
    m.expect(m.read("%r10",64), successor)
    m.expect(m.read("%rax",64), pivot)
    m.expect(m.read("%edx",32), token)
    m.expect(m.read("%rdi",64), base)
    m.expect(m.read("%rsp",64), stack)
    for field, reg in (("groups","%ecx"), ("tokens","%r8d")):
        old = "old_" + field
        m.expect(m.read(reg,32), f"(select {old} {successor})")
        want = f"(ite (bvult j {successor}) {updated(field,j)} (select {old} j))"
        m.expect(f"(select {m.fields[field]} j)", want)
    return m.script()


def gather_step(body):
    start = min(body)
    assert block(body, start, """xor %eax,%eax
lea -0x4(%rsp),%rcx
xor %edx,%edx
nopl 0x0(%rax)""") == start+0x10
    block(body, start+0x36, f"cmp $0x106,%rdx\njne {start+0x10:x}\nret")
    m = Slots("%rdx")
    pos, pivot = m.var("pos"), m.var("pivot")
    m.assume(f"(bvult pos {bv(262,64)})")
    def gathered(limit):
        return f"(ite (bvult pivot {limit}) (select tokens pivot) {bv(0,32)})"
    successor = f"(bvadd pos {bv(1,64)})"
    m.write("%eax", gathered(pos), 32)
    m.write("%rdx", pos, 64)
    m.write("%rsi", pivot, 64)
    base, stack = m.read("%rdi",64), m.read("%rsp",64)
    m.loop_body(body, start+0x10, start+0x36)
    m.expect(m.read("%eax",32), gathered(successor))
    m.expect(m.read("%rdx",64), successor)
    m.expect(m.read("%rsi",64), pivot)
    m.expect(m.read("%rdi",64), base)
    m.expect(m.read("%rsp",64), stack)
    assert m.fields == m.original
    return m.script()


def check(image, code):
    for name, step, offset, original, mutant in (
        ("7compact",compact_step,0x80,"xor %edx,%ebp","xor %ecx,%ebp"),
        ("7compact",compact_step,0x4f,"sbb %r15d,%r15d","xor %r15d,%r15d"),
        ("6gather",gather_step,0x30,"xor %r8d,%eax","and %r8d,%eax"),
    ):
        body = code("19record_piece_merges" + name)
        solve(solver_path(), step(body), ["sat","unsat"])
        pc = min(body) + offset
        block(body, pc, original)
        changed = body.copy()
        changed[pc] = body[pc][0], mutant
        solve(solver_path(), step(changed), ["sat","sat"])
