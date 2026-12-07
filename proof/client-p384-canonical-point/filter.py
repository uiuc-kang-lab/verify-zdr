"""Inductive AArch64 proof of the Rust SEC 1 encoding predicate."""
from dataclasses import dataclass

from triton import SOLVER, SOLVER_STATE, ARCH, TritonContext
from width import Machine

ENTRY = 0x51F030
REJECT = 0x51F130
ACCEPT_BIT = 0x51F138
SECOND = 0x51F0EC
PRIME = (0x51F000 - 2199552) + 48
BASE = 0x10000000
RET = 0x4700000
SOLVERS = {'Z3': SOLVER.Z3, 'Bitwuzla': SOLVER.BITWUZLA}


@dataclass(frozen=True)
class Loop:
    head: int
    exit: int
    index: str
    lower: str
    higher: str
    source: str
    bound: str
    offset: int


COMPRESSED = Loop(0x51F078, ACCEPT_BIT, 'x9', 'w8', 'w11', 'x10', 'x12', 1)
FIRST = Loop(0x51F0CC, SECOND, 'x8', 'w11', 'w12', 'x10', 'x9', 1)
LAST = Loop(0x51F110, ACCEPT_BIT, 'x10', 'w8', 'w12', 'x11', 'x9', 49)
LOOPS = (COMPRESSED, FIRST, LAST)


class Filter(Machine):
    def __init__(self, code, solver):
        super().__init__(code)
        self.t.setSolver(solver)
        self.domain = [self.a.bvtrue() == 1]
        self.visited = set()

    def step(self, pc):
        self.visited.add(pc)
        super().step(pc)

    def run_to(self, start, stop):
        self.start(start)
        self.until(stop)

    def input(self, width):
        base = self.reg('x0', BASE, True)
        self.domain.append(self.a.bvule(base, self.a.bv(2**64 - width, 64)))
        return base

    def setup(self, loop, base):
        self.check(self.reg(loop.source) == base + loop.offset,
                   self.reg(loop.index) == 0, self.reg(loop.bound) == PRIME,
                   self.reg(loop.lower) == 0, self.reg(loop.higher) == 0)

    def read_only(self, expected):
        if [size for _, size in self.reads] != [size for _, size in expected]:
            raise ValueError('unexpected memory access size')
        if expected:
            self.check(*(a == b for (a, _), (b, _) in zip(self.reads, expected)))
        preserved = {'sp', 'wsp', *(f'{kind}{i}' for i in range(19, 31) for kind in ('x', 'w'))}
        if self.changed & preserved:
            raise ValueError('filter changed a nonvolatile register')


def header(code, solver, width, allowed):
    m = Filter(code, solver)
    base = m.input(width) if width in (49, 97) else m.reg('x0', BASE, True)
    size = m.reg('x1', width, True)
    if width not in (49, 97):
        m.domain += [size != 49, size != 97]
        m.run_to(ENTRY, REJECT)
        m.read_only([])
        return m.visited
    m.domain.append(size == width)
    tag = m.mem(BASE, 1, (2 if width == 49 else 4) if allowed else 0, 'tag')
    valid = m.a.lor([tag == 2, tag == 3]) if width == 49 else tag == 4
    m.domain.append(valid if allowed else m.a.lnot(valid))
    loop = COMPRESSED if width == 49 else FIRST
    m.run_to(ENTRY, loop.head if allowed else REJECT)
    if allowed:
        m.check(m.reg('x0') == base)
        m.setup(loop, base)
    m.read_only([(base, 1)])
    return m.visited


def column(code, solver, loop, state, final):
    m = Filter(code, solver)
    witness = 47 if final else 17
    base = m.reg('x0', BASE, True)
    src = m.reg(loop.source, BASE + loop.offset, True)
    m.domain.append(src == base + loop.offset)
    m.domain.append(m.a.bvule(src, m.a.bv(2**64 - 48, 64)))
    m.reg(loop.bound, PRIME)
    index = m.reg(loop.index, witness, True)
    m.domain.append(index == 47 if final else m.a.bvule(index, m.a.bv(46, 64)))
    m.reg(loop.lower, int(state == 'less'))
    m.reg(loop.higher, int(state == 'greater'))
    if state == 'equal':
        # Both bytes may vary. The read-address proof specializes the second
        # to byte i of the immutable image constant.
        byte = m.mem(BASE + loop.offset + witness, 1, 8, 'byte')
        threshold = m.mem(PRIME + witness, 1, 9, 'threshold')
        lower = m.a.ite(m.a.bvult(byte, threshold), m.a.bv(1, 32), m.a.bv(0, 32))
        higher = m.a.ite(m.a.bvugt(byte, threshold), m.a.bv(1, 32), m.a.bv(0, 32))
        reads = [(src + index, 1), (m.a.bv(PRIME, 64) + index, 1)]
    else:
        lower, higher = int(state == 'less'), int(state == 'greater')
        reads = []
    m.start(loop.head)
    m.step(loop.head)
    # The first branch decides whether to skip the two byte loads.
    nxt = m.t.getConcreteRegisterValue(m.t.registers.pc)
    m.check(m.reg('pc') == nxt)
    m.until(loop.exit if final else loop.head)
    m.check(m.reg(loop.index) == index + 1, m.reg('x0') == base, m.reg(loop.source) == src,
            m.reg(loop.bound) == PRIME, m.reg(loop.lower) == lower, m.reg(loop.higher) == higher)
    m.read_only(reads)
    return m.visited


def terminals(code, solver):
    visited = set()
    for less in (False, True):
        m = Filter(code, solver)
        base = m.input(97)
        m.reg('x9', PRIME)
        m.reg('w11', int(less))
        m.run_to(SECOND, LAST.head if less else REJECT)
        if less:
            m.check(m.reg('x0') == base)
            m.setup(LAST, base)
        m.read_only([])
        visited.update(m.visited)
    for start in (REJECT, ACCEPT_BIT):
        m = Filter(code, solver)
        link = m.reg('x30', RET, True)
        low = m.reg('w8', 1, True)
        # Execute RET with symbolic LR. Its value is the caller's return address.
        m.start(start)
        m.step(start)
        m.step(start + 4)
        m.check(m.reg('w0') == (low & 1 if start == ACCEPT_BIT else 0), m.reg('pc') == link)
        m.read_only([])
        visited.update(m.visited)
    return visited


def lexicographic(solver):
    # Appending one byte gives 256 * prefix + byte. Both unsigned comparison
    # facts hold for any prefixes, including the prefix of the image modulus.
    t = TritonContext(ARCH.AARCH64)
    t.setSolver(solver)
    a = t.getAstContext()
    for size in range(1, 48):
        x, y = (a.variable(t.newSymbolicVariable(8 * size)) for _ in range(2))
        b, c = (a.variable(t.newSymbolicVariable(8)) for _ in range(2))
        for cmp in (a.bvult, a.bvugt):
            joined = cmp(a.concat([x, b]), a.concat([y, c]))
            incremental = a.lor([cmp(x, y), a.land([x == y, cmp(b, c)])])
            if t.getModel(a.lnot(a.iff(joined, incremental)), status=True, timeout=10000)[1] != SOLVER_STATE.UNSAT:
                raise ValueError('prefix comparison induction failed')
    return 94


def verify(code, end, solver):
    visited = header(code, solver, 1, False)
    for width in (49, 97):
        for allowed in (False, True):
            visited.update(header(code, solver, width, allowed))
    for loop in LOOPS:
        for state in ('less', 'equal', 'greater'):
            for final in (False, True):
                visited.update(column(code, solver, loop, state, final))
    visited.update(terminals(code, solver))
    if visited != set(range(ENTRY, end, 4)):
        raise ValueError('uncovered instruction in native canonical_point')
    return {'instructions': len(visited), 'header_classes': 5, 'column_classes': 18,
            'prefix_comparison_lemmas': lexicographic(solver)}
