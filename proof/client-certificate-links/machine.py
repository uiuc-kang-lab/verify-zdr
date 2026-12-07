"""Check the selected AArch64 verify_link from two certificate profiles through its return."""
from pathlib import Path
import sys

from triton import EXCEPTION, Instruction, MemoryAccess, SOLVER

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'proof/nsm-issuer'))
from response_loops import Slice

ENTRY = 0x389618
REJECT = 0x38981C
HASH = 0x38F7FC
SCALAR = 0x51F140
SIGNATURE = 0x38F3EC
# Loop head, matching fall-through, left/right cursor, remaining count, two loaded bytes.
LOOPS = {'names': (0x389680, 0x389698, 'x8', 'x9', 'x12', 'x10', 'x11'),
         'ids': (0x389738, 0x389750, 'x19', 'x8', 'x20', 'x9', 'x10')}


def compare_step(image, key, case):
    """One arbitrary byte at an arbitrary position, including the last position."""
    head, end, left, right, count, scratch1, scratch2 = LOOPS[key]
    s = Slice(image, head)
    a = s.symbol('left_cursor', 0x61001000)
    b = s.symbol('right_cursor', 0x62002000)
    n = s.symbol('remaining_bytes', 1 if case == 'last' else 9)
    v = s.symbol('left_octet', 79, 8)
    w = s.symbol('right_octet', 11 if case == 'mismatch' else 79, 8)
    s.domain.extend([s.a.bvugt(n, s.bv(0)), s.a.bvugt(a + n, a), s.a.bvugt(b + n, b)])
    s.domain.append(s.a.distinct(v, w) if case == 'mismatch' else v == w)
    if case != 'mismatch':
        s.domain.append(n == s.bv(1) if case == 'last' else s.a.bvugt(n, s.bv(1)))
    for name, val in ((left, a), (right, b), (count, n)):
        s.reg(getattr(s.r, name), val)
    s.mem(a.evaluate(), v)
    s.mem(b.evaluate(), w)
    reads = []
    addresses = range(head, head + (16 if case == 'mismatch' else 24), 4)
    for pc in addresses:
        op = s.step(pc, {left, right, count, scratch1, scratch2, 'n', 'z', 'c', 'v'})
        if op.getStoreAccess():
            raise ValueError('comparison wrote memory')
        reads.extend(op.getLoadAccess())
    if len(reads) != 2 or [m.getSize() for m, _ in reads] != [1, 1]:
        raise ValueError('comparison did not read two octets')
    for (m, val), ptr, byte in zip(reads, (a, b), (v, w)):
        s.add('original byte address', m.getLeaAst(), ptr)
        s.add('original byte', val, byte)
    s.add('left progress', s.word(left), a + s.bv(1))
    s.add('right progress', s.word(right), b + s.bv(1))
    s.add('remaining count', s.word(count), n if case == 'mismatch' else n - s.bv(1))
    s.add('successor', s.word('pc'), REJECT if case == 'mismatch' else end if case == 'last' else head)
    s.discharged()
    return len(s.claims)


class CertificateLink(Slice):
    def __init__(self, image, names, ids, decision):
        super().__init__(image, ENTRY)
        self.names, self.ids, self.decision = names, ids, decision
        self.events = []
        self.saved = {i: self.word(f'x{i}') for i in range(19, 30)}
        for i in range(32):
            self.t.symbolizeRegister(getattr(self.r, f'q{i}'), f'entry_q{i}')
        self.stack = self.region('stack', 0x61000000, 256)
        self.sp = self.stack.pointer + self.bv(256)
        self.domain.append(self.sp & self.bv(15) == self.bv(0))
        self.reg(self.r.sp, self.sp)
        for off in range(0, self.stack.size, 8):
            self.mem(self.stack.witness + off, self.symbol(f'stack_{off}', 0))
        self.lr = self.symbol('caller_lr', 0x64000000)
        self.reg(self.r.x30, self.lr)
        self.parent = self.region('parent_profile', 0x62000000, 496, False)
        self.child = self.region('child_profile', 0x63000000, 496, False)
        self.der = [self.symbol('parent_der', 0x65000000), self.symbol('child_der', 0x66000000)]
        self.lens = [self.symbol('parent_length', 800), self.symbol('child_length', 740)]
        # Parents and children can be adjacent slices of the same underlying document.
        for base, length in zip(self.der, self.lens):
            self.domain.extend([self.a.bvugt(base + length, base), self.a.distinct(base, self.bv(0)),
                                self.a.bvule(length, self.bv(12262))])
        self.authority = self.word('x0')
        for i, x in enumerate((self.der[0], self.lens[0], self.parent.pointer,
                               self.der[1], self.lens[1], self.child.pointer), 1):
            self.reg(getattr(self.r, f'x{i}'), x)
        # Any unselected profile fields or padding may contain arbitrary data.
        for tag, region in [('pp', self.parent), ('cp', self.child)]:
            for off in range(0, region.size, 8):
                self.mem(region.witness + off, self.symbol(f'{tag}_{off}', 0))
        self.sign = self.child.pointer + self.bv(400)
        self.digest = [self.symbol(f'digest_{i}', i + 1, 8) for i in range(48)]
        self.ranges = {}
        for i, (region, name_slot, id_slot) in enumerate(((self.parent, 288, 16), (self.child, 240, 48))):
            for field, mode, offset, delta in (('names', names, name_slot, 16), ('ids', ids, id_slot, 8)):
                size = 0 if mode == 'empty' else (9 if mode != 'length' or i == 0 else 12)
                at, length = self.span(field + str(i), self.lens[i], 44 if field == 'names' else 66, size)
                self.mem(region.witness + offset, at)
                self.mem(region.witness + offset + delta, at + length)
                self.ranges[field, i] = (self.der[i] + at, length)
        for field, mode in [('names', names), ('ids', ids)]:
            _, l = self.ranges[field, 0]
            _, r = self.ranges[field, 1]
            if mode == 'length':
                self.domain.append(self.a.distinct(l, r))
            elif mode == 'empty':
                self.domain.extend([l == self.bv(0), r == self.bv(0)])
            elif mode in ('same', 'different'):
                self.domain.extend([l == r, self.a.bvugt(l, self.bv(0))])
        self.set_option(self.child, 32, ids != 'absent')
        self.set_option(self.parent, 0, ids != 'missing')
        tbs_at, self.tbs_len = self.span('tbs', self.lens[1], 9, 512)
        self.mem(self.child.witness + 96, tbs_at)
        self.mem(self.child.witness + 112, tbs_at + self.tbs_len)
        self.tbs = self.der[1] + tbs_at
        at, self.key_len = self.span('key', self.lens[0], 112, 97)
        self.domain.extend([self.a.bvugt(at, self.bv(0)),
                            self.a.lor([self.key_len == self.bv(49), self.key_len == self.bv(97)])])
        self.mem(self.parent.witness + 368, at - self.bv(1))
        self.mem(self.parent.witness + 376, at + self.key_len)
        self.key = self.der[0] + at

    def span(self, name, limit, start, size):
        at = self.symbol(name + '_at', start)
        n = self.symbol(name + '_length', size)
        self.domain.extend([self.a.bvule(at, limit), self.a.bvule(n, limit - at),
                            self.a.bvuge(at + n, at), self.a.bvule(at + n, limit),
                            self.a.bvule(at, self.bv(12262)), self.a.bvule(n, self.bv(12262))])
        return at, n

    def set_option(self, region, offset, present):
        tag = self.symbol(region.name + '_option', int(present), 32)
        self.domain.append((tag & self.bv(1, 32)) == self.bv(int(present), 32))
        self.mem(region.witness + offset, tag)

    def comparison(self, kind):
        # Use the separately proved loop rule. Only the loop's written registers
        # and flags can become dead to the continuation.
        head, end, lhs, rhs, n, scratch1, scratch2 = LOOPS[kind]
        i, j = (0, 1) if kind == 'names' else (1, 0)
        self.add(kind + ' left span', self.word(lhs), self.ranges[kind, i][0])
        self.add(kind + ' right span', self.word(rhs), self.ranges[kind, j][0])
        self.add(kind + ' equal lengths', self.word(n), self.ranges[kind, j][1])
        self.add(kind + ' first length', self.word(n), self.ranges[kind, i][1])
        for reg in (lhs, rhs, n, scratch1, scratch2, 'n', 'z', 'c', 'v'):
            self.t.symbolizeRegister(getattr(self.r, reg), f'{kind}_clobber_{reg}')
        mismatched = (self.names if kind == 'names' else self.ids) == 'different'
        self.reg(self.r.pc, self.bv(REJECT if mismatched else end))
        self.events.append(kind)

    def helper(self, pc):
        lr = self.word('x30')
        result = None
        if pc == HASH:
            self.events.append('hash')
            for i, expr in enumerate((self.authority, self.tbs, self.tbs_len)):
                self.add('child TBS hash argument', self.word(f'x{i}'), expr)
            dest = self.word('x8')
            self.add('hash result address', dest, self.sp - self.bv(160))
            success = self.decision != 'hash_failed'
            self.mem(dest.evaluate(), self.bv(int(success), 8))
            if success:
                for i, val in enumerate(self.digest, 1):
                    self.mem(dest.evaluate() + i, val)
        elif pc == SCALAR:
            second = 'r' in self.events
            name = 's' if second else 'r'
            self.events.append(name)
            self.add('scalar pointer', self.word('x0'), self.sign + self.bv(48 if second else 0))
            self.add('scalar width', self.word('x1'), 48)
            result = int(self.decision != 'invalid_' + name)
        elif pc == SIGNATURE:
            self.events.append('verify')
            for i, expr in enumerate((self.authority, self.key, self.key_len, self.sp - self.bv(208), self.sign, 96)):
                self.add('P-384 argument', self.word(f'x{i}'), expr)
            for i, val in enumerate(self.digest):
                self.add('child TBS digest octet', self.t.getMemoryAst(MemoryAccess(self.word('x3').evaluate() + i, 1)), val)
            result = int(self.decision == 'accepted')
        else:
            return False
        self.havoc(f'call_{len(self.events)}')
        if result is not None:
            self.reg(self.r.x0, self.bv(result))
        self.reg(self.r.pc, lr)
        return True

    def verify(self):
        loops = {x[0]: key for key, x in LOOPS.items()}
        executed = []
        while len(executed) < 210:
            pc = self.word('pc').evaluate()
            if pc == self.lr.evaluate():
                break
            self.steps.append(pc)
            self.add('linked instruction address', self.word('pc'), pc)
            if pc in loops:
                self.comparison(loops[pc])
                continue
            if self.helper(pc):
                continue
            op = Instruction(pc, self.static(pc, 4, 5))
            if self.t.processing(op) != EXCEPTION.NO_FAULT:
                raise ValueError(f'unsupported instruction at {pc:#x}')
            executed.append(pc)
            for m, _ in op.getLoadAccess():
                self.access(m, False)
            for m, _ in op.getStoreAccess():
                self.access(m, True)
        else:
            raise ValueError('unexpected certificate link path')
        self.add('restored LR', self.word('pc'), self.lr)
        self.add('restored SP', self.word('sp'), self.sp)
        for i, expr in self.saved.items():
            self.add('restored register', self.word(f'x{i}'), expr)
        expected = ['names'] if self.names in ('same', 'different') else []
        passed_names = self.names in ('same', 'empty')
        passed_ids = self.ids in ('same', 'empty', 'absent')
        if passed_names and self.ids in ('same', 'different'):
            expected.append('ids')
        if passed_names and passed_ids:
            calls = ['hash', 'r', 's', 'verify']
            count = {'hash_failed': 1, 'invalid_r': 2, 'invalid_s': 3}.get(self.decision, 4)
            expected.extend(calls[:count])
        if expected != self.events:
            raise ValueError(f'wrong decisions: {self.events}, expected {expected}')
        self.add('link authorized', self.word('x0'), int(passed_names and passed_ids and self.decision == 'accepted'))
        for branch in self.t.getPathConstraints():
            self.claims.append(('taken branch', branch.getTakenPredicate()))
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError('invalid span or frame witness')
        checks = {}
        for name, solver in [('Z3', SOLVER.Z3), ('Bitwuzla', SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            checks[name] = self.verify_groups(domain)
        return {'calls': self.events, 'instructions': len(executed), 'solver_batches': checks}


def symbolic(image):
    induction = {key: {case: compare_step(image, key, case) for case in ('more', 'last', 'mismatch')} for key in LOOPS}
    paths = {}
    for names in ('length', 'different', 'empty', 'same'):
        for ids in (('unused',) if names in ('different', 'length') else ('missing', 'length', 'different', 'empty', 'same', 'absent')):
            decisions = (('hash_failed', 'invalid_r', 'invalid_s', 'rejected', 'accepted')
                         if ids in ('absent', 'empty', 'same') else ('unused',))
            for decision in decisions:
                paths[f'{names}/{ids}/{decision}'] = CertificateLink(image, names, ids, decision).verify()
    return {'comparison_induction': induction, 'link_paths': paths}
