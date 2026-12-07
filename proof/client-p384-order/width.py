"""Decode BN_num_bits and discharge the fixed public order's capacity-parametric loop."""
from triton import ARCH, EXCEPTION, SOLVER_STATE, Instruction, MemoryAccess, TritonContext

ENTRY, FLAGGED, LOOP, EXIT = 0x3a6224, 0x3a62bc, 0x3a62e0, 0x3a6390
BN, D, RET = 0x1000000, 0x2000000, 0x7000000


class Counterexample(ValueError):
    """A satisfiable counterexample to a native postcondition."""


class Machine:
    def __init__(self, code):
        self.code = code
        self.t = TritonContext(ARCH.AARCH64)
        self.a = self.t.getAstContext()
        self.domain = []
        self.steps = 0
        self.reads = []
        self.changed = set()

    def reg(self, name, value=None, symbolic=False):
        r = getattr(self.t.registers, name)
        if value is not None:
            self.t.setConcreteRegisterValue(r, value)
        if symbolic:
            self.t.symbolizeRegister(r, name+'_input')
        return self.t.getRegisterAst(r)

    def mem(self, addr, size, value, name=None):
        m = MemoryAccess(addr, size)
        self.t.setConcreteMemoryValue(m, value)
        if name:
            self.t.symbolizeMemory(m, name)
        return self.t.getMemoryAst(m)

    def step(self, pc):
        op = self.code[pc:pc+4] if isinstance(self.code, bytes) else self.code[pc]
        ins = Instruction(pc, op)
        if self.t.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError(f'unsupported AArch64 instruction at {pc:#x}')
        self.steps += 1
        self.changed.update(r.getName() for r, _ in ins.getWrittenRegisters())
        if ins.getStoreAccess():
            raise ValueError('unexpected memory write inside BN_num_bits')
        self.reads.extend((m.getLeaAst(), m.getSize()) for m,_ in ins.getLoadAccess())

    def check(self, *facts):
        pre = self.a.land(self.domain) if len(self.domain)>1 else self.domain[0]
        good = self.a.land(list(facts)) if len(facts)>1 else facts[0]
        def status(expr):
            return self.t.getModel(expr, status=True, timeout=10000)[1]
        if status(pre) != SOLVER_STATE.SAT:
            raise ValueError('uninhabited width proof case')
        result=status(self.a.land([pre, self.a.lnot(good)]))
        if result==SOLVER_STATE.SAT:
            raise Counterexample('native postcondition has a counterexample')
        if result!=SOLVER_STATE.UNSAT:
            raise RuntimeError('solver did not decide the native postcondition')

    def start(self, pc):
        self.reg('pc', pc)

    def until(self, stop):
        first=self.steps
        while (pc := self.t.getConcreteRegisterValue(self.t.registers.pc)) != stop:
            if self.steps-first > 120:
                raise ValueError('unexpected control-flow cycle')
            self.step(pc)
            dst = self.t.getConcreteRegisterValue(self.t.registers.pc)
            if self.reg('pc').isSymbolized():
                self.check(self.reg('pc') == dst)

    def footprint(self, expected):
        if [n for _,n in self.reads] != [n for _,n in expected]:
            raise ValueError('incorrect native read sizes')
        self.check(*(a==b for (a,_),(b,_) in zip(self.reads, expected, strict=True)))
        if any(n in self.changed for n in ['sp','wsp',*(f'{size}{i}' for size in ('x','w') for i in range(19,31))]):
            raise ValueError('width helper changed a nonvolatile register')


def prefix(code, flagged, top_word):
    m = Machine(code)
    bn = m.reg('x0', BN, True)
    limbs = m.mem(BN,8,D,'digits')
    m.mem(BN+8,4,6)
    f=m.mem(BN+20,1,4 if flagged else 0,'flag_byte')
    cap=m.mem(BN+12,4,6,'capacity')
    m.mem(D+40,8,top_word)
    ret=m.reg('x30', RET, True)
    m.domain=[(f & 4)==(4 if flagged else 0), m.a.bvuge(cap,m.a.bv(6,32)),m.a.bvule(cap,m.a.bv(0x7fffffff,32))]
    m.start(ENTRY)
    if flagged:
        m.until(LOOP)
        m.check(m.reg('x8')==5,m.reg('x9')==6,m.reg('x10')==m.a.zx(32,cap),m.reg('x11')==0,
                m.reg('x12')==0,m.reg('x13')==0,m.reg('x14')==limbs,
                m.reg('x15')==0xfffffffa,m.reg('x16')==64)
        m.footprint([(bn+8,4),(bn+20,1),(bn+12,4),(bn,8)])
    else:
        m.until(0x3a62b8)
        m.step(0x3a62b8)
        m.check(m.reg('x0')==384,m.reg('pc')==ret)
        m.footprint([(bn+8,4),(bn+20,1),(bn,8),(limbs+40,8)])
    return m.steps


def iteration(code, region, top_word):
    m = Machine(code)
    a=m.a
    j0={'before':0,'top':5,'after':6}[region]
    j=m.reg('x11',j0,True)
    cap=m.reg('x10',8,True)
    ptr=m.reg('x14',D,True)
    m.reg('x8',5); m.reg('x9',6); m.reg('x15',0xfffffffa); m.reg('x16',64)
    m.reg('x12',64*j0 if j0<6 else 384)
    if region=='before':
        m.t.assignSymbolicExpressionToRegister(m.t.newSymbolicExpression(j*64),m.t.registers.x12)
    m.reg('x13',0xffffffff if region=='after' else 0)
    m.mem(D+8*j0,8,top_word if region=='top' else 0,None if region=='top' else 'any_limb')
    b=lambda n:a.bv(n,64)
    m.domain=[a.bvuge(cap,b(6)),a.bvule(cap,b(0x7fffffff)),a.bvult(j,cap),
              {'before':a.bvult(j,b(5)), 'top':j==5, 'after':a.bvugt(j,b(5))}[region]]
    m.start(LOOP)
    for pc in range(LOOP,0x3a6388,4):
        m.step(pc)
    m.check(m.reg('x11')==j+1, m.reg('x12')==((j+1)*64 if region=='before' else 384),
            m.reg('x13')==(0 if region=='before' else 0xffffffff),
            m.reg('pc')==a.ite(j+1==cap,b(0x3a6388),b(LOOP)),
            m.reg('x8')==5,m.reg('x9')==6,m.reg('x10')==cap,m.reg('x14')==ptr,
            m.reg('x15')==0xfffffffa,m.reg('x16')==64)
    m.footprint([(ptr+j*8,8)])
    return m.steps


def ending(code):
    m=Machine(code)
    m.domain=[m.a.bvtrue()==1]
    ret=m.reg('x30',RET,True)
    m.reg('x9',6); m.reg('x12',384)
    m.start(0x3a6388)
    m.until(0x3a6398)
    m.step(0x3a6398)
    m.check(m.reg('pc')==ret,m.reg('x0')==384)
    if m.reads:
        raise ValueError('unexpected final memory access')
    return m.steps
