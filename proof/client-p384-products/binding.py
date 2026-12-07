"""Operand identity in both callback operations and in the narrow reduction predecessor."""
from layout import Machine, LayoutMachine, initialize, require, callee, U,A,W,NBN,CTX,T,DATA,EXIT
from machine import constant
from words import solve

def callback(code,entries,wrong=False):
    m=LayoutMachine(code);initialize(m)
    sig,r,group,q,point=0x700000,0x701000,0x702000,0x703000,0x704000
    for k,v in {19:CTX,20:sig,21:group,22:U,23:q,24:A,25:NBN,26:W}.items():m.set(f'x{k}',v)
    m.store(sig,constant(r))
    names={int(v['pc'],16):k for k,v in entries.items()}
    sites=[];calls=[]
    def hook(mm,target):
        name=names[target]
        args=[m.addr(m.read(f'x{i}')) for i in range(5 if name=='BN_mod_mul' else 1)]
        if name=='BN_mod_mul':
            expected=[[U,A,W,NBN,CTX],[W,r,W,NBN,CTX]]
            require(args==expected[len(sites)],'callback product objects differ')
            sites.append(hex(m.read('x30').value-4));ret=constant(1)
        elif name=='EC_POINT_new':
            require(args==[group],'wrong point group');ret=constant(point)
        else:raise ValueError('unexpected callback helper '+name)
        calls.append(name);callee(m,ret);return True
    m.run(0x3cbc24,0x3cbc84,hook)
    require(calls==['BN_mod_mul','BN_mod_mul','EC_POINT_new'],'callback did not complete two products')
    actual=[m.addr(m.read(f'x{i}')) for i in range(6)]
    require(actual==([group,point,W,q,U,CTX] if wrong else [group,point,U,q,W,CTX]),'point multiplication scalar slots differ')
    require(code[0x3cbc84]==('bl','#'+entries['EC_POINT_mul']['pc']),'different point multiplication target')
    return sites

def narrow(solver,code,entries,order):
    # Identify the exact division call also reached by the separate-buffer
    # BN_nnmod proof. Its remaining continuation cannot change a positive
    # canonical remainder on this branch.
    m=Machine(code);initialize(m)
    for i,v in enumerate((U,T,NBN,CTX)):m.set(f'x{i}',v)
    m.writable=[(0x0ff000,0x100000)];m.store(U+16,constant(0,32))
    names={int(v['pc'],16):k for k,v in entries.items()};calls=[]
    def division(mm,target):
        require(names[target]=='BN_div','unexpected narrow wrapper helper')
        require([m.addr(m.read(f'x{i}')) for i in range(5)]==[0,U,T,NBN,CTX],'different separate-buffer division ABI')
        calls.append(names[target]);callee(m,constant(1));return True
    m.run(int(entries['BN_nnmod']['pc'],16),EXIT,division)
    require(calls==['BN_div'] and m.read('x0').value==1,'narrow wrapper result')
    upper=1<<384
    solve(solver,'QF_LIA',['(declare-const x Int)'],[f'(and (<= 0 x) (< x {upper}))'],
          f'(= (mod x {order}) (ite (< x {order}) x (- x {order})))')
    require(2*order>upper,'two-subtraction domain')
    return upper

def algebra(solver):
    # Mathematical interpretation of the abstract row and word products.
    # Exact multiplication distributes across an arbitrary base-B digit step
    # even for correlated inputs or equal numerical factors.
    b=1<<64
    # The instruction MUL returns the low 64 bits of the same unsigned
    # full product whose high half UMULH returns.
    solve(solver,'QF_BV',['(declare-const a (_ BitVec 64))','(declare-const b (_ BitVec 64))',
          '(define-fun p () (_ BitVec 128) (bvmul ((_ zero_extend 64) a) ((_ zero_extend 64) b)))'],[],
          '(= (concat ((_ extract 127 64) p) (bvmul a b)) p)')
    declarations=['(declare-const '+t+' Int)' for t in ('a','d','v','h')]
    solve(solver,'QF_NIA',declarations,[f'(and (<= 0 a) (< a {b}) (<= 0 d) (< d {b}))'],
          f'(and (<= 0 (* a d)) (<= (* a d) {(b-1)**2}) (= (* (+ a (* {b} h)) v) (+ (* a v) (* {b} h v))))')

def overwritten_destination(solver,elf):
    """Replay all separate-buffer proofs with the destination's old value absent.

    The pointer (and the successful wexpand preservation contract) is retained.
    The ARM model refuses reads of absent words. All original symbolic guards
    and postconditions must still prove; nothing treats the old value as zero.
    """
    from functools import partial
    from types import FunctionType
    import proof as reduction
    class FreshOutput(reduction.Machine):
        def run(self,pc,end,hook=lambda m,d:False):
            if not getattr(self,'started',False):
                for offset in (8,12,16,20):
                    self.mem.pop(reduction.DST+offset,None)
                for offset in range(0,56,4):
                    self.mem.pop(reduction.DATA[reduction.DST]+offset,None)
                self.started=True
            return super().run(pc,end,hook)
    # Instantiate the pinned, unchanged proof body with a stricter machine.
    body=reduction.success
    env=body.__globals__|{'initialize':partial(reduction.initialize,machine_type=FreshOutput)}
    checked=FunctionType(body.__code__,env,body.__name__,body.__defaults__,body.__closure__)
    checked.__kwdefaults__=body.__kwdefaults__
    entries,code=reduction.linked(elf)
    for case in reduction.CASES:checked(solver,code,entries,*case,separate=True)
    return len(reduction.CASES)
