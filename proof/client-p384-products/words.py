"""Exact machine carry proofs for the selected public 64-bit word products."""
import subprocess
from machine import Machine, Value, constant, lit

BASE=1<<64
MASK=BASE-1
LIMIT=MASK*MASK
A,D=0x320000,0x330000
EXIT=0x41000000

def solve(solver,logic,decls,facts,goal,expected='unsat'):
    query='\n'.join([f'(set-logic {logic})',*decls,*[f'(assert {f})' for f in facts],f'(assert (not {goal}))','(check-sat)'])
    p=subprocess.run([solver,'-in'],input=query,text=True,capture_output=True,timeout=90,check=True)
    if p.stdout.strip()!=expected or p.stderr:raise ValueError(f'{logic} expected {expected}, got {p.stdout} {p.stderr}')

def sym(name,bits=64):return f'(declare-const {name} (_ BitVec {bits}))'
def conjunction(xs):return '(and '+' '.join(xs)+')' if xs else 'true'

class WordMachine(Machine):
    """Word-aligned leaves; abstract low/high halves share the identical factor pair.

    Each independent P_i is any u128 up to (2^64-1)^2. Substitution
    P_i := A_i * factor refines MUL and UMULH simultaneously. No
    equality between distinct product pairs is required.
    """
    def __init__(self,code):
        super().__init__(code)
        self.parts={}
        self.trace=[]
        self.writes=[]
    def load(self,p,n):
        if n!=64 or p%8:raise ValueError('unexpected leaf load')
        return self.mem[p]
    def store(self,p,v):
        if v.size!=64 or p%8:raise ValueError('unexpected leaf store')
        self.writes.append((p,64))
        self.mem[p]=v
    def step(self,pc,hook):
        op,body=self.code[pc]
        if op in ('mul','umulh'):
            rd,ra,rb=body.split(', ')
            a,b=self.read(ra),self.read(rb)
            if a.symbol=='factor':a,b=b,a
            if b.symbol!='factor' or not a.symbol or not a.symbol.startswith('a'):
                raise ValueError('word multiply selected a different operand')
            index=int(a.symbol[1:])
            if a.symbol!=f'a{index}':raise ValueError('unknown multiplier input')
            product=self.parts[index]
            self.put(rd,self.crop(product,64,0 if op=='mul' else 64))
            self.trace.append((index,op))
            self.touched.add(pc)
            return pc+4
        return super().step(pc,hook)

def row(solver,code,pc,n,add,wrong=False):
    machine=WordMachine(code)
    machine.set('x0',D);machine.set('x1',A);machine.set('w2',n);machine.set('x30',EXIT)
    machine.put('x3',Value(9,64,'factor'))
    for i in range(n):
        machine.mem[A+8*i]=Value(i+3,64,f'a{i}')
        machine.parts[i]=Value((i+3)*9,128,f'p{i}')
        if add:machine.mem[D+8*i]=Value(i+5,64,f'd{i}')
    machine.readonly=[(A,A+8*n)]
    machine.writable=[(D,D+8*n)]
    machine.run(pc,EXIT)
    if machine.guards or sorted(machine.trace)!=sorted((i,op) for i in range(n) for op in ('mul','umulh')):
        raise ValueError('unexpected data-dependent control flow or multiplier pairing')
    if machine.writes!=[(D+8*i,64) for i in range(n)]:raise ValueError('unexpected result footprint')
    # Independent one-digit specification with an extra bit for overflow.
    # Sum <= (B-1)^2 + 2(B-1) = B^2-1. Therefore no discarded bit.
    decls=[sym(f'p{i}',128) for i in range(n)]+([sym(f'd{i}') for i in range(n)] if add else [])
    facts=[f'(bvule p{i} {lit(LIMIT,128)})' for i in range(n)]
    goals=[]
    carry=lit(0,64)
    for i in range(n):
        d=f'd{i}' if add else lit(0,64)
        summand=f'(bvadd ((_ zero_extend 1) p{i}) ((_ zero_extend 65) {d}) ((_ zero_extend 65) {carry}))'
        decls.append(f'(define-fun s{i} () (_ BitVec 129) {summand})')
        carry=f'((_ extract 127 64) s{i})'
        lo=f'((_ extract 63 0) s{i})'
        actual=machine.mem[D+8*i].term()
        goals.extend([f'(= ((_ extract 128 128) s{i}) #b0)',f'(= {actual} {lo})'])
    actual=machine.read('x0').term();wanted=f'(bvadd {carry} {lit(1,64)})' if wrong else carry
    goals.append(f'(= {actual} {wanted})')
    solve(solver,'QF_BV',decls+machine.defs,facts,conjunction(goals),'sat' if wrong else 'unsat')
    return len(machine.touched)

def polynomial(solver,n,add):
    # Exact reconstruction in Z, independent of modulo-B arithmetic.
    def weighted(name,length):
        return '(+ '+' '.join(f'(* {BASE**i} {name}{i})' for i in range(length))+' 0)'
    decls=[f'(declare-const {name}{i} Int)' for name in ('p','d','r','c') for i in range(n+1)]
    facts=['(= c0 0)']
    for i in range(n):
        facts.append(f'(= (+ p{i} c{i} '+(f'd{i}' if add else '0')+f') (+ r{i} (* {BASE} c{i+1})))')
    lhs=f'(+ {weighted("r",n)} (* {BASE**n} c{n}))'
    rhs=f'(+ {weighted("p",n)} '+(weighted('d',n) if add else '0')+')'
    solve(solver,'QF_LIA',decls,facts,f'(= {lhs} {rhs})')
