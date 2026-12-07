"""Lift the actual BN_mod_mul -> ordinary word product -> division call flow."""
from machine import Machine, Value, constant
from words import BASE, MASK, EXIT, solve, sym, conjunction

SP=0x100000
U,A,W,NBN,CTX,T=0x200000,0x201000,0x202000,0x203000,0x204000,0x205000
DATA={a:0x300000+0x200*i for i,a in enumerate((U,A,W,NBN,T))}
def require(test,message):
    if not test:raise ValueError(message)
def initialize(m):
    for i in range(19,30):m.put(f'x{i}',Value(0x500000+i,64,f'saved{i}'))
    m.set('sp',SP);m.set('x30',EXIT)
def abi(m):
    require(m.read('sp').value==SP and m.read('x30').value==EXIT and
            all(m.read(f'x{i}')==Value(0x500000+i,64,f'saved{i}') for i in range(19,30)), 'callee-saved state differs')
def callee(m,out=None):
    for reg in [*(f'x{i}' for i in range(19)),*(f'q{i}' for i in range(32))]:m.reg.pop(reg,None)
    m.flags={}
    if out is not None:m.put('x0',out)

class LayoutMachine(Machine):
    # Keep aligned symbolic words identifiable across stores and loads while
    # delegating byte offsets and partial-word loads to the shared interpreter.
    def __init__(self,code):
        super().__init__(code);self.storage={}
    def store(self,p,v):
        if v.size==32:self.storage.pop(p&~7,None)
        super().store(p,v)
        if v.size==64 and p%8==0:self.storage[p]=v
    def load(self,p,n):
        if n==64 and p in self.storage:return self.storage[p]
        return super().load(p,n)

def aggregate(limbs):
    return '(+ '+' '.join(f'(* {BASE**i} {v})' for i,v in enumerate(limbs))+' 0)'

def normalize(solver,code,pc):
    checks=0
    for capacity in range(13):
        for top in range(capacity+1):
            m=LayoutMachine(code);initialize(m);p=DATA[T]
            m.store(T,constant(p));m.store(T+8,constant(capacity,32));m.store(T+16,constant(0,32))
            decls=[];facts=[]
            for i in range(capacity):
                name=f'v{i}';v=Value(7 if i<top else 0,64,name);m.store(p+8*i,v);decls.append(sym(name))
                if i>=top:facts.append(f'(= {name} (_ bv0 64))')
                elif i==top-1:facts.append(f'(distinct {name} (_ bv0 64))')
            m.writable=[(T+8,T+12),(T+16,T+20)]
            m.readonly=[(p,p+8*capacity)];m.set('x0',T);m.run(pc,EXIT);abi(m)
            require(m.load(T+8,32).value==top and m.load(T+16,32).value==0,'canonical product top')
            require(all(m.load(p+8*i,64).symbol==f'v{i}' for i in range(capacity)),'normalization changed digits')
            goal=f'(and (= {m.load(T+8,32).term()} (_ bv{top} 32)) (= {m.load(T+16,32).term()} (_ bv0 32)))'
            solve(solver,'QF_BV',decls+m.defs,facts,conjunction([*m.guards,goal]));checks+=1
    return checks

def layout(solver,code,ent,order,ma,mb,alias,wrong=False):
    m=LayoutMachine(code);initialize(m)
    dest=W if alias else U
    ptr={int(v['pc'],16):k for k,v in ent.items()}
    for bn,count in [(A,ma),(W,mb),(NBN,6),(T,0),(U,0)]:
        m.store(bn,constant(DATA[bn]));m.store(bn+8,constant(count,32));m.store(bn+16,constant(0,32))
    for a,num,ch in [(A,ma,'a'),(W,mb,'w')]:
        for i in range(num):m.store(DATA[a]+8*i,Value(i+9,64,f'{ch}{i}'))
    for i in range(6):m.store(DATA[NBN]+8*i,constant(order>>(64*i)))
    m.readonly=[(NBN,NBN+24),(DATA[NBN],DATA[NBN]+48),(A,A+24),(DATA[A],DATA[A]+ma*8)]
    m.writable=[(SP-512,SP),(T,T+24),(DATA[T],DATA[T]+96),(dest,dest+24),(DATA[dest],DATA[dest]+48)]
    for i,a in enumerate([dest,A,W,NBN,CTX]):m.set(f'x{i}',a)
    longer,shorter=(A,W) if ma>=mb else (W,A);large,small=max(ma,mb),min(ma,mb)
    cells={};decls=[];facts=[];rows=[];contracts=[];normalized=[]
    product_seen=False;depth=0;divisions=0
    def form(x):
        return cells[x.symbol] if x.symbol in cells else None
    def hook(mm,dst):
        nonlocal product_seen,depth,divisions
        name=ptr[dst];ret=None
        arg=lambda i:m.addr(m.read(f'x{i}'))
        if name in ('BN_CTX_start','BN_CTX_end','BN_CTX_get'):
            require(arg(0)==CTX,'context mismatch')
            if name=='BN_CTX_start':depth+=1
            elif name=='BN_CTX_end':depth-=1;require(depth>=0,'unbalanced context')
            else:
                require(depth==1 and not product_seen,'unexpected temporary');ret=constant(T)
        elif name=='bn_wexpand':
            require((arg(0),arg(1))==(T,ma+mb),'wrong product capacity');ret=constant(T)
        elif name in ('bn_mul_words','bn_mul_add_words'):
            j=len(rows);require(j<small and (name=='bn_mul_words')==(j==0),'wrong product row')
            require((arg(0),arg(1),arg(2))==(DATA[T]+8*j,DATA[longer],large),'wrong word array')
            digit=m.read('x3');want=m.load(DATA[shorter]+8*j,64)
            require(digit==want and digit.symbol is not None,'wrong input word')
            # The arbitrary integer row stands for the proved exact product
            # of the longer input and this specific shorter input digit.
            product=f'row{j}';decls.append(f'(declare-const {product} Int)')
            previous=[form(m.load(DATA[T]+8*(j+i),64)) for i in range(large)] if j else []
            require(all(v is not None for v in previous),'uninitialized accumulator word')
            outputs=[]
            for i in range(large+1):
                tag=f'v{j}_{i}';v=Value(19+i,64,tag);cells[tag]=tag;outputs.append(tag)
                decls.append(f'(declare-const {tag} Int)')
                if i<large:m.store(DATA[T]+8*(j+i),v)
                else:ret=v
            facts.append(f'(= {aggregate(outputs)} (+ {product} {aggregate(previous) if j else "0"}))')
            rows.append(product)
        elif name=='bn_correct_top':
            target=arg(0);require(target in (T,dest),'wrong normalized object')
            capacity=m.load(target+8,32).value
            if target==T:
                require(not product_seen,'repeated product normalization')
                require(capacity==(ma+mb if small else 0) and m.load(T+16,32).value==0,'incorrect multiplication shape')
                actual=[form(m.load(DATA[T]+8*i,64)) for i in range(capacity)]
                require(all(x is not None for x in actual),'uninitialized final product limb')
                require(len(rows)==small,'lost or duplicated product digit')
                lhs=aggregate(actual);rhs=aggregate(rows)
                test_rhs=aggregate(list(reversed(rows))) if wrong else rhs
                solve(solver,'QF_LIA',decls,facts,f'(= {lhs} {test_rhs})','sat' if wrong else 'unsat')
                product_seen=True
            else:require(divisions==1 and capacity==6,'unexpected remainder normalization')
            # The separate normalize() proof covers all leading-zero counts.
            # Neither caller looks at the normalized product top before the
            # division call; keep an opaque symbol, including for zero.
            namevar='product_top' if target==T else 'remainder_top'
            m.store(target+8,Value(capacity,32,namevar));normalized.append(namevar)
        elif name=='bn_div_fixed_top':
            require(product_seen and divisions==0 and depth==1,'division is not downstream of multiplication')
            require([arg(i) for i in range(5)]==[0,dest,T,NBN,CTX],'division operand or result alias differs')
            require(m.load(T+8,32).symbol=='product_top' and m.load(T+16,32).value==0,'division did not use normalized product')
            for original,num,ch in [(A,ma,'a'),(W,mb,'w')]:
                require(m.load(original+8,32).value==num and all(m.load(DATA[original]+8*i,64).symbol==f'{ch}{i}' for i in range(num)),
                        'original factor changed before division')
            # Explicit *remaining* contract: successful fixed-top division by
            # original n returns its nonnegative remainder in the requested
            # destination. Finite arithmetic tests replay it independently.
            m.store(dest+8,constant(6,32));m.store(dest+16,constant(0,32))
            divisions+=1;ret=constant(1)
        else:return False
        contracts.append(name);callee(m,ret);return True
    m.run(int(ent['BN_mod_mul']['pc'],16),EXIT,hook);abi(m)
    require(m.read('w0').value==1 and depth==0 and normalized==['product_top','remainder_top']
            and divisions==1 and not m.guards,'incorrect success return or data-dependent dispatch')
    return {'word_rows':len(rows),'division_calls':divisions}
