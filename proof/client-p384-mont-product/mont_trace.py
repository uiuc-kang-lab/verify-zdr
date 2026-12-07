"""Integer lifting of the selected six-word scalar Montgomery instruction trace."""
from machine import Machine, Value, constant
from layout import require

B=1<<64
R=B**6
SP=0x110000
FP=SP-64
TMP=FP-48
AP,BP,MP,NP,OUT=(0x210000+i*0x1000 for i in range(5))
EXIT=0x51000000
FIRST,ROUND,SELECT=0x3a8ce0,0x3a8dd8,0x3a8eac

def t(x):return x.symbol if x.symbol else str(x.value)
def plus(xs):return '(+ '+' '.join(xs)+' 0)'
def series(xs):return plus([f'(* {B**i} {x})' for i,x in enumerate(xs)])

class Trace(Machine):
    def __init__(self,code):
        super().__init__(code)
        self.decl=[];self.facts=[];self.pairs={};self.serial=0;self.q=None;self.z=None;self.ops=[]
        self.writable=[(SP-112,SP),(OUT,OUT+48)]
    def var(self,name=None,upper=B-1,sample=0):
        if name is None:
            name=f'u{self.serial}';self.serial+=1
        self.decl.append(f'(declare-const {name} Int)')
        self.facts.append(f'(and (<= 0 {name}) (<= {name} {upper}))')
        return Value(sample,64,name)
    def load(self,p,n):
        v=self.mem[p]
        require(v.size==n,'unaligned access or unmatched width')
        return v
    def store(self,p,v):self.mem[p]=v
    def piece(self,family,index):
        key=(family,index)
        if key not in self.pairs:
            lo=self.var(f'{family}l{index}');hi=self.var(f'{family}h{index}')
            self.facts.append(f'(<= (+ {t(lo)} (* {B} {t(hi)})) {(B-1)**2})')
            self.pairs[key]=(lo,hi)
        return self.pairs[key]
    def arithmetic(self,op,operands):
        out,x,y=operands
        a=self.read(x);b=self.read(y)
        if op in ('mul','umulh'):
            if b==self.digit and a.symbol and a.symbol.startswith('a'):
                family,index='p',int(a.symbol[1:])
            elif self.q and b==self.q and a.symbol and a.symbol.startswith('m'):
                family,index='red',int(a.symbol[1:])
            elif b.symbol=='n0' and op=='mul' and self.q is None:
                self.q=self.var('q');self.z=a;self.put(out,self.q);return
            else:raise ValueError(f'unexpected multiplication operands {a}, {b}')
            require(0<=index<6,'unexpected multiplicand index')
            self.ops.append((family,index,op));self.put(out,self.piece(family,index)[op=='umulh']);return
        # Unsigned mathematical carry: sum = output + 2^64 * carry.
        carry=self.flags['C'] if op in ('adc','adcs','sbcs') else constant(0)
        r=self.var();c=self.var(upper=1)
        if op=='sbcs':
            self.facts.append(f'(= (- {t(a)} {t(b)} (- 1 {t(carry)})) (- {t(r)} (* {B} (- 1 {t(c)}))))')
        else:
            self.facts.append(f'(= (+ {t(a)} {t(b)} {t(carry)}) (+ {t(r)} (* {B} {t(c)})))')
        self.put(out,r)
        if op in ('adds','adcs','sbcs'):self.flags={'C':c}
    def step(self,pc,hook):
        op,body=self.code[pc];fields=body.split(', ')
        self.touched.add(pc)
        if op=='tst':
            a=self.addr(self.read(fields[0]));mask=int(fields[1][1:],0)
            self.compare(constant(a&mask),constant(0));return pc+4
        if op=='cmp' and fields==['x6','#1']:
            z=self.read(fields[0]);c=self.var(upper=1)
            self.facts.extend([f'(<= {t(c)} {t(z)})',f'(<= {t(z)} (* {B-1} {t(c)}))'])
            self.flags={'C':c};return pc+4
        if op=='subs' and pc==0x3a8eb8:
            # 48 - 8, with no borrow; initialize the actual subtract chain.
            require(self.addr(self.read('x5'))==48 and fields==['x21','x5','#8'],'wrong subtract-chain initializer')
            self.set('x21',40);self.flags={'C':constant(1)};return pc+4
        if op=='csel':
            rd,a,b,cond=fields;require(cond=='lo','expected native final-borrow selection')
            x,y=self.read(a),self.read(b);val=self.var()
            self.facts.append(f'(= {t(val)} (ite (= {t(self.flags["C"])} 0) {t(x)} {t(y)}))')
            self.put(rd,val);return pc+4
        if op=='nop':return pc+4
        if op in ('mul','umulh','adc','adds','adcs','sbcs'):
            self.arithmetic(op,fields);return pc+4
        return super().step(pc,hook)

def initialize(m):
    m.set('sp',SP);m.set('x30',EXIT)
    for i in range(19,30):m.put(f'x{i}',Value(0x900000+i,64,f'saved{i}'))

def source(m,j,alias):
    factor=AP if alias in ('square','square-in-place') else BP
    output={'disjoint':OUT,'left':AP,'right':BP,'square':OUT,'square-in-place':AP}[alias]
    for i in range(6):
        m.store(AP+8*i,Value(i+1,64,f'a{i}'))
        m.store(MP+8*i,Value(i+1,64,f'm{i}'))
    if factor==BP:m.store(BP+8*j,Value(7,64,'digit'))
    m.digit=m.load(factor+8*j,64);m.store(NP,Value(11,64,'n0'))
    m.set('x0',output);m.set('x1',AP);m.set('x2',factor+8*j);m.set('x3',MP)
    m.readonly=[(AP,AP+48),(BP,BP+48),(MP,MP+48),(NP,NP+8)]
    m.writable=[(TMP,SP if j==0 else FP)]
    m.set('x5',6 if j==0 else 48)
    if j==0:m.set('x4',NP)
    else:
        m.put('x4',m.load(NP,64));m.set('x20',48-8*j);m.set('x29',FP);m.set('sp',TMP)
        for i in range(6):m.store(TMP+8*i,m.var(f'old{i}'))
        m.put('x19',m.var('old6',1))
    return output,factor

def iteration(code,j,alias):
    m=Trace(code);initialize(m);output,factor=source(m,j,alias)
    start=FIRST if j==0 else ROUND;end=SELECT if j==5 else ROUND
    m.run(m.step(start,lambda *_:False),end)
    require(not m.guards and m.q is not None,'secret-dependent row branch or missing cancellation')
    require([m.addr(m.read(k)) for k in ('x0','x1','x2','x3','x5','x20','sp','x29','x30')]==
            [output,AP,factor+8*(j+1),MP,48,48-8*(j+1),TMP,FP,EXIT], 'row pointer or counter postcondition')
    require(m.read('x4').symbol=='n0','lost Montgomery constant')
    require(all(m.read(f'x{i}').symbol==f'saved{i}' for i in range(25,29)),'row changed preserved registers')
    if j==0:
        require(m.load(FP,64).symbol=='saved29' and m.load(FP+8,64).value==EXIT and
                all(m.load(FP+16+8*(i-19),64).symbol==f'saved{i}' for i in range(19,25)),'original register spill')
    require(sorted(m.ops)==sorted((family,i,op) for family in ('p','red') for i in range(6)
                                  for op in ('mul','umulh') if (family,i,op)!=('red',0,'mul')),
            'different low/high product use')
    # The verified low cancellation theorem specializes to these actual
    # operands. The low red0 product is elided in assembly, but is represented
    # in the equation to count its carry correctly.
    l0=m.piece('red',0)[0]
    m.facts.append(f'(= (+ {t(m.z)} {t(l0)}) (ite (= {t(m.z)} 0) 0 {B}))')
    old='0' if j==0 else series([f'old{i}' for i in range(7)])
    def product(f):return series([f'(+ {t(m.piece(f,i)[0])} (* {B} {t(m.piece(f,i)[1])}))' for i in range(6)])
    result=series([t(m.load(TMP+8*i,64)) for i in range(6)]+[t(m.read('x19'))])
    recurrence=f'(= (* {B} {result}) (+ {old} {product("p")} {product("red")}))'
    low_input='0' if j==0 else 'old0'
    low=f'(= {t(m.z)} (mod (+ {low_input} pl0) {B}))'
    goal=f'(and {low} {recurrence})'
    return m,goal

def selection(code,mod,alias):
    out={'disjoint':OUT,'left':AP,'right':BP,'square':OUT,'square-in-place':AP}[alias]
    m=Trace(code);initialize(m);m.writable=[(TMP,SP),(out,out+48)]
    m.set('x0',out);m.set('x3',MP);m.set('x5',48);m.set('sp',TMP);m.set('x29',FP)
    for i in range(6):
        m.store(MP+8*i,constant(mod>>(64*i)));m.store(TMP+8*i,m.var(f'w{i}'))
    m.put('x19',m.var('w6',1))
    # Original prologue saves the caller frame. The raw tail restores it.
    m.store(FP,Value(0,64,'saved29'));m.store(FP+8,constant(EXIT))
    for i in range(19,25):m.store(FP+16+8*(i-19),Value(0,64,f'saved{i}'))
    m.run(SELECT,EXIT)
    require(m.addr(m.read('sp'))==SP and m.addr(m.read('x0'))==1 and not m.guards,'final return')
    require(all(m.read(f'x{i}').symbol==f'saved{i}' for i in range(19,30)) and m.addr(m.read('x30'))==EXIT,'saved register')
    require(all(m.load(TMP+8*i,64).value==0 and not m.load(TMP+8*i,64).symbol for i in range(6)),'temporary cleanup')
    old=series([f'w{i}' for i in range(7)]);result=series([t(m.load(out+8*i,64)) for i in range(6)])
    m.facts.append(f'(< {old} {2*mod})')
    goal=f'(= {result} (ite (< {old} {mod}) {old} (- {old} {mod})))'
    return m,goal
