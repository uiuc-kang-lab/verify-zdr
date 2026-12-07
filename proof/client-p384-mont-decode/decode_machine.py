"""Decoder-specific NEON and flag instructions, and single symbolic limb access."""
from machine import constant,Value,lit
from layout import LayoutMachine,require,initialize,SP
from words import sym,solve,conjunction,EXIT
B=1<<64
R=B**6
OUT,SCR,MONT,CTX,IN=(0x280000+i*0x1000 for i in range(5))
WD,MD,OD,ID=(0x380000+i*0x1000 for i in range(4))
ROUND,TAIL=0x3a8504,0x3a854c
def ptrs(m,rs):return [m.addr(m.read(r)) for r in rs]
def ldwords(m,p,n):return [m.load(p+8*i,64) for i in range(n)]
def storewords(m,p,vs):
    for i,v in enumerate(vs):m.store(p+8*i,v)
def same(x,y):return f'(= {x.term()} {y.term()})'
def joint(m,vs):
    result=vs[-1]
    for v in reversed(vs[:-1]):result=m.join(result,v)
    return result
def regvec(r):return 'q'+r.split('.')[0][1:]
def bytecode(m):return len(m.touched)

class DecodeMachine(LayoutMachine):
    def __init__(self,code):
        super().__init__(code);self.decls=[sym(f'saved{i}') for i in range(19,30)];self.facts=[]
    def fresh(self,name,bits=64):
        self.decls.append(sym(name,bits));return Value(1,bits,name)
    def prove_words(self,solver,goals,expected='unsat'):
        require(not self.guards,'symbolic path unexpectedly specialized')
        solve(solver,'QF_BV',self.decls+self.defs,self.facts,conjunction(goals),expected)
    def step(self,pc,hook):
        op,body=self.code[pc];a=body.split(', ');self.touched.add(pc)
        if op=='ldrb':
            require(body=='w9, [x1, #0x14]','unexpected byte load')
            self.put('w9',self.crop(self.load(self.addr(self.read('x1'))+20,32),8));return pc+4
        if op=='tst':
            n=32 if a[0][0]=='w' else 64
            self.compare(self.op('and',self.read(a[0]),self.operand(a[1],n)),constant(0,n));return pc+4
        if op=='adrp':
            self.set(a[0],int(a[1][1:],0));return pc+4
        if op=='ldr' and a[0]=='d3':
            require(a==['d3','[x11','#0xd60]'],'unexpected literal load')
            self.reg['q3']=self.crop(self.load(self.addr(self.read('x11'))+0xd60,64),128);return pc+4
        if op=='csinc':
            out,left,right,cond=a
            self.put(out,self.choose(self.cond(cond),self.read(left),self.op('add',self.read(right),constant(1,32))));return pc+4
        if op=='adds':
            pc2=super().step(pc,hook);res=self.read(a[0])
            self.flags['eq']=self.comp('eq',res,constant(0,res.size));return pc2
        if op=='mvn':
            v=self.read(a[1]);self.put(a[0],self.op('eor',v,constant(-1,v.size)));return pc+4
        if op=='movi':
            val=int(a[1][1:],0);lane=64 if a[0].endswith('.2d') else 32
            self.reg[regvec(a[0])]=self.crop(self.join(constant(val,lane),constant(val,lane)),128);return pc+4
        if op=='dup' and a[0].endswith('.2s'):
            v=self.read(a[1]);self.reg[regvec(a[0])]=self.crop(self.join(v,v),128);return pc+4
        if op in ('sub','add','cmlt') and a[0].endswith('.2s'):
            v=self.reg[regvec(a[1])];parts=[]
            for i in range(2):
                x=self.crop(v,32,32*i)
                if op=='cmlt':
                    require(a[2]=='#0','unexpected lane compare');vout=self.choose(self.comp('lt',x,constant(0,32)),constant(-1,32),constant(0,32))
                else:vout=self.op(op,x,self.crop(self.reg[regvec(a[2])],32,32*i))
                parts.append(vout)
            self.reg[regvec(a[0])]=self.crop(self.join(parts[1],parts[0]),128);return pc+4
        if op=='sshll':
            require(a[0].endswith('.2d') and a[1].endswith('.2s') and a[2]=='#0','unexpected widen')
            v=self.reg[regvec(a[1])]
            self.reg[regvec(a[0])]=self.join(self.signed_word(self.crop(v,32,32)),self.signed_word(self.crop(v,32)));return pc+4
        if op=='orr' and a[0].endswith('.16b'):
            self.reg[regvec(a[0])]=self.op('orr',self.reg[regvec(a[1])],self.reg[regvec(a[2])]);return pc+4
        return super().step(pc,hook)

def state(code,mval,n0,top,od=OD):
    m=DecodeMachine(code);initialize(m)
    for r,p in enumerate((OUT,SCR,MONT)):m.set(f'x{r}',p)
    m.store(OUT,constant(od));m.store(SCR,constant(WD));m.store(SCR+8,constant(top,32));m.store(SCR+16,constant(0,32))
    m.store(MONT+0x18,constant(MD));m.store(MONT+0x20,constant(6,32));m.store(MONT+0x28,constant(0,32));m.store(MONT+0x48,constant(n0))
    storewords(m,MD,[constant(mval>>(64*i)) for i in range(6)])
    m.writable=[(SP-80,SP),(WD,WD+96),(od,od+48),(SCR+8,SCR+12),(SCR+16,SCR+20),(OUT+8,OUT+12),(OUT+16,OUT+20)]
    return m
