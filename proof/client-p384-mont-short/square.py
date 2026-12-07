"""Lift the selected ordinary and Comba square bodies to integer carry equations."""
from encode import EncodeMachine
from machine import Value,constant
from layout import aggregate,require
from words import BASE,EXIT,MASK,solve

STACK=0x600000
DATA,DEST,TEMP=0x700000,0x710000,0x720000


def term(v):return v.symbol or str(v.value)


class SquareMachine(EncodeMachine):
    def __init__(self,code,w):
        super().__init__(code)
        self.width=w;self.decls=[];self.facts=[];self.bounds={};self.samples={};self.halves={};self.nzcv={}
        self.source=[Value(i+234,64,f'a{i}') for i in range(w)]
        for i,value in enumerate(self.source):self.mem[DATA+8*i]=value
        self.writable=[(DEST,DEST+16*w),(TEMP,TEMP+16*w),(STACK-256,STACK)]
        self.readonly=[(DATA,DATA+8*w)]

    def var(self,name,upper=MASK,sample=0):
        if not name:name=f'u{len(self.bounds)}'
        require(name not in self.bounds,'duplicate symbol')
        self.decls.append(f'(declare-const {name} Int)')
        self.facts.append(f'(and (<= 0 {name}) (<= {name} {upper}))')
        self.bounds[name]=upper;self.samples[name]=sample
        return Value(sample,64,name)

    def crop(self,v,n,offset=0):
        if v.symbol in self.bounds and offset==0 and self.bounds[v.symbol]<(1<<n):
            return Value(v.value,n,v.symbol)
        return super().crop(v,n,offset)

    def load(self,p,n):
        v=self.mem[p];require(v.size==n,'square load width');return v
    def store(self,p,v):self.mem[p]=v

    def half(self,a,b):
        require(a in self.source and b in self.source,'multiplication used a non-input limb')
        i,j=sorted((self.source.index(a),self.source.index(b)))
        if (i,j) not in self.halves:
            sample=a.value*b.value
            lo=self.var(f'l{i}_{j}',sample=sample&MASK);hi=self.var(f'h{i}_{j}',sample=sample>>64)
            self.facts.append(f'(<= (+ {term(lo)} (* {BASE} {term(hi)})) {MASK*MASK})')
            self.halves[i,j]=lo,hi
        return self.halves[i,j]

    def step(self,pc,hook):
        op,body=self.code[pc]
        f=body.split(', ');self.touched.add(pc)
        if op in ('mul','umulh'):
            self.put(f[0],self.half(self.read(f[1]),self.read(f[2]))[op=='umulh'])
        elif op=='cset' and f[1]=='hs':
            self.put(f[0],self.cond('hs'))
        elif op=='mrs':
            require(f[1]=='nzcv','unrecognized flags read')
            # Only C is restored and used on this path. Keep its provenance even if moved.
            tag=f'flags{len(self.nzcv)}';self.nzcv[tag]=self.cond('hs');self.put(f[0],Value(0,64,tag))
        elif op=='msr':
            require(f[0]=='nzcv','unrecognized flags write')
            self.flags={'hs':self.nzcv[self.read(f[1]).symbol]}
        elif op=='cmp' and f[0].startswith('x') and self.read(f[0]).symbol in self.bounds:
            a=self.read(f[0]);b=self.read(f[1])
            flag=self.var(None,upper=1,sample=int(a.value<b.value))
            self.facts.append(f'(= {term(flag)} (ite (< {term(a)} {term(b)}) 1 0))')
            self.flags={'lo':flag}
        elif op in ('adds','adc','adcs','cmn','cinc') or (op=='add' and len(f)==3
             and f[1].startswith('x') and self.read(f[1]).symbol in self.bounds):
            if op=='cmn':
                dest='xzr';a,b=self.read(f[0]),self.read(f[1]);c=constant(0)
            else:
                dest=f[0];a=self.read(f[1])
                if op=='cinc':
                    require(f[2] in ('hs','lo'),'unrecognized conditional increment');b=constant(0)
                else:b=self.read(f[2])
                c=self.cond(f[2]) if op=='cinc' else self.cond('hs') if op in ('adcs','adc') else constant(0)
            require(a.size==b.size==64,'unexpected 32-bit limb operation')
            sample=a.value+b.value+c.value
            val=self.var(None,sample=sample&MASK)
            carry=self.var(None,upper=1,sample=sample>>64)
            self.facts.append(f'(= (+ {term(a)} {term(b)} {term(c)}) (+ {term(val)} (* {BASE} {term(carry)})))')
            self.put(dest,val)
            if op in ('adds','adcs','cmn'):self.flags={'hs':carry}
        else:return super().step(pc,hook)
        return pc+4


def square(solver,code,pcs,w,wrong=False):
    m=SquareMachine(code,w)
    for reg,value in [('sp',STACK),('x30',EXIT),('x0',DEST),('x1',DATA),('w2',w),('x3',TEMP)]:
        m.set(reg,value)
    for i in range(19,30):m.put(f'x{i}',Value(65+i,64,f'saved{i}'))
    m.run(pcs['bn_sqr_comba4' if w==4 else 'bn_sqr_normal'],EXIT)
    require(m.read('sp').value==STACK and m.read('x30').value==EXIT and
            all(m.read(f'x{i}')==Value(65+i,64,f'saved{i}') for i in range(19,30)),'square ABI')
    require(not m.guards and not m.defs,'square branch or data operation not covered by the integer lift')
    out=aggregate([term(m.load(DEST+8*i,64)) for i in range(2*w)])
    expected=[];substituted=[]
    for i in range(w):
        for j in range(i,w):
            lo,hi=m.halves[i,j];coefficient=(1 if i==j else 2)*BASE**(i+j)
            expected.append(f'(* {coefficient} (+ {term(lo)} (* {BASE} {term(hi)})))')
            substituted.append(f'(* {coefficient} a{i} a{j})')
    def total(terms):return '(+ '+' '.join(terms)+' 0)'
    # MUL/UMULH are interpreted as the two halves of the same input product.
    # The stronger LIA check even allows unrelated, bounded products for each pair.
    sample=[f'(= {key} {number})' for key,number in m.samples.items()]
    solve(solver,'QF_LIA',m.decls,m.facts+sample,'false','sat')
    solve(solver,'QF_LIA',m.decls,m.facts+(sample if wrong else []),f'(= {out} {total(expected)})',
          'sat' if wrong else 'unsat')
    operand=aggregate([f'a{i}' for i in range(w)])
    solve(solver,'QF_NIA',[f'(declare-const a{i} Int)' for i in range(w)],[],
          f'(= (* {operand} {operand}) {total(substituted)})')
    return len(m.touched)
