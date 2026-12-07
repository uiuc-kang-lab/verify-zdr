"""Execute the normalizer with normalized BN storage and arithmetic leaf contracts."""
from triton import MemoryAccess
from binding import Calls, STACK
from width import Counterexample

BATCH = 'ossl_ec_GFp_simple_points_make_affine'
SLOTS = {216:BATCH, 248:'ossl_ec_GFp_mont_field_mul',256:'ossl_ec_GFp_mont_field_sqr',
         272:'ossl_ec_GFp_mont_field_inv',280:'ossl_ec_GFp_mont_field_encode',
         296:'ossl_ec_GFp_mont_field_set_to_one'}
EXEC = ('ossl_ec_wNAF_mul',*SLOTS.values(),'BN_is_zero')
LEAVES = ('BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free','CRYPTO_malloc_array','BN_new',
          'BN_copy','BN_mod_mul_montgomery','BN_to_montgomery','BN_set_word','BN_sub',
          'BN_mod_exp_mont','BN_clear_free','CRYPTO_free','ERR_new','ERR_set_debug','ERR_set_error')

GROUP, CTX, FIELD, MONT, UNIT, T0, T1, EXP, POINTS, PRODUCTS = (0x4000000+i*0x1000 for i in range(10))
RET = 0x7700000
PREFIX, REVERSE, FINAL = 0x3d4a88,0x3d49c4,0x3d4ba0
CELLS = 49  # radix plus X,Y,Z for up to sixteen table entries

def point(i):return 0x4110000+256*i
def coord(i,j):return 0x4120000+256*i+32*j
def prod(i):return 0x4130000+32*i

def basis(i):return tuple(int(j==i) for j in range(CELLS))
R = basis(0)
def times(a,b):
    return None if a is None or b is None else tuple(x+y for x,y in zip(a,b,strict=True))
def inv(a):
    if a is None:raise Counterexample('attempted an ordinary inverse of zero')
    return tuple(-x for x in a)
def mmul(a,b):return times(times(a,b),inv(R))

def require(g,msg):
    if not g:raise Counterexample(msg)

class Trace(Calls):
    def __init__(self,code,sym,method,table,n,mask):
        super().__init__(code)
        self.by_pc={sym[k][0]:k for k in LEAVES}
        self.sym=sym
        self.n=n
        self.mask=mask
        self.values={}
        self.ops=[]
        self.zero_tests=[]
        self.allocated=[]
        self.freed=[]
        self.events=[]
        self.watch=None
        self.fail=None
        self.regions=[]
        self.pending=None
        self.t.setConcreteMemoryAreaValue(method,table)
        for off,v in ((0,method),(64,FIELD),(120,MONT),(128,UNIT)):self.mem(GROUP+off,8,v)
        self.set_value(UNIT,R)
        for i in range(n):
            self.mem(POINTS+8*i,8,point(i));self.mem(PRODUCTS+8*i,8,prod(i))
            for j in range(3):
                self.mem(point(i)+16+8*j,8,coord(i,j))
                a=None if j==2 and mask>>i&1 else self.original(i,j)
                self.set_value(coord(i,j),a)
            self.mem(point(i)+40,4,self.hint(i))
        self.reg('sp',STACK);self.reg('x30',RET)

    def original(self,i,j):return times(R,basis(1+i*3+j))
    def hint(self,i):return int((i%2)==0)
    def check(self,*facts):
        sym=[]
        for f in facts:
            if f.isSymbolized():sym.append(f)
            else:require(f.evaluate(),'native operand, branch or result mismatch')
        if self.pending is not None:self.pending.extend(sym)
        elif sym:super().check(*sym)

    def word(self,value):
        if isinstance(value,int):
            for base,size,term in self.regions:
                if base<=value<base+size:return term+(value-base)
        return value

    def put(self,name,value):
        super().put(name,self.word(value))

    def relocate(self):
        # Each live object gets an independent symbolic address, with the
        # concrete seed used only to locate its bytes in Triton's shadow RAM.
        # Every native address and pointer operand is checked against its term.
        from itertools import combinations
        self.pending=[]
        spans=[(STACK-256,256),(GROUP,144),(CTX,16),(FIELD,24),(MONT,96),
               (UNIT,24),(T0,24),(T1,24),(EXP,24),(POINTS,8*self.n),(PRODUCTS,8*self.n)]
        for i in range(self.n):
            spans.extend([(point(i),48),(prod(i),24),*((coord(i,j),24) for j in range(3))])
        for base,size in spans:
            v=self.t.newSymbolicVariable(64,f'base_{base:x}')
            term=self.a.variable(v)
            self.t.setConcreteVariableValue(v,base)
            self.regions.append((base,size,term))
            self.domain.extend([term!=0,self.a.bvule(term,self.a.bv(2**64-size-1,64))])
        self.disjoint=[]
        for (_,s,a),(_,t,b) in combinations(self.regions,2):
            self.disjoint.append(self.a.lor([self.a.bvule(a+s,b),self.a.bvule(b+t,a)]))
        for loc,target in ([(GROUP+64,FIELD),(GROUP+120,MONT),(GROUP+128,UNIT)] +
                           [(POINTS+8*i,point(i)) for i in range(self.n)] +
                           [(PRODUCTS+8*i,prod(i)) for i in range(self.n)] +
                           [(point(i)+16+8*j,coord(i,j)) for i in range(self.n) for j in range(3)]):
            self.t.assignSymbolicExpressionToMemory(self.t.newSymbolicExpression(self.word(target)),MemoryAccess(loc,8))

    def finish_layout(self):
        if self.pending is not None:
            # The concrete seeds inhabit the full separating precondition.
            require(all(x.evaluate() for x in (*self.domain,*self.disjoint)),'empty relocation seed')
            # Address identities are proved under a weaker set of premises.
            # Null-sensitive instructions only need positivity/no-wrap. Pairwise
            # disjoint storage is the semantic premise for Triton's shadow RAM.
            super().check(*self.pending)

    def ptr(self,name):
        r=self.reg(name);self.check(r==self.word(r.evaluate()));return r.evaluate()
    def args(self,*args):
        self.check(*(self.reg('x'+str(i))==self.word(v) for i,v in enumerate(args)))
    def set_value(self,p,v):
        self.values[p]=v
        self.mem(p+8,4,0 if v is None else 6)
    def ptrargs(self,k):return [self.ptr('x'+str(i)) for i in range(k)]

    def leaf(self,pc,name):
        lr=self.ptr('x30'); at=lr-4
        failed=at==self.fail
        if name in ('BN_CTX_start','BN_CTX_end'):
            self.args(CTX);answer=0
        elif name=='BN_CTX_get':
            self.args(CTX);answer={0x3d4868:T0,0x3d4874:T1,0x3cc994:EXP}[at]
        elif name=='BN_CTX_free':
            self.args(0);answer=0
        elif name=='CRYPTO_malloc_array':
            self.args(self.n,8);answer=PRODUCTS
        elif name=='BN_new':
            answer=prod(len(self.allocated))
            if not failed:self.allocated.append(answer)
        elif name=='BN_clear_free':
            p=self.ptr('x0');require(p in self.allocated and p not in self.freed,'invalid product free')
            self.freed.append(p);answer=0
        elif name=='CRYPTO_free':
            self.args(PRODUCTS);answer=0
        elif name=='BN_copy':
            d,a=self.ptrargs(2);self.ops.append(('copy',d,a))
            if not failed:self.set_value(d,self.values[a])
            answer=d
        elif name=='BN_mod_mul_montgomery':
            d,a,b=self.ptrargs(3);self.args(d,a,b,MONT,CTX);self.ops.append(('mul',d,a,b))
            if not failed:self.set_value(d,mmul(self.values[a],self.values[b]))
            answer=1
        elif name=='BN_to_montgomery':
            d,a=self.ptrargs(2);self.args(d,a,MONT,CTX);self.ops.append(('encode',d,a))
            if not failed:self.set_value(d,times(self.values[a],R))
            answer=1
        elif name=='BN_set_word':
            self.args(EXP,2);self.exp=2;answer=1
        elif name=='BN_sub':
            self.args(EXP,FIELD,EXP);require(self.exp==2,'missing prime-minus-two subtraction');self.exp='p-2';answer=1
        elif name=='BN_mod_exp_mont':
            d,a=self.ptrargs(2);self.args(d,a,EXP,FIELD,CTX,MONT);require(self.exp=='p-2','incorrect exponent')
            self.ops.append(('exp',d,a))
            if not failed:self.set_value(d,inv(self.values[a]))
            answer=1
        elif name.startswith('ERR_'):
            answer=0
        else:raise ValueError(name)
        if failed:self.events.append(at)
        self.skip(lr,0 if failed else answer)

    def run(self,stop,at_least_one=False):
        entered=False
        while (pc:=self.ptr('pc'))!=stop or (at_least_one and not entered):
            entered=True
            if self.watch:self.watch(pc)
            if pc==self.sym['BN_is_zero'][0]:self.zero_tests.append((self.ptr('x30')-4,self.ptr('x0')))
            if pc in self.by_pc:self.leaf(pc,self.by_pc[pc])
            else:self.step(pc)
            if self.steps>16000:raise ValueError('nonterminating native trace')

    def native_frame(self):
        for stores,write in ((self.writes,True),(self.reads,False)):
            for addr,size in stores:
                p=addr.evaluate();self.check(addr==self.word(p))
                if STACK-256<=p<=STACK-size:continue
                if PRODUCTS<=p and p+size<=PRODUCTS+8*self.n:continue
                if any(p==point(i)+40 and size==4 for i in range(self.n)):continue
                if not write and (p in (GROUP,GROUP+64,GROUP+120,GROUP+128) or
                    (self.method<=p and p+size<=self.method+304) or
                    (POINTS<=p and p+size<=POINTS+8*self.n) or
                    any(p==point(i)+off for i in range(self.n) for off in (16,24,32)) or
                    (p-8 in self.values and size==4)):continue
                raise Counterexample(f'unexpected native {"write" if write else "read"} at {p:#x}')

def loop_invariants(m):
    """Assert that the completed prefix and backward carry meet at each seam."""
    zs=[None if m.mask>>i&1 else basis(3+3*i) for i in range(m.n)]
    prefixes=[]
    prefix=times(R,inv(R))
    for z in zs:
        if z is not None:prefix=times(prefix,z)
        prefixes.append(prefix)
    visits=[]
    def check(pc):
        if pc==PREFIX:
            i=m.n-m.ptr('x27')
            require(1<=i<m.n,'prefix index outside table')
            m.check(m.reg('x25')==POINTS+8*i,m.reg('x28')==PRODUCTS+8*i)
            require(m.values[prod(i-1)]==times(R,prefixes[i-1]),'wrong incoming prefix')
            visits.append(('prefix',i))
        elif pc==0x3d4938:
            require(all(m.values[prod(i)]==times(R,p) for i,p in enumerate(prefixes)),'unfinished prefix pass')
            visits.append(('invert',m.n-1))
        elif pc==0x3d4958:
            require(m.values[T0]==inv(times(R,prefixes[-1])),'wrong ordinary inverse at field return')
        elif pc==0x3d49a0:
            require(m.values[T0]==times(R,inv(prefixes[-1])),'wrong reciprocal after two encodings')
        elif pc in (REVERSE,0x3d4b4c):
            i=m.ptr('x27')+1 if pc==REVERSE else 0
            require(0<=i<m.n,'reverse index outside table')
            if i:m.check(m.reg('x28')==POINTS+8*i)
            require(m.values[T0]==times(R,inv(prefixes[i])) and m.values[coord(i,2)]==times(R,zs[i]),
                    'incorrect reverse carry or overwritten original Z')
            visits.append(('reverse',i))
        elif pc==FINAL:
            i=m.n-m.ptr('x28')
            require(0<=i<m.n,'normalization index outside table')
            m.check(m.reg('x23')==POINTS+8*i,m.reg('x27')==1)
            require(m.values[coord(i,2)]==(None if zs[i] is None else times(R,inv(zs[i]))),
                    'incorrect reciprocal at coordinate pass')
            visits.append(('final',i))
    expected=([('prefix',i) for i in range(1,m.n)]+[('invert',m.n-1)]+
              [('reverse',i) for i in reversed(range(m.n))]+[('final',i) for i in range(m.n)]) if m.n else []
    return check,visits,expected

def full(code,sym,method,table,n,mask,fail=None):
    m=Trace(code,sym,method,table,n,mask);m.method=method;m.fail=fail
    # A newly allocated pointer array has arbitrary contents before BN_new
    # returns and the original loop stores each pointer (including NULL).
    for i in range(n):
        m.mem(PRODUCTS+8*i,8,0,f'uninitialized_product_slot_{i}')
    saved=[m.reg(f'x{i}',0x612000+i*8,True) for i in range(19,30)]
    for i,v in enumerate((GROUP,n,POINTS,CTX)):m.reg('x'+str(i),v)
    if fail is None:m.watch,visits,expected=loop_invariants(m)
    m.start(sym[BATCH][0]);m.run(RET);m.native_frame()
    if fail is None:require(visits==expected,'incorrect batch traversal order')
    m.check(m.reg('x0')==int(fail is None),m.reg('sp')==STACK,
            *(m.reg(f'x{i}')==v for i,v in enumerate(saved,19)))
    require(m.allocated==m.freed,'did not release exactly all prefix BNs')
    if fail is not None:
        require(m.events==[fail],'failure was not reached once')
        return m.steps
    require(len(m.allocated)==n,'wrong prefix product array length')
    inv_calls=[s for s in m.ops if s[0]=='exp']
    enc_calls=[s for s in m.ops if s[0]=='encode']
    require(inv_calls==([('exp',T0,prod(n-1))] if n else []) and enc_calls==[('encode',T0,T0)]*(2 if n else 0),
            'incorrect exponentiation or radix correction')
    for i in range(n):
        inf=(mask>>i)&1
        zi=basis(3+i*3)
        for j in range(3):
            original=m.original(i,j)
            v=((None if j==2 else original) if inf else
               R if j==2 else times(original,tuple(-(2+j)*k for k in zi)))
            require(m.values[coord(i,j)]==v,'incorrect final coordinates')
        m.check(m.t.getMemoryAst(MemoryAccess(point(i)+40,4))==(m.hint(i) if inf else 1))
    return m.steps

def local(code,sym,method,table,n,i,zero,phase,relocated=False):
    """Independently enter one loop step with arbitrary volatile scratch.

    Check argument identities (including all permitted in-place operations),
    touched addresses, successor PC and carried pointers/count. Symbolic top
    has the given zero class; its value ranges over all normalized widths.
    """
    m=Trace(code,sym,method,table,n,(1<<i) if zero else 0);m.method=method
    if relocated:m.relocate()
    for j in range(31):m.reg(f'x{j}',0x622000+16*j,True)
    m.put('sp',STACK-112)
    for j,v in ((19,n),(20,CTX),(21,0),(22,PRODUCTS),(23,POINTS),(24,GROUP),(25,T0),(26,T1)):
        m.put(f'x{j}',v)
    suffix=prod(i-1) if i else None
    st=m.mem(coord(i,2)+8,4,0 if zero else 1,'normalized_top')
    m.domain.append(st==0 if zero else m.a.land([m.a.bvuge(st,m.a.bv(1,32)),m.a.bvule(st,m.a.bv(6,32))]))
    x,y,z=(coord(i,j) for j in range(3))
    m.set_value(T0,basis(0));m.set_value(T1,basis(1))
    if i:m.set_value(suffix,basis(2))
    if phase=='prefix':
        m.put('x27',n-i);m.put('x28',PRODUCTS+8*i);m.put('x25',POINTS+8*i)
        m.start(PREFIX);m.run(0x3d4938 if i+1==n else PREFIX,True)
        m.check(m.reg('x27')==n-i-1,m.reg('x28')==m.word(PRODUCTS)+8*(i+1),m.reg('x25')==m.word(POINTS)+8*(i+1))
        ops=[('copy',prod(i),suffix)] if zero else [('mul',prod(i),suffix,z)]
    elif phase=='reverse':
        m.put('x27',i-1);m.put('x28',POINTS+8*i)
        m.start(REVERSE);m.run(0x3d4b4c if i==1 else REVERSE,True)
        m.check(m.reg('x27')==(i-2)%(1<<64),m.reg('x28')==m.word(POINTS)+8*(i-1))
        ops=[] if zero else [('mul',T1,suffix,T0),('mul',T0,T0,z),('copy',z,T1)]
    else:
        m.put('x27',1);m.put('x28',n-i);m.put('x23',POINTS+8*i)
        m.start(FINAL);m.run(0x3d4adc if i+1==n else FINAL,True)
        m.check(m.reg('x28')==n-i-1,m.reg('x23')==m.word(POINTS)+8*(i+1),m.reg('x26')==1,
                m.t.getMemoryAst(MemoryAccess(point(i)+40,4))==(m.hint(i) if zero else 1))
        ops=[] if zero else [('mul',T0,z,z),('mul',x,x,T0),('mul',T0,T0,z),('mul',y,y,T0),('copy',z,UNIT)]
    test_site={'prefix':0x3d4a90,'reverse':0x3d49cc,'final':0x3d4ba8}[phase]
    require(m.zero_tests==[(test_site,z)],'incorrect coordinate tested for infinity')
    for a,nbytes in m.reads:
        p=a.evaluate()
        if p-8 in m.values:require((p,nbytes)==(z+8,4),'inspected another numerical coordinate')
    require(m.ops==ops,'incorrect per-position field dataflow')
    stable={19:n,20:CTX,21:0,22:PRODUCTS,24:GROUP}
    if phase!='final':stable[23]=POINTS
    if phase!='prefix':stable[25]=T0
    if phase!='final':stable[26]=T1
    else:stable[27]=1
    m.check(m.reg('sp')==m.word(STACK-112),*(m.reg(f'x{j}')==m.word(v) for j,v in stable.items()))
    for a,_ in m.writes:
        p=a.evaluate()
        require(STACK-256<=p<STACK or (phase=='final' and not zero and p==point(i)+40),
                'loop step modified unrelated native storage')
    m.native_frame()
    m.finish_layout()
    return m.steps
