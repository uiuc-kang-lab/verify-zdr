"""Interpret the selected wNAF routing and group operations in the free abelian group."""
from triton import MemoryAccess
from binding import Calls, STACK
from width import Counterexample

GROUP, OUT, U1, U2, Q, G, CTX, OUTX, ORDER, COFACTOR = [0x4100000+4096*i for i in range(10)]
STORE=0x4200000
DIGITS=[0x4400000,0x4401000]
RETURN=0x7300000
MUL='ossl_ec_wNAF_mul'
EXEC=('ossl_ecdsa_simple_verify_sig','EC_POINT_mul',MUL,'EC_GROUP_get0_generator','EC_GROUP_copy','BN_is_zero','ossl_ec_point_blind_coordinates')
LEAVES=('BN_num_bits','bn_compute_wNAF','CRYPTO_malloc_array','EC_POINT_new','EC_POINT_copy',
        'EC_POINT_dbl','EC_POINT_add','EC_POINT_invert','EC_POINT_set_to_infinity',
        'ossl_ec_GFp_simple_points_make_affine','ossl_ec_GFp_simple_blind_coordinates',
        'BN_CTX_free','EC_POINT_free','EC_POINT_clear_free','CRYPTO_free','EC_POINT_get_affine_coordinates')
WINDOWS=((0,19),(20,69),(70,299),(300,384))
ZERO=(0,0,0)
POINTS={Q:(0,1,0),G:(0,0,1)}
SLOTS={104:'ossl_ec_GFp_simple_point_copy',112:'ossl_ec_GFp_simple_point_set_to_infinity',184:'ossl_ec_GFp_simple_is_at_infinity',128:'ossl_ec_GFp_simple_point_get_affine_coordinates',160:'ossl_ec_GFp_simple_add',
       168:'ossl_ec_GFp_simple_dbl',176:'ossl_ec_GFp_simple_invert',
       216:'ossl_ec_GFp_simple_points_make_affine',408:'ossl_ec_GFp_simple_blind_coordinates'}


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))

def scale(k,a):
    return tuple(k*x for x in a)


class Run(Calls):
    def __init__(self,code,sym):
        super().__init__(code)
        self.by_pc={sym[n][0]:n for n in LEAVES}
        self.sym=sym
        self.nodes={**POINTS}
        self.built={}
        self.calls=[]
        self.fresh=0x4500000
        self.got=[]
        self.effects=[]

    def check(self,*goals):
        symbolic=[]
        for g in goals:
            if g.isSymbolized():symbolic.append(g)
            elif not g.evaluate():raise Counterexample('incorrect native result/operand')
        if symbolic:super().check(*symbolic)

    def args(self,*expected):
        self.check(*(self.reg(f'x{i}')==v for i,v in enumerate(expected)))

    def pointer(self,i):
        r=self.reg(f'x{i}'); self.check(r==r.evaluate()); return r.evaluate()

    def at(self,pc):
        while (current:=self.pointer_pc())!=pc:
            self.one(current)
            if self.steps>4000:raise ValueError('unexpected wNAF path')

    def pointer_pc(self):
        r=self.reg('pc');self.check(r==r.evaluate());return r.evaluate()

    def allocate(self):
        self.fresh+=0x1000
        return self.fresh

    def one(self,pc):
        name=self.by_pc.get(pc)
        if name is None:
            self.step(pc);return
        lr=self.pointer(30)
        self.calls.append((name,lr-4))
        if name=='BN_num_bits':
            idx=len(self.got)
            self.args((U2,U1)[idx]); res=self.bits[idx]
        elif name=='bn_compute_wNAF':
            idx=len(self.got)
            self.args((U2,U1)[idx],self.widths[idx],self.arrays[1]+idx*8)
            self.t.assignSymbolicExpressionToMemory(self.t.newSymbolicExpression(self.lengths[idx]),MemoryAccess(self.arrays[1]+idx*8,8))
            self.got.append(idx)
            res=DIGITS[idx]
        elif name=='CRYPTO_malloc_array':
            size=(2,2,3,2,sum(1<<(w-1) for w in self.widths)+1)[len(self.arrays)]
            self.args(size,8)
            res=self.allocate();self.arrays.append(res)
        elif name=='EC_POINT_new':
            self.args(GROUP);res=self.allocate()
        elif name=='EC_POINT_copy':
            dst,src=(self.pointer(i) for i in range(2))
            self.nodes[dst]=self.nodes[src]
            res=1
        elif name=='EC_POINT_add':
            self.args(GROUP)
            dst,left,right=(self.pointer(i) for i in (1,2,3))
            self.check(self.reg('x4')==CTX)
            self.nodes[dst]=plus(self.nodes[left],self.nodes[right])
            res=1
        elif name=='EC_POINT_dbl':
            self.args(GROUP)
            dst,src=(self.pointer(i) for i in (1,2));self.check(self.reg('x3')==CTX)
            self.nodes[dst]=scale(2,self.nodes[src]);res=1
        elif name=='EC_POINT_invert':
            self.args(GROUP,OUT,CTX)
            self.nodes[OUT]=scale(-1,self.nodes[OUT]);res=1
        elif name=='EC_POINT_set_to_infinity':
            self.args(GROUP,OUT);self.nodes[OUT]=ZERO;res=1
        elif name=='ossl_ec_GFp_simple_points_make_affine':
            self.args(GROUP,sum(1<<(w-1) for w in self.widths),self.arrays[4],CTX)
            # This point normalization preserves each individual group element.
            res=1
        elif name=='ossl_ec_GFp_simple_blind_coordinates':
            self.args(GROUP,OUT,CTX);res=1
        elif name in ('EC_POINT_free','EC_POINT_clear_free','CRYPTO_free','BN_CTX_free'):
            if name=='BN_CTX_free':self.args(0)
            else:
                ptr=self.pointer(0)
                if ptr in (GROUP,Q,G,U1,U2,CTX,OUT,OUTX,ORDER,COFACTOR):
                    raise Counterexample('cleanup freed live caller storage')
            res=0
        else:raise ValueError(f'unexpected {name} at {pc:#x}')
        self.skip(lr,res)


def setup(code,sym,method,table,wq,wg,return_cut=False):
    m=Run(code,sym)
    m.t.setConcreteMemoryAreaValue(method,table)
    for obj,off in [(GROUP,32),(Q,8),(OUT,8)]:
        m.mem(obj,8,method);m.mem(obj+off,4,715)
    for off,ptr in ((8,G),(16,ORDER),(24,COFACTOR),(160,0)):m.mem(GROUP+off,8,ptr)
    m.mem(ORDER+8,4,6);m.mem(COFACTOR+8,4,1)
    for reg,val in [('sp',STACK),('x19',CTX),('x21',GROUP),('x22',U1),('x23',Q),('x26',U2),('x0',OUT)]:
        m.reg(reg,val)
    m.mem(STACK+8,8,OUTX)
    m.arrays=[];m.bits=[];m.widths=(wq,wg);m.lengths=[]
    for idx,w in enumerate(m.widths):
        lo,hi=WINDOWS[w-1]
        v=m.t.newSymbolicVariable(32,f'bit_length_{idx}')
        bits=m.a.variable(v);m.t.setConcreteVariableValue(v,lo)
        m.domain.extend([m.a.bvuge(bits,m.a.bv(lo,32)),m.a.bvule(bits,m.a.bv(hi,32))])
        m.bits.append(m.a.zx(32,bits))
        l=m.t.newSymbolicVariable(64,f'digit_length_{idx}')
        length=m.a.variable(l);m.t.setConcreteVariableValue(l,max(1,lo))
        m.domain.extend([m.a.bvuge(length,m.a.bv(1,64)),m.a.bvule(length,m.a.bv(385,64))])
        m.lengths.append(length)
    m.start(0x3cbc64);m.at(sym['EC_POINT_mul'][0]);m.args(GROUP,OUT,U1,Q,U2,CTX)
    m.at(sym[MUL][0]);m.args(GROUP,OUT,U1,1,STACK-72,STACK-80,CTX)
    m.check(m.t.getMemoryAst(MemoryAccess(STACK-72,8))==Q,
            m.t.getMemoryAst(MemoryAccess(STACK-80,8))==U2)
    m.at(0x3c98b8)
    if m.got!=[0,1] or m.calls.count(('bn_compute_wNAF',0x3c9298))!=2 or m.calls.count(('BN_num_bits',0x3c9218))!=2:
        raise ValueError('missing binary recoding calls')
    m.check(m.reg('x21')==m.a.ite(m.a.bvugt(*m.lengths),*m.lengths),m.reg('x19')==1,m.reg('x27')==0)
    def read_word(addr):
        r=m.t.getMemoryAst(MemoryAccess(addr,8));m.check(r==r.evaluate());return r.evaluate()
    m.check(m.reg('sp')==STACK-336,m.reg('x29')==STACK-176,
            m.reg('x24')==GROUP,m.reg('x26')==m.arrays[2],m.reg('x22')==CTX,m.reg('x9')==2)
    base=STACK-336
    for off,expected in ((16,CTX),(24,OUT),(32,m.arrays[3]),(72,2),(128,m.arrays[0]),(136,m.arrays[1])):
        m.check(m.t.getMemoryAst(MemoryAccess(base+off,8))==expected)
    for idx,expected in enumerate(DIGITS):
        m.check(m.t.getMemoryAst(MemoryAccess(m.arrays[2]+8*idx,8))==expected)
    table_sizes=[]
    for idx,w in enumerate(m.widths):
        size=1<<(w-1)
        p=read_word(m.arrays[3]+idx*8)
        tags=[m.nodes[read_word(p+i*8)] for i in range(size)]
        if tags!=[scale(2*i+1,POINTS[(Q,G)[idx]]) for i in range(size)]:
            raise Counterexample('computed odd-point table has incorrect coefficients')
        table_sizes.append(size)
    if ('ossl_ec_GFp_simple_points_make_affine',0x3c9880) not in m.calls:
        raise ValueError('missing batch normalization')
    if return_cut:return m
    return dict(instructions=m.steps,table_sizes=table_sizes)


def finish(m,empty,negative):
    """Start at final sign correction, then execute all cleanup and the original callback."""
    m.put('x19',int(empty));m.put('x27',int(negative))
    m.nodes[OUT]=(1,0,0)
    m.put("x28",1);m.start(0x3c9a90)
    m.at(m.sym['EC_POINT_get_affine_coordinates'][0])
    m.args(GROUP,OUT,OUTX,0,CTX)
    answer=ZERO if empty else ((-1,0,0) if negative else (1,0,0))
    if m.nodes[OUT]!=answer:raise Counterexample('wrong logical result after final sign correction')
    return dict(instructions=m.steps,final_coefficients=m.nodes[OUT],affine_return_pc=hex(m.pointer(30)))

def no_precomp_copy(code,sym):
    m=Run(code,sym)
    m.reg('x19',GROUP);m.reg('x20',GROUP+512)
    m.mem(GROUP+160,8,0x5000000,'previous_precomputation')
    tag=m.mem(GROUP+512+152,4,0,'source_tag');m.domain.append(tag==0)
    m.start(0x3c6520);m.at(0x3c6560)
    m.check(m.t.getMemoryAst(MemoryAccess(GROUP+160,8))==0,
            m.t.getMemoryAst(MemoryAccess(GROUP+152,4))==0)
    return m.steps
