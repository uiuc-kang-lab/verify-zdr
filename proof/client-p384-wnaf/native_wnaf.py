"""Original ARM64 entry, signed digit step, bounded output and ordinary return."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'client-cose-signature'))
from machine import Slice, region, slot, cell, setmem, Counterexample

ENTRY, HEAD = 0x3b57f0, 0x3b593c
GET_BIT, NUM_BITS, MALLOC = 0x3a72cc, 0x3a6224, 0x4296d4
REGS = {'sp', 'n', 'z', 'c', 'v', *(f'x{i}' for i in range(31))}
SAVES = [29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
CASES = ('zero_finish', 'zero_continue', 'nonzero_even', 'odd_low', 'odd_high_far', 'odd_high_near')


class Cut:
    def __init__(self, image, pc):
        self.s = s = Slice(image, pc)
        self.frame = region(s, 'frame', 0x50000000, 128)
        self.bn = region(s, 'magnitude', 0x51000000, 24, False)
        self.data = region(s, 'limbs', 0x52000000, 48, False)
        self.lenp = region(s, 'result_length', 0x53000000, 8)
        self.out = region(s, 'allocation', 0x54000000, 385)
        self.lr = s.symbol('caller_return_PC', 0x3c929c)
        self.base = slot(s, self.frame, 128)
        self.initial_region_constraints = len(s.domain)
        s.domain.append(s.a.equal(self.base & s.bv(15), s.bv(0)))
        self.saved = {i:s.word(f'x{i}') for i in SAVES}
        self.saved[30] = self.lr
        self.writes = []
        self.initialized = set()

    def init(self, ptr, value):
        setmem(self.s,ptr,value)
        start=ptr.evaluate()
        self.initialized.update(range(start,start+value.getBitvectorSize()//8))

    def geometry(self, limb_bytes, allocated):
        # Use true dynamic allocation sizes in the logical domain. Regions with
        # maximum sizes serve only as distinct concrete address representatives.
        s=self.s
        del s.domain[:self.initial_region_constraints]
        self.sizes={'frame':s.bv(128), 'magnitude':s.bv(24), 'limbs':limb_bytes,
                    'result_length':s.bv(8), 'allocation':allocated}
        earlier=[(s.bv(base),s.bv(length)) for base,length,*_ in s.segments]
        for r in s.regions:
            p=r.pointer
            n=self.sizes[r.name]
            end=p+n
            s.domain.append(s.a.lor([s.a.equal(n,s.bv(0)),s.a.land([s.a.distinct(p,s.bv(0)),s.a.bvugt(end,p)])]))
            for other,m in earlier:
                s.domain.append(s.a.lor([s.a.equal(n,s.bv(0)),s.a.equal(m,s.bv(0)),s.a.bvule(end,other),s.a.bvule(other+m,p)]))
            earlier.append((p,n))

    def put(self, reg, val):
        self.s.reg(getattr(self.s.r, reg), self.s.bv(val) if isinstance(val, int) else val)

    def check(self, **pairs):
        for r,v in pairs.items():
            self.s.add('register '+r, self.s.word(r), v)

    def original(self, pc, indexed=None):
        s = self.s
        ins = s.step(pc, REGS)
        for writing, pairs in ((False, ins.getLoadAccess()), (True, ins.getStoreAccess())):
            for m, value in pairs:
                ptr, n = m.getAddress(), m.getSize()
                if indexed is not None:
                    if len(ins.getLoadAccess())+len(ins.getStoreAccess())!=1:
                        raise ValueError('unexpected indexed memory operation')
                    addr, expected_size, expected_write = indexed
                    if (n, writing)!=(expected_size, expected_write):
                        raise ValueError('indexed access width or direction changed')
                else:
                    regs = [r for r in s.regions if r.witness <= ptr and ptr+n <= r.witness+r.size]
                    if len(regs)!=1 or (writing and not regs[0].writable):
                        raise ValueError(f'unowned access at {pc:#x}')
                    offset=ptr-regs[0].witness
                    addr = slot(s, regs[0].pointer, offset)
                    s.add('within actual live object',s.a.ite(s.a.bvule(s.bv(offset+n),self.sizes[regs[0].name]),s.bv(1),s.bv(0)),1)
                s.add('native effective address', m.getLeaAst(), addr)
                if writing:
                    self.writes.append((pc,n,value))
                    self.initialized.update(range(ptr,ptr+n))
                elif any(j not in self.initialized for j in range(ptr,ptr+n)):
                    raise ValueError(f'uninitialized native load at {pc:#x}')

    def returned(self):
        self.check(pc=self.lr, sp=self.base, x0=self.out)
        for reg in SAVES:
            if reg!=30: self.s.add('restored saved register', self.s.word(f'x{reg}'), self.saved[reg])

    def saved_stack(self):
        for j,reg in enumerate(SAVES):
            self.init(slot(self.s, self.frame, 32+8*j), self.saved[reg])

    def resume(self, label, addr, result):
        s = self.s
        self.check(x30=addr)
        s.havoc(label)
        self.put('pc',addr)
        self.put('x0',result)


def entry(image, w, zero):
    cut = Cut(image, ENTRY)
    s = cut.s
    n = s.symbol('actual_bit_length', 0 if zero else 360)
    top = s.symbol('canonical_magnitude_top', 0 if zero else 6,32)
    s.domain.extend([s.a.bvule(n,s.bv(384)), s.a.bvule(top,s.bv(6,32))])
    if zero:
        s.domain.extend([s.a.equal(n,s.bv(0)), s.a.equal(top,s.bv(0,32))])
    else:
        s.domain.extend([s.a.bvugt(n,s.bv(0)), s.a.bvugt(top,s.bv(0,32))])
    cut.geometry(s.a.zx(32,top)*s.bv(8), n+s.bv(1))
    low = s.symbol('first_limb',0x12345678)
    cut.init(cut.bn,cut.data)
    cut.init(slot(s,cut.bn,8),top)
    cut.init(slot(s,cut.bn,16),s.bv(0,32))
    cut.init(cut.data,low)
    for reg,val in [('sp',cut.base),('x0',cut.bn),('x1',w),('x2',cut.lenp),('x30',cut.lr)]:
        cut.put(reg,val)
    summaries=[]
    for _ in range(100):
        pc=s.word('pc').evaluate()
        if pc in (HEAD,cut.lr.evaluate()):break
        if pc==NUM_BITS:
            cut.check(pc=NUM_BITS,x0=cut.bn)
            cut.resume('BN_num_bits',0x3b588c,n)
            summaries.append('num_bits')
        elif pc==MALLOC:
            cut.check(pc=MALLOC,x0=n+s.bv(1),x1=0x20dff4,x2=31 if zero else 58)
            cut.resume('CRYPTO_malloc',0x3b5838 if zero else 0x3b58ac,cut.out)
            summaries.append('malloc')
        else:cut.original(pc)
    else:raise ValueError('unexpected prologue path')
    if summaries!=(['malloc'] if zero else ['num_bits','malloc']):
        raise ValueError('wrong helper sequence')
    if zero:
        cut.returned()
        s.add('zero digit',cell(s,cut.out),0)
        s.add('zero reported length',cell(s,cut.lenp,8),1)
    else:
        B=1<<w; K=2*B
        cut.check(pc=HEAD,sp=cut.frame,x8=0,x19=cut.out,x20=cut.lenp,x21=w,x22=cut.bn,x23=0,x24=w+1,
                  x26=low&s.bv(K-1),x27=K,x28=B,x29=slot(s,cut.frame,32))
        for off,size,exp in [(8,8,n+s.bv(1)),(16,4,B-1),(20,4,(-B)%2**32),(24,8,n)]:
            s.add('initialized loop frame',cell(s,slot(s,cut.frame,off),size),exp)
        for j,reg in enumerate(SAVES):
            s.add('prologue saved register',cell(s,slot(s,cut.frame,32+8*j),8),cut.saved[reg])
    s.discharged()
    return len(s.claims)


def transition(image,w,case):
    cut=Cut(image,HEAD)
    s=cut.s
    B=1<<w; K=2*B
    near=case in ('zero_finish','odd_high_near')
    sample={'zero_finish':0,'zero_continue':0,'nonzero_even':2,'odd_low':1,'odd_high_far':B+1,'odd_high_near':B+1}[case]
    v=s.symbol('current_window',sample)
    n=s.symbol('actual_bit_length',w+1 if near else 350)
    i=s.symbol('current_output_count',2)
    bit=s.symbol('next_original_input_bit',1,1)
    cut.geometry(s.bv(0),n+s.bv(1))
    nxt=i+s.bv(w+1)
    s.domain.extend([s.a.bvugt(n,s.bv(0)),s.a.bvule(n,s.bv(384)),
                     s.a.bvule(i,n+s.bv(1) if case=='zero_finish' else n),s.a.bvule(v,s.bv(K))])
    odd=s.a.equal(v&s.bv(1),s.bv(1))
    if case.startswith('zero'):
        s.domain.append(s.a.equal(v,s.bv(0)))
    elif case=='nonzero_even':
        s.domain.extend([s.a.bvugt(v,s.bv(0)),s.a.lnot(odd)])
    elif case=='odd_low':
        s.domain.extend([odd,s.a.bvult(v,s.bv(B))])
    else:
        s.domain.extend([odd,s.a.bvuge(v,s.bv(B))])
    if case not in ('odd_low','nonzero_even'):
        s.domain.append(s.a.bvuge(nxt,n) if near else s.a.bvult(nxt,n))
    cut.saved_stack()
    for off,val in [(8,n+s.bv(1)),(16,s.bv(B-1,32)),(20,s.bv((-B)%2**32,32)),(24,n)]:
        cut.init(slot(s,cut.frame,off),val)
    for reg,val in [('sp',cut.frame),('x8',i),('x19',cut.out),('x20',cut.lenp),('x21',w),('x22',cut.bn),
                    ('x23',0),('x24',w+1),('x26',v),('x27',K),('x28',B),('x29',slot(s,cut.frame,32))]:
        cut.put(reg,val)
    d=s.bv(0) if case.startswith('zero') or case=='nonzero_even' else v if case=='odd_low' else v-s.bv(B if near else K)
    called=0
    for j in range(95):
        pc=s.word('pc').evaluate()
        if (j and pc==HEAD) or pc==cut.lr.evaluate():break
        if pc==GET_BIT:
            cut.check(pc=GET_BIT,x0=cut.bn,x1=nxt)
            cut.resume('proved_BN_is_bit_set',0x3b5928,s.a.zx(63,bit))
            called+=1
        else:cut.original(pc,(cut.out+i,1,True) if pc==0x3b5920 else None)
    else:raise ValueError('unexpected loop path')
    if case=='zero_finish':
        cut.returned()
        if [(p,n) for p,n,_ in cut.writes]!=[(0x3b5a44,8)] or called:raise ValueError('wrong return write')
        s.add('reported count of all emitted bytes',cell(s,cut.lenp,8),i)
    else:
        if [(p,n) for p,n,_ in cut.writes]!=[(0x3b5920,1)] or called!=1:raise ValueError('wrong digit or helper count')
        s.add('digit lies in actual allocation',s.a.ite(s.a.bvult(i,n+s.bv(1)),s.bv(1),s.bv(0)),1)
        s.add('signed output digit',s.a.sx(56,cut.writes[0][2]),d)
        cut.check(pc=HEAD,sp=cut.frame,x8=i+s.bv(1),x19=cut.out,x20=cut.lenp,x21=w,x22=cut.bn,x23=0,x24=w+1,
                  x26=s.a.bvlshr(v-d,s.bv(1))+s.a.zx(63,bit)*s.bv(B),x27=K,x28=B,x29=slot(s,cut.frame,32))
    s.discharged()
    return len(s.claims)


def bit_helper(image, limb, in_range):
    cut=Cut(image,GET_BIT)
    s=cut.s
    index=s.symbol('bit_index',64*limb+2)
    top=s.symbol('number_of_live_limbs',limb+1 if in_range else min(limb,6),32)
    s.domain.extend([s.a.bvule(index,s.bv(389)),s.a.equal(s.a.bvlshr(index,s.bv(6)),s.bv(limb)),
                     s.a.bvule(top,s.bv(6,32)),s.a.bvugt(top,s.bv(limb,32)) if in_range else s.a.bvule(top,s.bv(limb,32))])
    cut.geometry(s.a.zx(32,top)*s.bv(8),s.bv(0))
    cut.init(cut.bn,cut.data);cut.init(slot(s,cut.bn,8),top)
    word=s.symbol('selected_input_limb',1234)
    if in_range:cut.init(slot(s,cut.data,8*limb),word)
    cut.put('x0',cut.bn);cut.put('x1',index);cut.put('x30',cut.lr)
    for _ in range(18):
        pc=s.word('pc').evaluate()
        if pc==cut.lr.evaluate():break
        cut.original(pc)
    else:raise ValueError('unexpected bit-helper path')
    cut.check(pc=cut.lr,x0=(s.a.bvlshr(word,index&s.bv(63))&s.bv(1)) if in_range else 0)
    if cut.writes:raise ValueError('bit helper changed input')
    s.discharged()
    return len(s.claims)


def bit_length(image, top):
    """Normal public flags select the original binary-search implementation for the high limb."""
    cut=Cut(image,NUM_BITS)
    s=cut.s
    cut.geometry(s.bv(top*8),s.bv(0))
    word=s.symbol('nonzero_top_limb',0x940abc0123)
    flags=s.symbol('public_BIGNUM_flags',0,8)
    s.domain.extend([s.a.distinct(word,s.bv(0)),s.a.equal(flags&s.bv(4,8),s.bv(0,8))])
    cut.init(cut.bn,cut.data)
    cut.init(slot(s,cut.bn,8),s.bv(top,32))
    cut.init(slot(s,cut.bn,20),flags)
    cut.init(slot(s,cut.data,8*(top-1)),word)
    cut.put('x0',cut.bn)
    cut.put('x30',cut.lr)
    for _ in range(75):
        pc=s.word('pc').evaluate()
        if pc==cut.lr.evaluate():break
        cut.original(pc)
    else:raise ValueError('unexpected BN_num_bits path')
    high=s.bv(0)
    for bit in range(64):
        high=s.a.ite(s.a.bvuge(word,s.bv(1<<bit)),s.bv(bit+1),high)
    cut.check(pc=cut.lr,x0=s.bv(64*(top-1))+high)
    if cut.writes:raise ValueError('bit length helper wrote to a live object')
    s.discharged()
    return len(s.claims)


WINDOWS = ((0,19,1),(20,69,2),(70,299,3),(300,384,4))


def caller_width(image,lo,hi,w):
    """The ordinary two-scalar loop's bit-length result reaches its width-register store."""
    s=Slice(image,0x3c921c)
    n=s.symbol('scalar_bit_length',lo)
    s.domain.extend([s.a.bvule(s.bv(lo),n),s.a.bvule(n,s.bv(hi))])
    s.reg(s.r.x0,n)
    s.reg(s.r.x24,s.bv(1))
    for _ in range(28):
        pc=s.word('pc').evaluate()
        if pc==0x3c9264:break
        ins=s.step(pc,REGS)
        if ins.getLoadAccess() or ins.getStoreAccess():raise ValueError('unexpected width selector memory access')
    else:raise ValueError('wrong width selector successor')
    s.add('ordinary size selector rejoin',s.word('pc'),0x3c9264)
    s.add('selected signed-digit window',s.word('x23'),w)
    s.discharged()
    return len(s.claims)
