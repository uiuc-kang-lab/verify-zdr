"""Native public and flagged BN_num_bits on normalized, at-most-six-limb inputs."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'client-p384-wnaf'))
from native_wnaf import Slice, Counterexample, setmem

ENTRY = 0x3a6224
HEAD = 0x3a62e0
EDGE = 0x3a6384
FINISH = 0x3a6390
WIDTH = 1 << 32
REGS = {'x0', 'x1', 'x2', 'x8', 'x9', 'x10', 'x11', 'x12', 'x13', 'x14', 'x15', 'x16', 'x17', 'x18', 'n', 'z', 'c', 'v'}
CASES = ('zero', 'before_high', 'high', 'past_high')


def width(s, word):
    result = s.bv(0)
    for bit in range(64):
        result = s.a.ite(s.a.bvuge(word,s.bv(1 << bit)),s.bv(bit+1),result)
    return result


class Scan:
    def __init__(self, image, pc, top, capacity, index, flags=0x84):
        self.s = s = Slice(image, pc)
        self.top = s.symbol('top_limbs',top)
        self.cap = s.symbol('allocated_limbs',capacity)
        self.index = s.symbol('scan_index',index)
        self.header = s.symbol('bignum_descriptor',0x51000000)
        self.data = s.symbol('readable_limb_array',0x52000000)
        self.lr = s.symbol('caller_return',0x3b588c)
        self.hi = s.symbol('high_limb',0xf7123400)
        self.flags = s.symbol('object_flags',flags,8)
        # Cap sizes and counters are represented by signed int fields in OpenSSL.
        s.domain.extend([s.a.bvule(self.top,s.bv(6)),s.a.bvule(self.top,self.cap),
                         s.a.bvule(self.cap,s.bv(0x7fffffff)),s.a.distinct(self.hi,s.bv(0))])
        self.high_width = width(s,self.hi)
        self.allowed=[]
        self.hdr('x0',self.header)
        self.hdr('x30',self.lr)
        s.domain.extend([s.a.distinct(self.header,s.bv(0)),s.a.bvugt(self.header+s.bv(24),self.header)])
        end=self.data+self.cap*s.bv(8)
        s.domain.append(s.a.lor([s.a.equal(self.cap,s.bv(0)),s.a.land([s.a.distinct(self.data,s.bv(0)),
            s.a.bvugt(end,self.data),s.a.lor([s.a.bvule(end,self.header),s.a.bvule(self.header+s.bv(24),self.data)])])]))
        for addr,n,*_ in s.segments:
            s.domain.append(s.a.lor([s.a.bvule(self.header+s.bv(24),s.bv(addr)),s.a.bvule(s.bv(addr+n),self.header)]))
            s.domain.append(s.a.lor([s.a.equal(self.cap,s.bv(0)),s.a.bvule(end,s.bv(addr)),s.a.bvule(s.bv(addr+n),self.data)]))
        self.field(0,self.data)
        self.field(8,s.a.extract(31,0,self.top))
        self.field(12,s.a.extract(31,0,self.cap))
        self.field(20,self.flags)

    def field(self,off,v):
        ptr=self.header+self.s.bv(off)
        setmem(self.s,ptr,v)
        self.allowed.append((ptr,v.getBitvectorSize()//8))

    def hdr(self,reg,v):
        self.s.reg(getattr(self.s.r,reg),self.s.bv(v) if isinstance(v,int) else v)

    def check(self,name,**regs):
        for r,v in regs.items():
            self.s.add(name+' '+r,self.s.word(r),v)

    def step(self,p):
        s=self.s
        ins=s.step(p,REGS)
        if ins.getStoreAccess():raise ValueError('bit count wrote memory')
        for access,_ in ins.getLoadAccess():
            rows=[ptr for ptr,n in self.allowed if ptr.evaluate()==access.getAddress() and n==access.getSize()]
            if len(rows)!=1:raise ValueError(f'unowned read at {p:#x}')
            s.add('original read uses this owned field or limb',access.getLeaAst(),rows[0])

    def word32(self,v):
        return self.s.a.zx(32,self.s.a.extract(31,0,v))

    def picked(self,i):
        s=self.s
        return s.a.land([s.a.distinct(self.top,s.bv(0)),s.a.bvuge(i,self.top)])

    def mask(self,i):
        s=self.s
        return s.a.ite(self.picked(i),s.bv(WIDTH-1),s.bv(0))

    def acc(self,i):
        s=self.s
        return self.word32(s.a.ite(self.picked(i),(self.top-s.bv(1))*s.bv(64)+self.high_width,i*s.bv(64)))


def entry(image,kind):
    # Positive flag-clear top is handled by the 6 original public helper checks of #331.
    zero_cap=kind=='empty_capacity'
    ordinary=kind=='ordinary_zero'
    c=Scan(image,ENTRY,0 if ordinary or zero_cap else 4,0 if zero_cap else 8,0,0x80 if ordinary else 0x84)
    s=c.s
    flagged=s.a.distinct(c.flags&s.bv(4,8),s.bv(0,8))
    s.domain.append(s.a.lnot(flagged) if ordinary else flagged)
    if ordinary:
        s.domain.append(s.a.equal(c.top,s.bv(0)))
    else:s.domain.append(s.a.equal(c.cap,s.bv(0)) if zero_cap else s.a.bvugt(c.cap,s.bv(0)))
    for _ in range(25):
        pc=s.word('pc').evaluate()
        if pc in (HEAD,c.lr.evaluate()):break
        c.step(pc)
    else:raise ValueError('different native prologue')
    if ordinary or zero_cap:
        c.check('exact immediate bit length',pc=c.lr,x0=0)
    else:
        c.check('flagged scan entry',pc=HEAD,x8=c.word32(c.top-s.bv(1)),x9=c.top,x10=c.cap,x11=0,
                x12=c.acc(s.bv(0)),x13=c.mask(s.bv(0)),x14=c.data,x15=c.word32(-c.top),x16=64,x30=c.lr)
    s.discharged()
    return len(s.claims)


def transition(image,case,at_first_wrap=False):
    top,i={'zero':(0,300),'before_high':(5,2),'high':(4,3),'past_high':(3,5)}[case]
    if at_first_wrap:
        if case!='zero':raise ValueError('wrap cut is only defined for top zero')
        i=(1<<26)-1
    c=Scan(image,HEAD,top,max(16,i+5),i)
    s=c.s
    i=c.index; t=c.top; nxt=i+s.bv(1)
    s.domain.append(s.a.bvult(i,c.cap))
    if at_first_wrap:
        s.domain.append(s.a.equal(i,s.bv((1<<26)-1)))
    if case=='zero':s.domain.append(s.a.equal(t,s.bv(0)))
    else:
        s.domain.append(s.a.bvugt(t,s.bv(0)))
        s.domain.append({'before_high':s.a.bvult(nxt,t),'high':s.a.equal(nxt,t),'past_high':s.a.bvugt(nxt,t)}[case])
    selected=c.hi if case=='high' else s.symbol('arbitrary_current_or_spare_word',0x8123456789abcdef)
    location=c.data+i*s.bv(8)
    setmem(s,location,selected)
    c.allowed.append((location,8))
    cap_end=c.data+c.cap*s.bv(8)
    s.add('requested 8-byte limb belongs to actual readable capacity',
          s.a.ite(s.a.land([s.a.bvuge(location,c.data),s.a.bvule(location+s.bv(8),cap_end)]),s.bv(1),s.bv(0)),1)
    for reg,val in [('x8',c.word32(t-s.bv(1))),('x9',t),('x10',c.cap),('x11',i),('x12',c.acc(i)),('x13',c.mask(i)),
                    ('x14',c.data),('x15',c.word32(-t)),('x16',64),('x30',c.lr)]:
        c.hdr(reg,val)
    for pc in range(HEAD,EDGE+4,4):c.step(pc)
    c.check('scan invariant at successor',pc=s.a.ite(s.a.equal(nxt,c.cap),s.bv(EDGE+4),s.bv(HEAD)),
            x8=c.word32(t-s.bv(1)),x9=t,x10=c.cap,x11=nxt,x12=c.acc(nxt),x13=c.mask(nxt),
            x14=c.data,x15=c.word32(-t),x16=64,x30=c.lr)
    if at_first_wrap:c.check('32-bit zero-top accumulator crosses its first wrap',x12=0)
    s.discharged()
    return len(s.claims)


def exit_case(image,zero):
    c=Scan(image,EDGE+4,0 if zero else 6,16,0)
    s=c.s
    s.domain.extend([s.a.bvugt(c.cap,s.bv(0)),s.a.equal(c.top,s.bv(0)) if zero else s.a.bvugt(c.top,s.bv(0))])
    c.hdr('x9',c.top);c.hdr('x12',c.acc(c.cap));c.hdr('x30',c.lr)
    for pc in (EDGE+4,FINISH,FINISH+4,FINISH+8):c.step(pc)
    c.check('complete flagged bit count',pc=c.lr,x0=0 if zero else (c.top-s.bv(1))*s.bv(64)+c.high_width)
    s.discharged()
    return len(s.claims)


def leading_word(image):
    """Translate the native 64-way result to the exact integer bit-length intervals."""
    s=Slice(image,ENTRY)
    word=s.symbol('arbitrary_high_word',0x961a32ff1063ef)
    s.domain.append(s.a.distinct(word,s.bv(0)))
    h=width(s,word)
    s.add('positive word gives a legal length',s.a.ite(s.a.land([s.a.bvuge(h,s.bv(1)),s.a.bvule(h,s.bv(64))]),s.bv(1),s.bv(0)),1)
    for k in range(1,65):
        interval=s.a.bvuge(word,s.bv(1<<(k-1)))
        if k<64:interval=s.a.land([interval,s.a.bvult(word,s.bv(1<<k))])
        s.add('exact interval '+str(k),s.a.ite(s.a.equal(h,s.bv(k)),s.bv(1),s.bv(0)),
              s.a.ite(interval,s.bv(1),s.bv(0)))
    s.discharged()
    return len(s.claims)
