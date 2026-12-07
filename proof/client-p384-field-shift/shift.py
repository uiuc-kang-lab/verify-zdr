"""Symbolic cuts at the linked P-384 field shifts and their correction."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'client-p384-field-sub'))
import subtract as sub
from subtract import Slice,region,setmem,cell,put,until,registers,resume,preserved,load,assign,P,RETURN

R=1<<384
B=1<<64
QUICK1,QUICK,ONE,LONG,FIXED=0x3a8108,0x3a815c,0x3ad3f4,0x3ad5fc,0x3ad664
BITS,COPY,EXPAND,NORM,CMP,SUB=0x3a6224,0x3a679c,0x3a6838,0x3a728c,0x3a70b8,0x3a0b68


def common(image,entry,frame_size):
    s=Slice(image,entry)
    frame=region(s,'stack',0x51000000,frame_size)
    sp=frame+frame_size;s.domain.append((sp&15)==0)
    dst=region(s,'destination',0x52000000,24)
    src=region(s,'separate_source',0x52001000,24,False)
    field=region(s,'field',0x52002000,24,False)
    lr=s.symbol('return_address',RETURN)
    put(s,'sp',sp);put(s,'x30',lr)
    return s,sp,dst,src,field,lr,preserved(s)


def done(s):
    s.discharged()
    return len(s.claims)


def shift_body(image,n,k,alias,use_one,fail=False):
    # Start before any expansion. The valid old descriptors and limb storage
    # may be relocated by the allocator. No old limb pointer is used afterward.
    s,sp,out,src,_,lr,old=common(image,ONE if use_one else LONG,96)
    if alias:src=out
    setmem(s,src+8,s.bv(n,32));setmem(s,src+16,s.bv(0,32))
    for reg,v in dict(x0=out,x1=src,x2=k).items():put(s,reg,v)
    until(s,EXPAND)
    registers(s,x0=out,x1=n+1)
    ret=0x3ad448 if use_one and alias else 0x3ad428 if use_one else 0x3ad6a4
    resume(s,ret,0 if fail else out)
    if fail:
        if not use_one:
            until(s,NORM);registers(s,x0=out);resume(s,0x3ad620,0)
        until(s,lr);registers(s,sp=sp,x0=0,**old)
        return done(s)
    result=region(s,'post_expansion_destination',0x53000000,(n+1)*8)
    source=result if alias else (region(s,'live_source_limbs',0x53001000,8*n,False) if n else s.bv(0))
    setmem(s,out,result);setmem(s,src,source)
    if n:
        v=s.symbol('packed_input',B**(n-1)+5,64*n)
        s.domain.append(s.a.bvuge(v,s.bv(B**(n-1),64*n)))
        assign(s,source,n,v)
        expected=s.a.zx(64,v)<<k
    else:expected=s.bv(0)
    if use_one:
        until(s,lr);registers(s,sp=sp,x0=1,**old)
        top=s.bv(n,32)+s.a.zx(31,s.a.extract(64*n,64*n,expected))
    else:
        until(s,NORM);registers(s,x0=out)
        # Parent bn_correct_top accepts this exact n+1 physical size <=7.
        # Its successful call recomputes the normalized width and preserves words.
        top=s.bv(n+1,32)
    s.add('all shifted words',load(s,result,n+1),expected)
    s.add('actual shift top',cell(s,out+8,4),top)
    s.add('nonnegative',cell(s,out+16,4),0)
    if not alias and n:s.add('preserved source',load(s,source,n),v)
    if not use_one:
        resume(s,0x3ad620,0);until(s,lr);registers(s,sp=sp,x0=1,**old)
    return done(s)


def compare(image,n,index,relation):
    s,sp,x,_,p,lr,old=common(image,CMP,16)
    for obj,t in ((x,n),(p,6)):
        setmem(s,obj+8,s.bv(t,32));setmem(s,obj+16,s.bv(0,32))
    if n==6:
        a=region(s,'left_limbs',0x53000000,48,False);b=region(s,'right_limbs',0x53001000,48,False)
        setmem(s,x,a);setmem(s,p,b)
        for i in range(6):
            pi=(P>>(64*i))%(1<<64);delta=relation if i==index else 0
            xi=s.symbol(f'left_{i}',pi+delta)
            if i>index:s.domain.append(xi==s.bv(pi))
            if i==index:s.domain.append((s.a.bvugt if relation==1 else s.a.bvult)(xi,s.bv(pi)))
            setmem(s,a+8*i,xi);setmem(s,b+8*i,s.bv(pi))
        packed=load(s,a,6);m=s.bv(P,384)
        test=packed==m if relation==0 else (s.a.bvugt if relation>0 else s.a.bvult)(packed,m)
        s.add('unsigned magnitude order',s.a.ite(test,s.bv(1),s.bv(0)),1)
    put(s,'x0',x);put(s,'x1',p);until(s,lr)
    registers(s,sp=sp,x0=relation&0xffffffff,**old)
    return done(s)


def correction(image,n,top,flag):
    # A six-word result exceeds p by at most R-p-1. A seven-word
    # intermediate exceeds p by at least R-p. Exclude impossible output tops.
    lower=max(R-P if n==7 else 1,B**(top-1));upper=min(P-1 if n==7 else R-P-1,B**top-1)
    if not lower<=upper:raise ValueError('unreachable correction class')
    s,sp,out,_,prime,lr,old=common(image,SUB,144)
    width=64*n
    x=s.symbol('original_shifted_integer',P+lower,width)
    s.domain.extend([s.a.bvuge(x,s.bv(P+lower,width)),s.a.bvule(x,s.bv(P+upper,width))])
    d=region(s,'shifted_integer_limbs',0x53000000,8*n)
    m=region(s,'stable_prime_limbs',0x53001000,48,False)
    for obj,t,ptr,f,label in ((out,n,d,flag,'result'),(prime,6,m,0,'field')):
        stored=s.symbol(label+'_all_flags',f,32)
        if label=='result':s.domain.append((stored&4)==flag)
        cap=s.symbol(label+'_capacity',t+1,32)
        s.domain.extend([s.a.bvuge(cap,s.bv(t,32)),s.a.bvule(cap,s.bv(0x7fffffff,32))])
        setmem(s,obj,ptr);setmem(s,obj+8,s.bv(t,32));setmem(s,obj+12,cap)
        setmem(s,obj+16,s.bv(0,32));setmem(s,obj+20,stored)
    assign(s,d,n,x);assign(s,m,6,s.bv(P,384))
    for reg,v in dict(x0=out,x1=out,x2=prime).items():put(s,reg,v)
    if n==6:
        until(s,sub.CMP);registers(s,x0=out,x1=prime)
        # The normalized six-word unsigned comparison is the parent theorem.
        s.add('live numerical comparator operands are ordered',
              s.a.ite(s.a.bvugt(load(s,d,6),load(s,m,6)),s.bv(1),s.bv(0)),1)
        positive=s.symbol('any_positive_signed_comparison',1,32)
        s.domain.append(s.a.bvsgt(positive,s.bv(0,32)))
        resume(s,0x3a0ba8,s.a.zx(32,positive))
    until(s,EXPAND);registers(s,x0=out,x1=n)
    # out holds n live words already. Its actual bn_wexpand runs and reuses
    # this very buffer; neither a new allocation nor a hypothetical failure.
    until(s,sub.WORDS);registers(s,x0=d,x1=d,x2=m,x3=6)
    low=s.a.extract(383,0,x)
    s.add('pinned overlap receives original low words',load(s,d,6),low)
    s.add('pinned overlap receives prime',load(s,m,6),s.bv(P,384))
    diff=low-s.bv(P,384)
    borrow=s.a.ite(s.a.bvult(low,s.bv(P,384)),s.bv(1),s.bv(0))
    assign(s,d,6,diff);resume(s,0x3a0acc,borrow)
    until(s,lr)
    s.add('exact normalized subtraction result',load(s,d,n),x-s.bv(P,width))
    s.add('normalized top',cell(s,out+8,4),top)
    s.add('positive difference',cell(s,out+16,4),0)
    registers(s,sp=sp,x0=1,**old)
    return done(s)


def copied(image,flag,nonempty,expand,fail=False):
    s,sp,out,src,_,lr,old=common(image,COPY,48)
    active=s.symbol('source_top',4 if nonempty else 0,32)
    capacity=s.symbol('source_capacity',7,32)
    s.domain.extend([s.a.bvule(active,s.bv(6,32)),s.a.bvule(active,capacity),
                     s.a.bvule(capacity,s.bv(0x7fffffff,32)),
                     active!=0 if nonempty else active==0])
    size=capacity if flag else active
    oldcap=s.symbol('old_capacity',0 if expand else 9,32)
    if expand and not flag and not nonempty:raise ValueError('cannot expand zero words')
    s.domain.extend([s.a.bvule(oldcap,s.bv(0x7fffffff,32)),
                     s.a.bvult(oldcap,size) if expand else s.a.bvuge(oldcap,size)])
    flags=s.symbol('source_flag_word',flag,32)
    s.domain.append((flags&4)==flag)
    for address,v in ((src+8,active),(src+12,capacity),(src+16,s.bv(0,32)),
                      (src+20,flags),(out+12,oldcap)):
        setmem(s,address,v)
    put(s,'x0',out);put(s,'x1',src)
    if expand:
        until(s,0x3a6540);registers(s,x0=out,x1=s.a.zx(32,size))
        resume(s,0x3a67ec,0 if fail else out)
    if not fail:
        if nonempty:
            # Copy length in bytes is bounded by 8*INT_MAX. The conditional
            # memcpy contract therefore supplies every live limb even on flag 4.
            d=s.symbol('destination_limb_pointer',0x53000000)
            a=s.symbol('source_limb_pointer',0x54000000)
            setmem(s,out,d);setmem(s,src,a)
            until(s,0x56c2f0);registers(s,x0=d,x1=a,x2=s.a.zx(32,size)*8)
            resume(s,0x3a680c,d)
        until(s,lr)
        s.add('copied active top',cell(s,out+8,4),active)
        s.add('nonnegative sign',cell(s,out+16,4),0)
    else:until(s,lr)
    registers(s,x0=0 if fail else out,sp=sp,**old)
    return done(s)


def one_wrapper(image,relation,alias=False,fail=None):
    s,sp,out,src,p,lr,old=common(image,QUICK1,32)
    if alias:src=out
    for reg,v in dict(x0=out,x1=src,x2=p).items():put(s,reg,v)
    until(s,ONE);registers(s,x0=out,x1=src);resume(s,0x3a8120,0 if fail=='shift' else 1)
    if fail!='shift':
        until(s,CMP);registers(s,x0=out,x1=p);resume(s,0x3a8130,relation&0xffffffff)
        if relation>=0:
            until(s,SUB);registers(s,x0=out,x1=out,x2=p,sp=sp,x30=lr,**old)
            return done(s)
    until(s,lr);registers(s,x0=int(fail is None),sp=sp,**old)
    return done(s)


def general_prefix(image,alias,n,fail=False):
    s,sp,out,src,p,lr,old=common(image,QUICK,64)
    if alias:src=out
    for reg,v in dict(x0=out,x1=src,x2=n,x3=p).items():put(s,reg,v)
    if not alias:
        until(s,COPY);registers(s,x0=out,x1=src);resume(s,0x3a818c,0 if fail else out)
    if fail:
        until(s,lr);registers(s,sp=sp,x0=0,**old)
    else:
        until(s,0x3a81a8);registers(s,sp=sp-64,x19=p,x20=out,x21=n,x29=sp-64)
        for off,reg in [(0,29),(8,30),(16,23),(32,22),(40,21),(48,20),(56,19)]:
            s.add('live saved register',cell(s,sp-64+off,8),lr if reg==30 else old[f'x{reg}'])
    return done(s)


def iteration(image,n,gap_class,relation,fail=None):
    # Enters an arbitrary reached loop header with the intact original frame.
    s,sp,out,_,p,lr,old=common(image,0x3a81a8,64)
    base=sp-64
    for off,reg in [(0,29),(8,30),(16,23),(32,22),(40,21),(48,20),(56,19)]:
        setmem(s,base+off,lr if reg==30 else old[f'x{reg}'])
    for reg,v in dict(sp=base,x29=base,x19=p,x20=out,x21=n).items():put(s,reg,v)
    bits=s.symbol('bits_of_current_residue',384-gap_class,32)
    gap=s.bv(384,32)-bits
    s.domain.extend([s.a.bvule(bits,s.bv(384,32)),gap==gap_class if gap_class<n else s.a.bvuge(gap,s.bv(n,32))])
    shift=max(1,gap_class)
    until(s,BITS);registers(s,x0=p);resume(s,0x3a81b0,384)
    until(s,BITS);registers(s,x0=out);resume(s,0x3a81bc,s.a.zx(32,bits))
    until(s,ONE if gap_class==0 else LONG);registers(s,x0=out,x1=out)
    if gap_class:registers(s,x2=shift)
    resume(s,0x3a81e0 if not gap_class else 0x3a81fc,0 if fail=='shift' else 1)
    if fail!='shift':
        until(s,CMP);registers(s,x0=out,x1=p);resume(s,0x3a8210,relation&0xffffffff)
        if relation>=0:
            until(s,SUB);registers(s,x0=out,x1=out,x2=p);resume(s,0x3a8224,0 if fail=='sub' else 1)
    if fail or n==shift:
        until(s,lr);registers(s,x0=int(fail is None),sp=sp,**old)
    else:
        until(s,0x3a81a8);registers(s,sp=base,x29=base,x19=p,x20=out,x21=n-shift)
        for off,reg in [(0,29),(8,30),(16,23),(32,22),(40,21),(48,20),(56,19)]:
            s.add('original caller frame retained',cell(s,base+off,8),lr if reg==30 else old[f'x{reg}'])
    return done(s)
