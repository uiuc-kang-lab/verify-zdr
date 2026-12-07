"""Original P-384 odd lift, normalized right shift and selected caller."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'client-p384-field-sub'))
from subtract import Slice,Counterexample,region,setmem as put_memory,cell,put,registers,resume,preserved,load,P,RETURN,shared

B=1<<64
R=1<<384
ADD,WORDS,ODD,SHIFT,EXPAND=0x3a0880,0x3a109c,0x3a7810,0x3ad4a4,0x3a6838
CALLER,END=0x3d3cdc,0x3d3d1c
REGS=shared.REGS|{f'q{i}' for i in range(5)}

# Arm MRS/MSR transfer NZCV at bits 31..28. Triton models the named system
# register separately from its four condition-code pseudo-registers.
FLAGS={0x3a10f0:('0a423bd5','get','x10'),0x3a1108:('0a421bd5','set','x10'),
       0x3a1110:('09423bd5','get','x9'),0x3a1128:('09421bd5','set','x9'),
       0x3a1138:('09423bd5','get','x9'),0x3a1144:('09421bd5','set','x9')}
# Arm EXT with imm8, SHL and unsigned shift-right-and-accumulate operate on
# little-endian 64-bit lanes. Only these exact linked encodings are admitted.
SIMD={
    0x3ad54c:('410d084e','dup',1,10,None),
    0x3ad574:('4240026e','ext',2,2,2),0x3ad578:('0340006e','ext',3,0,0),
    0x3ad57c:('2140026e','ext',1,1,2),0x3ad580:('4440036e','ext',4,2,3),
    0x3ad584:('21547f4f','shl',1,1,None),0x3ad588:('84547f4f','shl',4,4,None),
    0x3ad58c:('41147f6f','usra',1,2,None),0x3ad590:('64147f6f','usra',4,3,None),
    0x3ad594:('2140016e','ext',1,1,1),0x3ad598:('8240046e','ext',2,4,4),
}


def initialized(s):
    if not hasattr(s,'half_initialized'):s.half_initialized=set()
    return s.half_initialized


def setmem(s,ptr,value):
    put_memory(s,ptr,value)
    address=ptr.evaluate()
    initialized(s).update(range(address,address+value.getBitvectorSize()//8))


def assign(s,ptr,n,value):
    for i in range(n):
        setmem(s,ptr+8*i,s.a.extract(64*i+63,64*i,value))


def memory_step(s,pc):
    ins=s.step(pc,REGS)
    shared.touch(s,ins)
    # In addition to the symbolic address and permissions proof, ensure the
    # checker has not supplied accidental zeros from uninitialized spare words.
    defined=initialized(s)
    for mem,_ in ins.getLoadAccess():
        addr=mem.getAddress()
        if not all(i in defined for i in range(addr,addr+mem.getSize())):
            raise ValueError(f'uninitialized byte at native load {pc:#x}')
    for mem,_ in ins.getStoreAccess():
        addr=mem.getAddress()
        defined.update(range(addr,addr+mem.getSize()))


def lanes(s,n):
    v=s.word(f'q{n}')
    return s.a.extract(63,0,v),s.a.extract(127,64,v)


def walk(s,stop):
    target=stop if isinstance(stop,int) else stop.evaluate()
    for _ in range(300):
        pc=s.word('pc').evaluate()
        if pc==target:
            s.add('reached native boundary',s.word('pc'),stop)
            return
        if pc in FLAGS:
            enc,op,g=FLAGS[pc]
            if op=='get':
                v=s.a.concat([s.bv(0,32),*[s.word(f) for f in 'nzcv'],s.bv(0,28)])
                put(s,g,v)
            else:
                v=s.word(g)
                for j,f in enumerate('nzcv'):s.reg(getattr(s.r,f),s.a.extract(31-j,31-j,v))
        elif pc in SIMD:
            enc,op,d,n,m=SIMD[pc]
            if op=='dup':lo=hi=s.word(f'x{n}')
            else:
                a,b=lanes(s,n)
                if op=='ext':lo,hi=b,lanes(s,m)[0]
                elif op=='shl':lo,hi=a<<63,b<<63
                else:
                    dl,dh=lanes(s,d)
                    lo,hi=dl+s.a.bvlshr(a,s.bv(1)),dh+s.a.bvlshr(b,s.bv(1))
            s.reg(getattr(s.r,f'q{d}'),s.a.concat([hi,lo]))
        else:
            memory_step(s,pc)
            continue
        if s.static(pc,4,5)!=bytes.fromhex(enc):raise ValueError('unexpected Arm encoding')
        s.add('modeled instruction address',s.word('pc'),pc)
        s.steps.append(pc);put(s,'pc',pc+4)
    raise ValueError('unexpected original basic blocks')


def frame(s,size):
    f=region(s,'frame',0x51000000,size)
    sp=f+size;s.domain.append((sp&15)==0)
    lr=s.symbol('caller_return',RETURN)
    put(s,'sp',sp);put(s,'x30',lr)
    return sp,lr,preserved(s)


def done(s):
    s.discharged()
    return len(s.claims)


def lifted(image,n,fail=False):
    s=Slice(image,ADD)
    sp,lr,old=frame(s,80)
    out=region(s,'aliased_addend',0x52000000,24)
    prime=region(s,'modulus',0x52001000,24,False)
    for o,top in ((out,n),(prime,6)):
        setmem(s,o+8,s.bv(top,32));setmem(s,o+16,s.bv(0,32))
    for k,v in dict(x0=out,x1=out,x2=prime).items():put(s,k,v)
    walk(s,EXPAND);registers(s,x0=out,x1=7)
    resume(s,0x3a08d4,0 if fail else out)
    if not fail:
        # After successful preserving expansion, d may have moved. Before the
        # call no limb pointer was loaded; the same original magnitude is here.
        dest=region(s,'post_expansion_addend',0x53000000,56)
        mod=region(s,'prime_words',0x53001000,48,False)
        v=s.symbol('original_canonical_t',B**(n-1)|1,64*n)
        s.domain.extend([s.a.bvuge(v,s.bv(B**(n-1),64*n)),(v&1)==1])
        full=s.a.zx(448-64*n,v);s.domain.append(s.a.bvult(full,s.bv(P,448)))
        assign(s,dest,n,v);assign(s,mod,6,s.bv(P,384))
        setmem(s,out,dest);setmem(s,prime,mod)
        walk(s,WORDS)
        registers(s,x0=dest,x1=dest if n==6 else mod,x2=mod if n==6 else dest,x3=n)
        walk(s,lr)
        z=full+s.bv(P,448)
        s.add('including seventh carry word',load(s,dest,7),z)
        s.add('physical width after odd lift',cell(s,out+8,4),s.bv(6,32)+s.a.extract(415,384,z))
        s.add('nonnegative lifted numerator',cell(s,out+16,4),0)
    else:walk(s,lr)
    registers(s,sp=sp,x0=int(not fail),**old)
    return done(s)


def shifted(image,n,alias,one=False,fail=False):
    s=Slice(image,SHIFT)
    sp,lr,old=frame(s,48)
    out=region(s,'shift_destination',0x52000000,24)
    src=out if alias else region(s,'shift_input',0x52001000,24,False)
    setmem(s,src+8,s.bv(n,32));setmem(s,src+16,s.bv(0,32))
    put(s,'x0',out);put(s,'x1',src)
    if n:
        source=region(s,'shift_original',0x53000000,8*n,alias)
        setmem(s,src,source)
        witness=1 if one else B**(n-1)+2
        v=s.symbol('normalized_input',witness,64*n)
        s.domain.append(s.a.bvuge(v,s.bv(B**(n-1),64*n)))
        if n==1:s.domain.append(v==1 if one else v!=1)
        assign(s,source,n,v)
        if alias:dest=source
        else:
            walk(s,EXPAND);registers(s,x0=out,x1=n)
            resume(s,0x3ad4f0,0 if fail else out)
            if not fail:
                dest=region(s,'post_expansion_output',0x54000000,8*n)
                setmem(s,out,dest)
    walk(s,lr)
    registers(s,sp=sp,x0=int(not fail),**old)
    if not fail:
        if n:
            high=s.a.extract(n*64-1,(n-1)*64,v)
            top=s.bv(n,32)-s.a.ite(high==1,s.bv(1,32),s.bv(0,32))
            s.add('logical half of all input words',load(s,dest,n),s.a.bvlshr(v,s.bv(1,64*n)))
            if not alias:s.add('entire original input intact',load(s,source,n),v)
            if (0x3ad568 in s.steps)!=(n>=5 and not alias):raise ValueError('wrong vector/scalar selection')
        else:top=0
        s.add('right shift normalized top',cell(s,out+8,4),top)
        s.add('right shift sign',cell(s,out+16,4),0)
    return done(s)


def normalized_top(s,v):
    top=s.bv(0,32)
    for i in range(7):
        top=s.a.ite(s.a.bvuge(v,s.bv(B**i,448)),s.bv(i+1,32),top)
    return top


def point(image,n,odd,alias,fail=None):
    s=Slice(image,CALLER)
    stack=region(s,'point_frame_field_slot',0x51000000,32)
    point=region(s,'point_destination',0x52001000,32,False)
    tmp=region(s,'normalized_subtraction',0x52002000,24)
    mod=region(s,'field',0x52003000,24,False)
    y=tmp if alias else region(s,'point_y',0x52004000,24)
    setmem(s,point+24,y);setmem(s,stack+16,mod);setmem(s,tmp+8,s.bv(n,32));setmem(s,tmp+16,s.bv(0,32))
    if n:
        words=region(s,'original_representative',0x53000000,8*n,False)
        val=s.symbol('representative',max(B**(n-1),2) | int(odd),64*n)
        s.domain.extend([s.a.bvuge(val,s.bv(B**(n-1),64*n)),(val&1)==int(odd)])
        v=s.a.zx(448-64*n,val)
        s.domain.append(s.a.bvult(v,s.bv(P,448)))
        setmem(s,tmp,words);assign(s,words,n,val)
    else:v=s.bv(0,448)
    for k,val in dict(sp=stack,x0=int(fail!='sub'),x21=point,x24=tmp).items():put(s,k,val)
    lift=v
    if fail!='sub':
        walk(s,ODD);registers(s,x0=tmp)
        walk(s,0x3d3ce8);registers(s,x0=int(odd))
        if odd:
            walk(s,ADD);registers(s,x0=tmp,x1=tmp,x2=mod)
            resume(s,0x3d3cfc,int(fail!='add'))
            if fail!='add':
                lift=v+s.bv(P,448)
                words=region(s,'expanded_lift',0x53002000,56)
                # Instantiate the proved in-place BN_add interface using its
                # relocated storage, physical top, sign, and all seven words.
                setmem(s,tmp,words);setmem(s,tmp+8,normalized_top(s,lift))
                setmem(s,tmp+16,s.bv(0,32));assign(s,words,7,lift)
        if fail!='add':
            walk(s,SHIFT);registers(s,x0=y,x1=tmp)
            s.add('input has proved normalized shift width',cell(s,tmp+8,4),normalized_top(s,lift))
            s.add('shift input sign',cell(s,tmp+16,4),0)
            if n:
                s.add('actual right shift reads the live word buffer',cell(s,tmp,8),words)
                expected=lift if odd else s.a.extract(n*64-1,0,lift)
                s.add('exact shift argument contents',load(s,words,7 if odd else n),expected)
            resume(s,0x3d3d0c,int(fail!='shift'))
            if not fail:
                s.add('callee receives exact even integer',lift&1,0)
                half=s.a.bvlshr(lift,s.bv(1,448))
                s.add('doubling returns exact lifted integer',half+half,lift)
                s.add('returned coordinate under field prime',s.a.ite(s.a.bvult(half,s.bv(P,448)),s.bv(1),s.bv(0)),1)
    walk(s,END)
    registers(s,x21=int(not fail),sp=stack)
    return done(s)


def expansion(image,adequate):
    """The sufficient-capacity path returns the descriptor with all storage unchanged."""
    s=Slice(image,EXPAND)
    out=region(s,'descriptor',0x52000000,24,False)
    sp=s.word('sp');lr=s.symbol('return_address',RETURN)
    cap=s.symbol('capacity',9 if adequate else 0,32)
    n=s.symbol('requested_words',6,32)
    s.domain.extend([s.a.bvule(cap,s.bv(0x7fffffff,32)),s.a.bvuge(n,s.bv(1,32)),
                     s.a.bvule(n,s.bv(7,32)),(s.a.bvuge if adequate else s.a.bvult)(cap,n)])
    setmem(s,out+12,cap)
    put(s,'x0',out);put(s,'x1',s.a.zx(32,n));put(s,'x30',lr)
    old=preserved(s);walk(s,lr if adequate else 0x3a6540)
    registers(s,x0=out,x1=s.a.zx(32,n),x30=lr,sp=sp,**old)
    return done(s)


def intervals():
    """All nonempty intersections of physical input width, parity and carry class."""
    yield 0,False,False,0,0
    for n in range(1,7):
        for odd in (False,True):
            ranges=[(False,0,P-1)] if not odd else [(False,0,R-P-1),(True,R-P,P-1)]
            for carry,a,b in ranges:
                low=max(B**(n-1),a); high=min(B**n-1,b)
                first=low+((int(odd)-low)%2)
                if first<=high:yield n,odd,carry,first,high


def joined(image,case,alias):
    """Continuous execution of the original success path with adequate caller capacities."""
    n,odd,carry,lo,hi=case
    s=Slice(image,CALLER)
    fr=region(s,'caller_and_nested_helper_frame',0x51000000,112)
    sp=fr+80;s.domain.append((sp&15)==0)
    point=region(s,'point_with_public_Y_slot',0x52000000,32,False)
    tmp=region(s,'normalized_t',0x52001000,24)
    y=tmp if alias else region(s,'point_Y_BIGNUM',0x52002000,24)
    mod=region(s,'canonical_prime_descriptor',0x52003000,24,False)
    src_need=7 if odd else n
    shifted_words=6+int(carry) if odd else n
    t=s.symbol('field_input',lo,448)
    s.domain.extend([s.a.bvuge(t,s.bv(lo,448)),s.a.bvule(t,s.bv(hi,448)),(t&1)==int(odd)])
    for obj,minimum,label in [(tmp,src_need,'temp'),*([(y,shifted_words,'Y')] if not alias else [])]:
        capacity=s.symbol(label+'_dmax',minimum,32)
        s.domain.extend([s.a.bvuge(capacity,s.bv(minimum,32)),s.a.bvule(capacity,s.bv(0x7fffffff,32))])
        setmem(s,obj+12,capacity)
    setmem(s,point+24,y);setmem(s,sp+16,mod)
    setmem(s,tmp+8,s.bv(n,32));setmem(s,tmp+16,s.bv(0,32))
    if n:
        orig=region(s,'temporary_limbs',0x53000000,8*src_need)
        setmem(s,tmp,orig);assign(s,orig,n,t)
        dest=orig if alias else region(s,'Y_limbs',0x53001000,8*shifted_words)
        setmem(s,y,dest)
    if odd:
        p=region(s,'prime_limbs',0x53002000,48,False)
        setmem(s,mod,p);setmem(s,mod+8,s.bv(6,32));setmem(s,mod+16,s.bv(0,32))
        assign(s,p,6,s.bv(P,384))
    for k,v in dict(sp=sp,x21=point,x24=tmp,x0=1).items():put(s,k,v)
    expected=t+s.bv(P,448) if odd else t
    walk(s,SHIFT)
    registers(s,x0=y,x1=tmp)
    s.add('original numerical caller supplied exact physical shift width',cell(s,tmp+8,4),shifted_words)
    if n:
        s.add('full original numerator on entry to right shift',load(s,orig,shifted_words),
              s.a.extract(64*shifted_words-1,0,expected))
    walk(s,END)
    if (ADD in s.steps)!=odd or (0x3ad568 in s.steps)!=(shifted_words>=5 and not alias):
        raise ValueError('unrecognized full numerical path')
    result=s.a.bvlshr(expected,s.bv(1,448))
    if n:
        got=load(s,dest,shifted_words)
        s.add('all returned limbs from continuous execution',got,s.a.extract(64*shifted_words-1,0,result))
    s.add('canonical returned width on the live Y descriptor',cell(s,y+8,4),normalized_top(s,result))
    s.add('canonical returned sign on the live Y descriptor',cell(s,y+16,4),0)
    registers(s,x21=1,sp=sp)
    return done(s)
