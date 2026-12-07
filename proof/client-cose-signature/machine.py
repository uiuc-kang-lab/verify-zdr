"""Source-bound ARM64 transfer rules for the COSE message builder, with two SMT solvers."""
from pathlib import Path
import struct
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'proof/nsm-issuer'))
from response_loops import Slice
from request_execution import Counterexample
from triton import MemoryAccess

ENTRY,HEAD,RETURN,GROW=0x5212ac,0x521714,0x5215ec,0x5709b8
FLAGS={'n','z','c','v'}
HEADER_REGS={'sp','x0','x8','x9','x10','x11','x19','x20','x21','x22','x23','x24','x29','x30'}|FLAGS

def cell(s,loc,width=1):
    return s.t.getMemoryAst(MemoryAccess(loc.evaluate(),width))

def slot(s,ptr,offset=0):
    return ptr+s.bv(offset)

def setmem(s,ptr,value):
    s.mem(ptr.evaluate(),value)

def touch(s,ins):
    # The inherited memory interface uses concrete representatives only after each
    # effective address has been proved to be this symbolic region plus this exact offset.
    for write,items in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
        for mem,_ in items:
            where,n=mem.getAddress(),mem.getSize()
            candidates=[r for r in s.regions if r.witness<=where and where+n<=r.witness+r.size]
            if len(candidates)!=1 or (write and not candidates[0].writable):
                raise ValueError('access outside the owned serializer objects')
            reg=candidates[0]
            s.add('serializer memory address',mem.getLeaAst(),slot(s,reg.pointer,where-reg.witness))

def region(s,label,pos,length,write=True):
    return s.region(label,pos,length,write).pointer

def prefix(image,lower,upper,moves=3):
    """Each class has arbitrary symbolic payload length; all four protected bytes are symbolic."""
    s=Slice(image,ENTRY)
    frame=region(s,'call_frame',0x55000000,0x100)
    caller_sp=slot(s,frame,0xe0)
    desc=caller_sp-s.bv(0x60-8)
    prot=region(s,'protected_input',0x56000000,4,False)
    payload=region(s,'payload_input',0x57000000,16384,False)
    result=region(s,'returned_vec',0x58000000,24)
    arrays=[region(s,'allocation_'+str(i),0x59000000+i*0x1000,32) for i in range(3)]
    s.domain.append(s.a.equal(caller_sp&s.bv(15),s.bv(0)))
    n=s.symbol('payload_length',lower)
    s.domain.extend([s.a.bvule(s.bv(lower),n),s.a.bvule(n,s.bv(upper))])
    protected=[s.symbol('protected_'+str(j),7+j,8) for j in range(4)]
    for i,b in enumerate(protected):setmem(s,slot(s,prot,i),b)
    for reg,val in [('sp',caller_sp),('x0',prot),('x1',s.bv(4)),('x2',payload),('x3',n),('x8',result)]:
        s.reg(getattr(s.r,reg),val)
    capacity=0
    base=s.bv(1)
    grows=0
    while s.word('pc').evaluate() not in (HEAD,RETURN):
        pc=s.word('pc').evaluate()
        if pc==GROW:
            s.add('actual growth target',s.word('pc'),GROW)
            s.add('grow receives original vector',s.word('x0'),desc)
            s.add('grow old capacity',cell(s,desc,8),capacity)
            s.add('grow old pointer',cell(s,slot(s,desc,8),8),base)
            s.add('grow only when full',cell(s,slot(s,desc,16),8),capacity)
            new=arrays[grows] if grows==0 or moves & (1<<(grows-1)) else base
            previous=[cell(s,slot(s,base,j)) for j in range(capacity)]
            for j,b in enumerate(previous):setmem(s,slot(s,new,j),b)
            capacity=8 if not capacity else capacity*2
            lr=s.word('x30')
            s.havoc('successful_growth_'+str(grows))
            s.reg(s.r.pc,lr)
            setmem(s,desc,s.bv(capacity));setmem(s,slot(s,desc,8),new)
            base=new;grows+=1
            continue
        if not ENTRY<=pc<ENTRY+1232 or len(s.steps)>310:raise ValueError(f'wrong serializer path {pc:#x} after {s.steps[-8:]}')
        if pc==0x5212d0:
            # The pinned Triton release computes Z incorrectly for this CCMP-immediate.
            # Decode only this exact encoding. Arm CCMP (immediate) selects NZCV from
            # X1 - 4 when incoming C=0 (LO), and immediate NZCV=0000 otherwise.
            if struct.unpack('<I',s.static(pc,4,5))[0]!=0xfa443820:
                raise ValueError('different conditional compare in native admission')
            left=s.word('x1');difference=left-s.bv(4);take=s.a.equal(s.word('c'),s.bv(0,1))
            bit=lambda pred:s.a.ite(pred,s.bv(1,1),s.bv(0,1))
            result=(s.a.extract(63,63,difference),bit(s.a.equal(difference,s.bv(0))),
                    bit(s.a.bvuge(left,s.bv(4))),
                    s.a.extract(63,63,left & ~difference))
            for name,val in zip(('n','z','c','v'),result):
                s.reg(getattr(s.r,name),s.a.ite(take,val,s.bv(0,1)))
            s.add('conditional compare address',s.word('pc'),pc)
            s.reg(s.r.pc,s.bv(pc+4));s.steps.append(pc)
        else:
            touch(s,s.step(pc,HEADER_REGS))
    # Prove the followed branch predicates from the whole class domain, including n==0.
    s.add('first byte or empty return',s.word('pc'),RETURN if upper==0 else HEAD)
    s.add('original source cursor',s.word('x20'),payload)
    s.add('remaining payload length',s.word('x19'),n)
    s.add('live vector base',cell(s,slot(s,desc,8),8),base)
    s.add('live vector capacity',cell(s,desc,8),capacity)
    first=list(b'\x84\x6aSignature1\x44')+protected+[0x40]
    lo=s.a.extract(7,0,n)
    sizehead=([lo|s.bv(0x40,8)] if upper<24 else [0x58,lo] if upper<256 else [0x59,s.a.extract(15,8,n),lo])
    expected=first+sizehead
    for i,b in enumerate(expected):
        s.add('canonical header octet',cell(s,slot(s,base,i)),b)
    s.add('initialized prefix length',cell(s,slot(s,desc,16),8),len(expected))
    s.add('next append index',s.word('x22'),len(expected))
    if grows!=3 or capacity!=32:raise ValueError('wrong successful growth schedule')
    s.discharged()
    return len(s.claims)

def copy_step(image,grows,moves=True):
    """One arbitrary payload octet, irrespective of capacity or remaining length."""
    s=Slice(image,HEAD)
    stack=region(s,'stack',0x55000000,0x60)
    old=region(s,'old_buffer',0x56000000,16500)
    new=region(s,'new_buffer',0x57000000,16500) if grows and moves else old
    body=region(s,'input',0x58000000,16384,False)
    i=s.symbol('copied_payload_bytes',4);n=s.symbol('payload_length',10);h=s.symbol('header_size',21)
    length=h+i
    capacity=s.symbol('capacity',25 if grows else 32)
    newcap=s.symbol('returned_capacity',64)
    s.domain.extend([s.a.bvule(s.bv(19),h),s.a.bvule(h,s.bv(21)),s.a.bvult(i,n),
                     s.a.bvule(n,s.bv(16384)),s.a.bvule(capacity,s.bv(16500)),
                     s.a.equal(capacity,length) if grows else s.a.bvugt(capacity,length)])
    s.reg(s.r.sp,stack);s.reg(s.r.x19,n-i);s.reg(s.r.x20,body+i);s.reg(s.r.x22,length)
    value=s.symbol('next_original_octet',109,8)
    setmem(s,body+i,value)
    setmem(s,slot(s,stack,8),capacity);setmem(s,slot(s,stack,16),old)
    s.domain.append(s.a.equal(stack&s.bv(15),s.bv(0)))
    loads=[];stores=[]
    def walk(pcs):
        for pc in pcs:
            ins=s.step(pc,{'x0','x8','x19','x20','x22','x23','x30'}|FLAGS)
            loads.extend(ins.getLoadAccess());stores.extend(ins.getStoreAccess())
    walk(range(HEAD,0x521724,4))
    if grows:
        walk([0x521724,0x521728])
        s.add('growth call target',s.word('pc'),GROW)
        s.add('growth takes owned descriptor',s.word('x0'),slot(s,stack,8))
        s.add('growth return site',s.word('x30'),0x52172c)
        s.add('captured original octet before grow',s.a.extract(7,0,s.word('x23')),value)
        s.domain.extend([s.a.bvugt(newcap,length),s.a.bvule(newcap,s.bv(16500))])
        # ABI plus successful allocation, preserving initialized prefix and live length.
        s.havoc('growth');s.reg(s.r.pc,s.bv(0x52172c))
        setmem(s,slot(s,stack,8),newcap);setmem(s,slot(s,stack,16),new)
        walk([0x52172c])
    walk(range(0x5216fc,0x521714,4))
    for accesses,expected in ((loads,[(slot(s,stack,8),8),(body+i,1),(slot(s,stack,16),8)]),
                              (stores,[(new+length,1),(slot(s,stack,24),8)])):
        if len(accesses)!=len(expected):raise ValueError('wrong native memory footprint')
        for (mem,_),(addr,size) in zip(accesses,expected):
            if mem.getSize()!=size:raise ValueError('wrong native memory width')
            s.add('inductive memory address',mem.getLeaAst(),addr)
    s.add('stored source octet',stores[0][1],value)
    s.add('stored new initialized length',stores[1][1],length+s.bv(1))
    s.add('next source',s.word('x20'),body+i+s.bv(1))
    s.add('remaining source',s.word('x19'),n-i-s.bv(1))
    s.add('new Vec append index',s.word('x22'),length+s.bv(1))
    s.add('next or finished',s.word('pc'),s.a.ite(s.a.equal(i+s.bv(1),n),s.bv(RETURN),s.bv(HEAD)))
    s.discharged()
    return len(s.claims)

def grow_capacity(image):
    """The pinned RawVec entry computes capacity and installs the allocator's returned pointer."""
    s=Slice(image,GROW)
    stack=region(s,'grow_frame',0x55000000,0x40)
    desc=region(s,'vector_descriptor',0x56000000,24)
    old=region(s,'live_orig',0x57000000,16500)
    new=s.symbol('returned_allocator_pointer',0x58000000)
    s.domain.append(s.a.distinct(new,s.bv(0)))
    cap=s.symbol('old_capacity',16);n=s.symbol('initialized',16);lr=s.symbol('caller_return',0x521478)
    s.domain.extend([s.a.bvule(cap,s.bv(16500)),s.a.bvule(n,cap)])
    s.reg(s.r.sp,slot(s,stack,0x40));s.reg(s.r.x0,desc);s.reg(s.r.x30,lr)
    for off,val in ((0,cap),(8,old),(16,n)):setmem(s,slot(s,desc,off),val)
    regs={'sp','x0','x1','x2','x3','x8','x9','x19','x20','x29','x30'}|FLAGS
    for pc in range(GROW,0x5709ec,4):touch(s,s.step(pc,regs))
    expected=s.a.ite(s.a.bvugt(cap+cap,s.bv(8)),cap+cap,s.bv(8))
    for name,val in [('pc',0x570a14),('x0',slot(s,stack,8)),('x1',cap),('x2',old),('x3',expected),
                     ('x30',0x5709ec)]:s.add('allocator request '+name,s.word(name),val)
    # The lower allocation helper succeeds and returns its pointer. It preserves live object bytes.
    s.havoc('finish_growth');s.reg(s.r.pc,s.bv(0x5709ec))
    setmem(s,slot(s,stack,8),s.bv(0));setmem(s,slot(s,stack,16),new)
    for pc in range(0x5709ec,0x570a0c,4):touch(s,s.step(pc,regs))
    for off,val in ((0,expected),(8,new),(16,n)):s.add('installed descriptor',cell(s,slot(s,desc,off),8),val)
    s.add('growth returns',s.word('pc'),lr)
    s.discharged();return len(s.claims)

def returned(image):
    s=Slice(image,RETURN)
    frame=region(s,'frame',0x55000000,0x60)
    out=region(s,'result',0x56000000,24)
    buf=region(s,'allocation',0x57000000,16500)
    n=s.symbol('length',4200);cap=s.symbol('capacity',8192);lr=s.symbol('return_pc',0x410000)
    s.reg(s.r.sp,frame);s.reg(s.r.x21,out)
    for off,val in ((8,cap),(16,buf),(24,n),(40,lr)):setmem(s,slot(s,frame,off),val)
    for pc in range(RETURN,0x521614,4):
        touch(s,s.step(pc,{'x8','v0','q0','sp','x19','x20','x21','x22','x23','x24','x29','x30'}))
    for off,val in ((0,cap),(8,buf),(16,n)):s.add('original descriptor output',cell(s,slot(s,out,off),8),val)
    s.add('original return PC',s.word('pc'),lr)
    s.discharged();return len(s.claims)

def obligations(image):
    return {'grow_capacity_and_pointer':grow_capacity(image),'header':{f'{lo}..{hi}/growth_moves_{moves}':prefix(image,lo,hi,moves)
                      for lo,hi in ((0,0),(1,23),(24,255),(256,16384)) for moves in range(4)},
            'one_arbitrary_original_octet':{name:copy_step(image,g,m) for name,g,m in (('spare_capacity',False,False),('in_place_growth',True,False),('moving_growth',True,True))},
            'returned_allocation_pointer_length':returned(image),'serializer_return_through_sha384_into_p384':forwarded(image)}

def forwarded(image):
    """Continue from the real serializer return through the SHA adapter to the P-384 entry."""
    s=Slice(image,RETURN)
    arena=region(s,'caller_and_callee_frames',0x55000000,0x1600)
    stack=slot(s,arena,0x200)
    message=region(s,'canonical_message',0x56000000,32768)
    sig=region(s,'original_signature',0x57000000,96,False)
    key=region(s,'verified_leaf_point',0x58000000,97,False)
    authority=region(s,'authority',0x59000000,40)
    method=s.bv(0x598570)
    key_length=s.symbol('SEC1_point_length',97)
    s.domain.append(s.a.lor([s.a.equal(key_length,s.bv(49)),s.a.equal(key_length,s.bv(97))]))
    capacity=s.symbol('vec_capacity',8192);length=s.symbol('vec_length',4309)
    s.domain.extend([s.a.bvuge(length,s.bv(19)),s.a.bvule(length,s.bv(16405)),
                     s.a.bvuge(capacity,length),s.a.bvule(capacity,s.bv(32768)),
                     s.a.equal(stack&s.bv(15),s.bv(0))])
    digest=[s.symbol(f'original_sha384_result_{i}',(i*7+1)%256,8) for i in range(48)]
    frame=stack-s.bv(96)
    s.reg(s.r.sp,frame);s.reg(s.r.x21,slot(s,stack,0xb80));s.reg(s.r.x28,slot(s,stack,0xf40))
    for off,val in ((8,capacity),(16,message),(24,length),(40,s.bv(0x3830d8))):
        setmem(s,slot(s,frame,off),val)
    for off,val in ((0,key_length),(8,key),(16,sig),(24,s.bv(96)),(40,authority)):
        setmem(s,slot(s,stack,off),val)
    allowed=HEADER_REGS|{'x1','x2','x3','x4','x5','x25','x26','x27','q0','q1','q2','v0','v1','v2','x30'}
    def check_registers(rows):
        for name,val in rows:s.add('call argument '+name,s.word(name),val)
    def resume(tag,addr):
        s.add(tag+' return site',s.word('x30'),addr)
        s.havoc(tag);s.reg(s.r.pc,s.bv(addr))
    def result_word(reg,val):
        s.reg(getattr(s.r,reg),val if not isinstance(val,int) else s.bv(val))
    seen=[]
    while s.word('pc').evaluate()!=0x38f3ec:
        pc=s.word('pc').evaluate()
        if pc==0x38fe28:
            dst=s.word('x8')
            check_registers([('x0',method),('x1',message),('x2',length),('x8',stack-s.bv(192))])
            resume('successful_rust_hash',0x38f834)
            setmem(s,dst,s.bv(0,32));setmem(s,slot(s,dst,72),s.bv(48))
            for j,byte in enumerate(digest):setmem(s,slot(s,dst,8+j),byte)
        elif pc==0x38b0c8:
            check_registers([('x0',message),('x1',capacity),('x2',1)])
            resume('free_message',0x38313c)
        elif pc==0x51f008:
            dst=s.word('x8')
            check_registers([('x0',sig),('x1',96),('x8',slot(s,stack,0xb80))])
            resume('signature_components',0x383168)
            for off,val in ((0,sig),(8,s.bv(48)),(16,slot(s,sig,48)),(24,s.bv(48))):
                setmem(s,slot(s,dst,off),val)
        elif pc==0x51f140:
            idx=seen.count(pc)
            check_registers([('x0',slot(s,sig,48*idx)),('x1',48)])
            resume('range_'+str(idx),[0x383180,0x383190][idx]);result_word('x0',1)
        else:
            if not (RETURN<=pc<=0x521610 or 0x3830d8<=pc<=0x3831a8 or 0x38f7fc<=pc<=0x38f8a0 or pc==0x38fb5c or 0x40c568<=pc<=0x40c570):
                raise ValueError('unexpected branch in positive COSE path')
            touch(s,s.step(pc,allowed));continue
        seen.append(pc)
    if seen!=[0x38fe28,0x38b0c8,0x51f008,0x51f140,0x51f140]:
        raise ValueError('different sequence of ABI summaries')
    check_registers([('x0',slot(s,authority,16)),('x1',key),('x2',key_length),('x3',slot(s,stack,0xf00)),
                     ('x4',sig),('x5',96),('x30',0x3831ac)])
    for i,val in enumerate(digest):
        s.add('exact signed digest byte at P-384 entry',cell(s,slot(s,s.word('x3'),i)),val)
    s.discharged();return len(s.claims)
