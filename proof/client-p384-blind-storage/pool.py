"""Check the original preallocated BN_CTX services under a public storage invariant."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'client-p384-field-add'))
import native as words
from machine import Slice,cell,setmem,region

START,GET,END,EXPAND=0x3a2e1c,0x3a2fc4,0x3a2f38,0x3a6838


def complete(image,offset,word):
    # The next one or two descriptors are within the current 16-item block.
    s=Slice(image,START);a=s.a
    ctx=region(s,'context',0x52000000,72)
    block=region(s,'current_pool_block',0x52001000,400)
    slots=region(s,'next_two_frame_indexes',0x52002000,8)
    stack=region(s,'native_frames',0x53000000,128);sp=stack+128
    s.domain.append((sp&15)==0)
    lr=s.symbol('return',0x66000000);s.domain.append(lr!=0)
    u=s.symbol('number_of_reserved_objects',16+offset,32)
    d=s.symbol('active_frames',3,32)
    cap=s.symbol('pool_capacity',48,32)
    frames=s.symbol('allocated_frame_count',32,32)
    s.domain.extend([u!=0,(u&15)==offset,a.bvule(u,s.bv(0xfffffffd,32)),a.bvuge(cap,u+2),
                     d!=0,a.bvule(d,s.bv(0x3ffffffd,32)),a.bvuge(frames,d+2)])
    # slots is exactly &indexes[depth]. Actual whole index-array storage is a
    # caller precondition; only these two tail words can be touched here.
    dp=a.zx(32,d)*4
    s.domain.append(a.bvugt(slots,dp))
    indexes=slots-dp
    for addr,val in ((ctx+8,block),(ctx+24,u),(ctx+28,cap),(ctx+32,indexes),(ctx+40,d),(ctx+44,frames),
                     (ctx+48,u),(ctx+52,s.bv(0,32)),(ctx+56,s.bv(0,32))):
        setmem(s,addr,val)
    descriptors=[block+24*(offset+j) for j in range(2)]
    record=[]
    for j,obj in enumerate(descriptors):
        ptr=s.symbol('old_limb_pointer_'+str(j),0x54000000+j*4096)
        capacity=s.symbol('old_limb_capacity_'+str(j),12 if j==0 else 3,32)
        flag=s.symbol('old_flags_'+str(j),5,32)
        for addr,val in ((obj,ptr),(obj+12,capacity),(obj+20,flag)):
            setmem(s,addr,val)
        record.append((ptr,capacity,flag))
    used=0;marks=[]
    # Earlier descriptors, their limb buffers and caller frame indexes are
    # read-only under these operations. Check even writes not observed later.
    writable=[(stack.evaluate(),stack.evaluate()+128),(slots.evaluate(),slots.evaluate()+8)]
    writable.extend((ctx.evaluate()+i,ctx.evaluate()+i+4) for i in (24,40,48,56))
    for obj in descriptors:
        writable.extend((obj.evaluate()+i,obj.evaluate()+i+4) for i in (8,16,20))
    ordinary_step=s.step
    def guarded_step(pc,regs):
        ins=ordinary_step(pc,regs)
        for mem,_ in ins.getStoreAccess():
            at=mem.getAddress();n=mem.getSize()
            if not any(lo<=at and at+n<=hi for lo,hi in writable):
                raise ValueError('pool service writes outside its resource frame')
        return ins
    s.step=guarded_step
    old=words.preserved(s)
    for op in word:
        pc={'S':START,'G':GET,'E':END}[op]
        words.put(s,'pc',pc);words.put(s,'x0',ctx);words.put(s,'sp',sp);words.put(s,'x30',lr)
        words.until(s,lr);words.registers(s,sp=sp,**old)
        if op=='S':
            s.add('frame saves original use count',cell(s,slots+len(marks)*4,4),u+used)
            marks.append(used)
        elif op=='G':
            obj=descriptors[used];ptr,capacity,flag=record[used]
            words.registers(s,x0=obj)
            for addr,n,val in ((obj,8,ptr),(obj+8,4,0),(obj+12,4,capacity),(obj+16,4,0),
                               (obj+20,4,flag&s.bv(0xfffffffb,32))):
                s.add('actual retained BIGNUM supplied',cell(s,addr,n),val)
            used+=1
        elif op=='E':used=marks.pop()
        for addr,n,val in ((ctx+8,8,block),(ctx+24,4,u+used),(ctx+28,4,cap),(ctx+32,8,indexes),
                           (ctx+40,4,d+len(marks)),(ctx+44,4,frames),(ctx+48,4,u+used),
                           (ctx+52,4,0),(ctx+56,4,0)):
            s.add('live pool/accounting invariant',cell(s,addr,n),val)
        for j,obj in enumerate(descriptors):
            s.add('preserved scratch pointer',cell(s,obj,8),record[j][0])
            s.add('preserved scratch capacity',cell(s,obj+12,4),record[j][1])
        if used>2 or len(marks)>2:raise ValueError('bad schedule')
    if used or marks:raise ValueError('unbalanced requests')
    # These successful paths visit no out-of-function helper except BN_zero_ex.
    allowed=[(START,START+284),(GET,GET+776),(END,END+140),(0x3a76ec,0x3a76f8)]
    if not all(any(lo<=pc<hi for lo,hi in allowed) for pc in s.steps):raise ValueError('service called a provider')
    s.discharged()
    return len(s.claims)


def capacity(image):
    s=Slice(image,EXPAND);obj=region(s,'descriptor',0x52000000,24,False)
    want=s.symbol('requested_words',6,32);cap=s.symbol('real_capacity',12,32)
    s.domain.extend([s.a.bvule(want,cap),s.a.bvule(cap,s.bv(0x7fffffff,32))])
    setmem(s,obj+12,cap);lr=s.symbol('return',0x66000000)
    saved=words.preserved(s);sp=s.word('sp')
    words.put(s,'x0',obj);words.put(s,'x1',s.a.zx(32,want));words.put(s,'x30',lr)
    words.until(s,lr);words.registers(s,x0=obj,sp=sp,**saved)
    if s.steps!=[EXPAND,EXPAND+4,EXPAND+8,EXPAND+16]:raise ValueError('expansion left sufficient-capacity branch')
    s.discharged();return len(s.claims)


def check(elf):
    image=elf.read_bytes()
    services={w:{str(j):complete(image,j,w) for j in range(1,15)} for w in ('SGE','SGSEE','SGSGEE')}
    expansion=capacity(image)
    # These controls affect only counterfactual instructions in the local proof image.
    def alter(pc,original,replacement):
        s=Slice(image,pc)
        if int.from_bytes(s.static(pc,4,5),'little')!=original:raise ValueError('unexpected original instruction')
        base,_,off,_,_=next(r for r in s.segments if r[0]<=pc<r[0]+r[3] and r[-1]==5)
        where=off+pc-base;x=bytearray(image);x[where:where+4]=replacement.to_bytes(4,'little');return bytes(x)
    from request_execution import Counterexample
    name,pc,old,new=('do-not-increment-used',0x3a32b0,0x11000529,0x11000129)
    try:complete(alter(pc,old,new),2,'SGE')
    except Counterexample:pass
    else:raise ValueError('pool accounting control was accepted')
    return {'no_growth_word_capacity_claims_per_solver':expansion,
            'pool_claims_per_solver':sum(sum(v.values()) for v in services.values()),
            'nonallocating_pool_service_classes':services,'negative':name}


if __name__=='__main__':
    import json
    print(json.dumps(check(Path(sys.argv[1])),sort_keys=True))
