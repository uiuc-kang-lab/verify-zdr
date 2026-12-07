"""Check real release, reborrowing and storage retention for four consecutive slots."""
from execution import Run, require
from native import cell, put, registers


def same_slots(image,residue):
    # A positive baseline use is arbitrary modulo 16. The batch has already
    # reached its fourth subsequent record and third frame. Its current
    # frame has two live borrows outside the square's nested arithmetic.
    x=Run(image,0x3a2f38,144)
    s=x.s;a=s.a
    ctx=x.object("context",0x51002000,72)
    first=x.object("block_containing_last_parent_record",0x51003000,400)
    base_slot=(residue-1)%16+1
    second=x.object("following_block",0x51004000,400) if base_slot+3>=16 else None
    below=x.object("frame_index_tail",0x51005000,12)
    used=s.symbol("baseline_used",16+residue,32)
    depth=s.symbol("baseline_frame_depth",3,32)
    capacity=s.symbol("installed_pool_capacity",48,32)
    frame_cap=s.symbol("installed_index_capacity",32,32)
    s.domain.extend([used!=0,(used&15)==residue,a.bvule(used,s.bv(0xfffffffb,32)),
                     a.bvule(depth,s.bv(0x3ffffffc,32)),a.bvuge(capacity,used+4),
                     a.bvuge(frame_cap,depth+3),a.bvugt(below,a.zx(32,depth)*4)])
    indices=below-a.zx(32,depth)*4
    if second is not None:
        x.init(first+392,second);x.init(second+384,first)
    def obj(offset):
        i=base_slot+offset
        block=first if i<16 else second
        return block,block+24*(i%16)
    # Monitor every concrete store, including the discarded BN_CTX marks.
    x.init(below,used)
    for off,val in ((8,obj(1)[0]),(24,used+2),(28,capacity),(32,indices),(40,depth+1),
                    (44,frame_cap),(48,used+2),(52,s.bv(0,32)),(56,s.bv(0,32))):
        x.init(ctx+off,val)
    caps=[];backings=[]
    for i,n in enumerate((6,6,12,0)):
        p=obj(i)[1]
        cap=s.symbol(f"retained_words_{i}",n if n else 2,32)
        s.domain.extend([a.bvuge(cap,s.bv(n,32)),a.bvule(cap,s.bv(0x7fffffff,32))])
        base=s.symbol(f"owned_limb_address_{i}",0x51200000+i*0x1000)
        caps.append(cap);backings.append(base)
        x.init(p,base);x.init(p+8,s.bv(0,32));x.init(p+12,cap)
        x.init(p+16,s.bv(0,32));x.init(p+20,s.symbol(f"record_flags_{i}",0,32))
    marks=[0];live=2;gets=[]
    # Batch ends. The blinder reserves its two records. Its maximal short
    # square schedule then takes the product and square scratch and releases
    # all frames. Shorter schedules and the six-call composition are checked
    # in the parent resource article.
    for event in "ESGGSGSGEEE":
        target={"S":0x3a2e1c,"G":0x3a2fc4,"E":0x3a2f38}[event]
        put(s,"pc",target);put(s,"x0",ctx);put(s,"sp",x.sp);put(s,"x30",x.lr)
        for _ in range(180):
            pc=s.word("pc").evaluate()
            if pc==x.lr.evaluate():break
            require(any(lo<=pc<hi for lo,hi in ((0x3a2e1c,0x3a2fc4+776),(0x3a76ec,0x3a76f8))),
                    "unexpected allocation or external service")
            x.step(pc)
        registers(s,pc=x.lr,sp=x.sp,**x.saved)
        if event=="S":
            s.add("stored new mark",cell(s,below+4*len(marks),4),used+live)
            marks.append(live)
        elif event=="G":
            registers(s,x0=obj(live)[1])
            gets.append(live);live+=1
        else:live=marks.pop()
        cursor=first if not live else obj(live-1)[0]
        for off,n,want in ((8,8,cursor),(24,4,used+live),(28,4,capacity),(32,8,indices),
                           (40,4,depth+len(marks)),(44,4,frame_cap),(48,4,used+live),(52,4,0),(56,4,0)):
            s.add("context structural invariant",cell(s,ctx+off,n),want)
        for i in range(4):
            p=obj(i)[1]
            s.add("retained limb capacity",cell(s,p+12,4),caps[i])
            s.add("retained backing address",cell(s,p,8),backings[i])
    require(not marks and not live and gets==[0,1,2,3],"unbalanced record schedule")
    s.discharged()
    return dict(steps=len(s.steps),claims=len(s.claims),reborrowed_relative_slots=gets)


def canonical_unit_width(image,prime):
    # The reverse field product in tmp_Z has the six raw canonical result
    # words proved by the modular arithmetic. Follow actual normalization,
    # then the BN_copy suffix on successful return from copying those limbs.
    x=Run(image,0x3a728c,64);s=x.s
    number=x.object("reverse_coordinate_product",0x51002000,24)
    limbs=x.object("six_raw_canonical_words",0x51003000,48,False)
    z=x.object("generator_Z",0x51004000,24)
    value=2**384%prime
    x.init(number,limbs);x.init(number+8,s.bv(6,32));x.init(number+16,s.bv(0,32))
    for j in range(6):x.init(limbs+8*j,s.bv((value>>(64*j))%(2**64)))
    put(s,"x0",number)
    for _ in range(50):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,**x.saved)
    s.add("normalized encoded one is three limbs",cell(s,number+8,4),3)
    put(s,"pc",0x3a680c);put(s,"x20",number);put(s,"x19",z);put(s,"sp",x.sp-48)
    for off,n in ((0,29),(8,30),(16,21),(32,20),(40,19)):
        x.init(x.sp-48+off,x.lr if n==30 else x.saved["x"+str(n)])
    for _ in range(20):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=z,**x.saved)
    s.add("stored reciprocal Z has three physical words",cell(s,z+8,4),3)
    s.add("copied reciprocal Z remains nonnegative",cell(s,z+16,4),0)
    s.discharged()
    return dict(normalize="0x3a728c",copy_after_successful_memcpy="0x3a680c",
                top=3,steps=len(s.steps),claims=len(s.claims))
