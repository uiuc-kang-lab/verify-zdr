"""One original nested reseed, from the ready child through its parent's seed reply."""
from execution import ERR_NEW, ERR_DEBUG, ERR_SET, Run, require
from native import cell, put, registers
from guard import ALGORITHM, CLOCK, GENERATE, PARENT_COUNT, PROVIDER_RUNNING, RESEED

ALGO_RESEED=0x4f1ecc
UPDATE=0x4f240c
ENTROPY=0x4efd84
CLEANUP=0x4eff14
GET_SEED=0x4ef3e0
CLEAR_SEED=0x4ef7ec
GET_STRENGTH=0x4f0768
SEC_ALLOC=0x429ddc
SEC_CLEAR_FREE=0x429de8
LOCK,UNLOCK=0x4ef3d4,0x4ef3dc
MOD32=1<<32
CASES=("success","parent allocation failure","parent generate failure","strength lookup failure",
       "insufficient parent strength","child update failure","stopped provider")


def constructor(image):
    x=Run(image,0x4f0b2c,128);s=x.s
    obj=x.object("allocated_provider_DRBG",0x51002000,288)
    for _ in range(80):
        pc=s.word("pc").evaluate()
        if pc==0x4f05a0:break
        if pc==PROVIDER_RUNNING:x.returned(0x4f0570,1)
        elif pc==0x429784:
            registers(s,x0=288);x.returned(0x4f0588,obj)
        else:x.step(pc)
    registers(s,pc=0x4f05a0,x20=obj)
    s.add("constructor reseed slot",cell(s,obj+0x20,8),ALGO_RESEED)
    s.add("constructor paired generate slot",cell(s,obj+0x28,8),ALGORITHM)
    s.discharged()
    return {"at":"0x4f0598","offset":32,"reseed":hex(ALGO_RESEED),"generate":hex(ALGORITHM),
            "instructions":len(s.steps),"claims":len(s.claims)}


def nested(image,case):
    x=Run(image,RESEED,400);s=x.s;a=s.a
    child=x.object("ready_AES256_child",0x51002000,256)
    parent=x.object("parent_generator",0x51004000,256)
    ctr=x.object("child_CTR_state",0x51006000,128)
    seed=x.object("allocated_seed_buffer",0x51008000,32,live=False)
    last_time=s.symbol("old_reseed_time",1000)
    now=s.symbol("new_reseed_time",1200)
    old_epoch=s.symbol("old_epoch",0xfffffff0,32)
    staged=s.symbol("prior_staged",123,32)
    new_parent=s.symbol("new_parent_epoch",442,32)
    old_parent=s.symbol("prior_parent_epoch",441,32)
    count=s.symbol("old_generate_count",900,32)
    maximum=s.symbol("maximum_entropy_length",65536)
    s.domain.append(a.bvuge(maximum,s.bv(32)))
    strength=s.symbol("parent_strength",128 if case=="insufficient parent strength" else 256,32)
    s.domain.append(a.bvult(strength,s.bv(256,32)) if case=="insufficient parent strength" else a.bvuge(strength,s.bv(256,32)))
    raw=s.symbol("original_parent_seed_bytes",0xfeaddc,256)
    v=s.symbol("child_counter_before_reseed",0x73612affff,128)
    next_epoch=a.ite(old_epoch==0,s.bv(0,32),a.ite(old_epoch==MOD32-1,s.bv(1,32),old_epoch+1))
    for j in range(16):
        x.init(ctr+0x54+j,a.extract(127-8*j,120-8*j,v))
    for off,val in ((0x20,s.bv(ALGO_RESEED)),(0x30,parent),(0x40,s.bv(LOCK)),(0x48,s.bv(UNLOCK)),
                    (0x60,s.bv(GET_SEED)),(0x68,s.bv(CLEAR_SEED)),(0x78,s.bv(256,32)),(0x88,s.bv(32)),
                    (0x90,maximum),(0xb8,count),(0xc0,last_time),(0xd0,old_epoch),(0xd4,staged),
                    (0xd8,old_parent),(0xe8,s.bv(1,32)),(0xf0,ctr)):
        x.init(child+off,val)
    x.init(parent+0x78,strength)
    for reg,val in dict(x0=child,x1=0,x2=0,x3=0,x4=0,x5=0).items():put(s,reg,val)
    # Check the registration from which one constructed live parent may obtain
    # these callback addresses, independently of the reached archive fixtures.
    dispatch=s.static(0x5e68f8,272,6)
    entries={int.from_bytes(dispatch[i:i+4],"little"):int.from_bytes(dispatch[i+8:i+16],"little")
             for i in range(0,len(dispatch),16)}
    require([entries[i] for i in (9,10,18,19)]==[LOCK,UNLOCK,GET_SEED,CLEAR_SEED],"different parent CTR seed registration")
    success=case=="success";issued=case in ("success","child update failure")
    parent_generated=issued or case=="parent generate failure"
    start_slot=x.sp-80+8
    calls=[]
    for _ in range(650):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==PROVIDER_RUNNING:
            x.returned(0x4f00ac,int(case!="stopped provider"))
        elif pc==GET_STRENGTH:
            registers(s,x0=child,x1=x.sp-160+4)
            x.init(x.sp-160+4,strength)
            calls.append("parent strength");x.returned(0x4efdd0,int(case!="strength lookup failure"))
        elif pc==GET_SEED:
            registers(s,x0=parent,x1=start_slot,x2=256,x3=32,x4=maximum,x5=0,x6=x.sp-160+8,x7=8)
            s.add("child pointer at seed dispatch",cell(s,x.sp-160+8,8),child)
            x.step(pc)
        elif pc==SEC_ALLOC:
            registers(s,x0=32)
            if case!="parent allocation failure":x.live.add("allocated_seed_buffer")
            calls.append("allocate 32");x.returned(0x4ef438,0 if case=="parent allocation failure" else seed)
        elif pc==GENERATE:
            registers(s,x0=parent,x1=seed,x2=32,x3=a.zx(32,strength),x4=0,x5=x.sp-224+24,x6=8)
            s.add("parent generation additional input is its own address",cell(s,x.sp-224+24,8),parent)
            if case!="parent generate failure":x.init(seed,raw)
            calls.append("parent generate 32");x.returned(0x4ef460,int(case!="parent generate failure"))
        elif pc==UPDATE:
            registers(s,x0=child,x1=seed,x2=32,x3=0,x4=0,x5=0,x6=0)
            s.add("same original parent bytes at child CTR update",cell(s,seed,32),raw)
            current=a.concat([cell(s,ctr+0x54+j,1) for j in range(16)])
            s.add("child CTR pre-update increment modulo 128 bits",current,v+1)
            s.add("no success before child algorithm",cell(s,child+0xe8,4),2)
            calls.append("child update 32");x.returned(0x4f0348,int(success))
        elif pc==CLOCK:
            registers(s,x0=0);calls.append("set reseed time");x.returned(0x4f0360,now)
        elif pc==PARENT_COUNT:
            registers(s,x0=child);calls.append("record parent epoch");x.returned(0x4f037c,a.zx(32,new_parent))
        elif pc==CLEAR_SEED:
            registers(s,x0=parent,x1=seed if issued else 0,x2=32 if issued else 0)
            calls.append("child releases seed");x.step(pc)
        elif pc==SEC_CLEAR_FREE:
            at=s.word("x30").evaluate()
            registers(s,x0=seed if at==0x4ef488 or issued else 0,x1=32 if at==0x4ef488 or issued else 0)
            if at==0x4ef488 or issued:
                require("allocated_seed_buffer" in x.live,"released entropy allocation twice")
                x.live.remove("allocated_seed_buffer")
            calls.append("secure cleanup" if at!=0x4ef488 else "parent failure cleanup")
            x.returned(at)
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
            at=s.word("x30").evaluate()
            if pc==ERR_SET:
                reasons={0x4ef4b0:191,0x4f02c4:189,0x4efe54:194}
                require(at in reasons,"unexpected seed error");registers(s,x0=57,x1=reasons[at],x2=0)
            x.returned(at)
        else:x.step(pc)
    registers(s,pc=x.lr,x0=int(success),sp=x.sp,**x.saved)
    s.add("final child state",cell(s,child+0xe8,4),1 if success or case=="stopped provider" else 2)
    s.add("final generation count",cell(s,child+0xb8,4),1 if success else count)
    s.add("final child epoch",cell(s,child+0xd0,4),next_epoch if success else old_epoch)
    s.add("staged epoch including wrap and zero",cell(s,child+0xd4,4),staged if case=="stopped provider" else next_epoch)
    s.add("stored reseed timestamp",cell(s,child+0xc0,8),now if success else last_time)
    s.add("stored parent epoch",cell(s,child+0xd8,4),new_parent if success else old_parent)
    expected=[]
    if case!="stopped provider":
        expected+=["parent strength"]
        if case not in ("strength lookup failure","insufficient parent strength"):expected+=["allocate 32"]
        if parent_generated:expected+=["parent generate 32"]
        if case=="parent generate failure":expected+=["parent failure cleanup"]
        if issued:expected+=["child update 32"]
        if success:expected+=["set reseed time","record parent epoch"]
        expected+=["child releases seed","secure cleanup"]
    require(calls==expected,"unexpected nested entropy transaction "+str(calls))
    require("allocated_seed_buffer" not in x.live,"unreleased entropy storage")
    s.discharged()
    return {"status":int(success),"calls":calls,"instructions":len(s.steps),"claims":len(s.claims)}
