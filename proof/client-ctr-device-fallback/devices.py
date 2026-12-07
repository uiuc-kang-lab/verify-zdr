"""Native four-slot dispatch, descriptor metadata and read/accounting loops."""
from execution import Run, require
from native import registers, put, cell
from gates import TABLE,FDS,path_table,interior

READ=0x4f8078
CASES=("partial","full","zero again","interrupt again","zero depleted","interrupt depleted","other errno")

def step(raw,case):
    x=Run(raw,READ,192);s=x.s
    pool=x.object("live seed pool",0x51002000,64)
    buf=x.object("secure destination",0x51004000,48)
    err=x.object("thread errno",0x51006000,4)
    filled=s.symbol("bytes from earlier successful OS calls",11)
    s.domain.append(s.a.bvult(filled,s.bv(48)))
    remaining=s.bv(48)-filled
    fd=s.symbol("selected read descriptor",17,32)
    s.domain.append(s.a.bvsge(fd,s.bv(0,32)))
    retry=s.symbol("extra opportunities after current call",0 if "depleted" in case else 2)
    s.domain.append(s.a.bvule(retry,s.bv(2)))
    if "depleted" in case:s.domain.append(retry==0)
    elif "again" in case:s.domain.append(retry!=0)
    for off,v in ((0,buf),(8,filled),(24,s.bv(48)),(32,s.bv(12288)),(40,s.bv(48)),
                  (48,filled*8),(56,s.bv(384))):x.init(pool+off,v)
    for r,v in {"x19":pool,"x20":remaining,"x21":s.a.zx(32,fd),"x28":retry}.items():put(s,r,v)
    n=remaining if case=="full" else s.bv(0)
    if case=="partial":
        n=s.symbol("positive short input",7)
        s.domain.extend([s.a.bvugt(n,s.bv(0)),s.a.bvult(n,remaining)])
    if case=="other errno":
        eno=s.symbol("non-EINTR errno",5)
        s.domain.extend([s.a.bvule(s.bv(1),eno),s.a.bvule(eno,s.bv(4095)),eno!=4])
        rval=s.bv(0)-eno
    elif case.startswith("interrupt"):rval=s.bv(2**64-4)
    else:rval=n
    calls=0
    for j in range(150):
        pc=s.word("pc").evaluate()
        if j and pc in (READ,0x4f80e4,0x4f80f0):break
        if pc==0x56d33c:
            registers(s,x0=63,x1=s.a.zx(32,fd),x2=buf+filled,x3=remaining)
            calls+=1;x.returned(0x570478,rval)
        elif pc==0x560038:x.returned(s.word("x30").evaluate(),err)
        else:x.step(pc)
    require(calls==1,"wrong selected kernel read count")
    stop=READ if case=="partial" or "again" in case else 0x4f80e4 if case in ("full","zero depleted") else 0x4f80f0
    registers(s,pc=stop,x19=pool,x20=remaining-n,sp=x.sp)
    if stop==READ:registers(s,x28=2 if case=="partial" else retry-1)
    s.add("updated pool byte count",cell(s,pool+8,8),filled+n)
    s.add("updated pool bit count",cell(s,pool+48,8),(filled+n)*8)
    s.add("preserve pool allocation",cell(s,pool,8),buf)
    s.discharged()
    return dict(stop=hex(stop),claims=len(s.claims),instructions=len(s.steps))

COMPARE=("dev","ino","mode","rdev")
CACHE_OFFSETS=(8,16,24,32)
STAT_OFFSETS=(0,8,16,32)
WIDTHS=(8,8,4,8)

def select(raw,i,case):
    x,sp=interior(raw,0x4f7fbc);s=x.s
    path=path_table(s)[i];slot=FDS+40*i
    fd=s.symbol("previous descriptor",14,32);new=s.symbol("returned descriptor",18,32)
    s.domain.extend([s.a.bvsge(fd,s.bv(0,32)),s.a.bvsge(new,s.bv(0,32))])
    missing=case.startswith("new ")
    x.global_at(slot,4,s.bv(0xffffffff,32) if missing else fd,True)
    observed=[];fresh=[]
    mismatch=COMPARE.index(case) if case in COMPARE else 4 if case=="match" else -1
    for j,(n,co,so) in enumerate(zip(WIDTHS,CACHE_OFFSETS,STAT_OFFSETS)):
        old=s.symbol("cached "+COMPARE[j],11+j,n*8)
        delta=512 if j==2 else 1
        v=s.symbol("current "+COMPARE[j],(11+j)^delta if case==COMPARE[j] else 11+j,n*8)
        observed.append(v)
        fresh.append(s.symbol("newly opened "+COMPARE[j],21+j,n*8))
        x.global_at(slot+co,n,old,True)
        if j==2:
            cmp=s.a.bvuge(old^v,s.bv(512,32))
        else:cmp=old!=v
        if j==mismatch:s.domain.append(cmp)
        elif j<mismatch:s.domain.append(s.a.lnot(cmp))
    # The new stat path uses one adjacent 16-byte vector store for dev and ino.
    x.globals[slot+8,16]=True
    raw_offset=s.static(TABLE+4*i,4,4)
    x.global_at(TABLE+4*i,4,s.bv(int.from_bytes(raw_offset,"little"),32))
    remaining=s.symbol("unfilled seed prefix complement",19)
    s.domain.extend([s.a.bvule(s.bv(1),remaining),s.a.bvule(remaining,s.bv(48))])
    for r,v in {"x20":remaining,"x24":i,"x25":FDS,"x26":TABLE,"x27":40}.items():put(s,r,v)
    opening=False;calls=[]
    for _ in range(100):
        pc=s.word("pc").evaluate()
        if pc in (0x4f8074,0x4f8170):break
        if pc==0x5676c4:
            at=sp+8 if not opening else sp+400
            registers(s,x0=s.a.zx(32,new if opening else fd),x1=at)
            calls.append("stat new" if opening else "stat cached")
            for so,v in zip(STAT_OFFSETS,fresh if opening else observed):x.init(at+so,v)
            x.returned(0x4f8044 if opening else 0x4f7fd4,0xffffffffffffffff if case==("new stat failure" if opening else "old stat failure") else 0)
        elif pc==0x56046c:
            registers(s,x0=path,x1=0);calls.append("open named path")
            opening=True;x.returned(0x4f8030,s.a.zx(32,new) if case!="new open failure" else 0xffffffffffffffff)
        elif pc==0x5702b0:
            registers(s,x0=s.a.zx(32,new));calls.append("close new descriptor");x.returned(0x4f818c,0)
        elif pc==0x4f8194:
            x.step(pc)
            break
        else:x.step(pc)
    nope=case in ("new open failure","new stat failure")
    registers(s,pc=(0x4f8174 if case=="new stat failure" else 0x4f8170) if nope else 0x4f8074)
    if nope:s.add("no cached descriptor survives refusal",cell(s,s.bv(slot),4),s.bv(0xffffffff,32))
    else:registers(s,x21=s.a.zx(32,new if opening else fd))
    if opening and not nope:
        for v,off,width in zip(fresh,CACHE_OFFSETS,WIDTHS):s.add("new stat tuple retained",cell(s,s.bv(slot+off),width),v)
    require(("open named path" in calls)==(case!="match"),"wrong descriptor admission")
    s.discharged()
    return dict(path=hex(path),slot=i,events=calls,claims=len(s.claims),instructions=len(s.steps))

def next_device(raw,i,complete):
    x=Run(raw,0x4f8170,16);s=x.s
    left=s.symbol("remaining uncredited bytes",0 if complete else 7)
    s.domain.append(left==0 if complete else s.a.bvugt(left,s.bv(0)))
    put(s,"x20",left);put(s,"x24",i)
    for _ in range(6):
        pc=s.word("pc").evaluate()
        if pc in (0x4f8198,0x4f7fbc):break
        x.step(pc)
    registers(s,pc=0x4f7fbc if not complete and i<3 else 0x4f8198,x24=i if complete else i+1)
    s.discharged()
    return dict(claims=len(s.claims),instructions=len(s.steps))

def pool_cut(raw,entry,full):
    """Check both availability returns and entry to the table for every partial pool size."""
    x=Run(raw,entry,192);s=x.s
    pool=x.object("acquisition pool",0x51002000,64)
    buf=x.object("seed allocation",0x51004000,48)
    filled=s.symbol("occupied seed bytes",48 if full else 11)
    s.domain.append(filled==48 if full else s.a.bvult(filled,s.bv(48)))
    for off,val in ((0,buf),(8,filled),(24,s.bv(48)),(32,s.bv(12288)),(40,s.bv(48)),
                    (48,filled*8),(56,s.bv(384))):
        x.init(pool+off,val)
    put(s,"x19",pool)
    stop=0x4f81ac if entry!=0x4f7f90 or full else 0x4f7fbc
    for _ in range(160):
        pc=s.word("pc").evaluate()
        if pc==stop:break
        x.step(pc)
    registers(s,pc=stop,x19=pool,sp=x.sp)
    if stop==0x4f7fbc:
        registers(s,x20=s.bv(48)-filled,x24=0,x25=FDS,x26=TABLE,x27=40)
    else:registers(s,x0=384 if full else 0)
    s.add("same pool size after availability",cell(s,pool+8,8),filled)
    s.add("same pool credit after availability",cell(s,pool+48,8),filled*8)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),stop=hex(stop))
