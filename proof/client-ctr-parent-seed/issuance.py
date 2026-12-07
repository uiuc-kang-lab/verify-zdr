"""Original parent get_seed and common generate, through publication or cleanup."""
from execution import Run,require,ERR_NEW,ERR_DEBUG,ERR_SET
from native import put,registers,cell
from guard import conditional_clock_cmp
from instance import write,read

ENTRY=0x4ef3e0
CASES=("returned","algorithm failure","allocation failure","lock failure","reseed then returned","reseed failure")


def run(raw,case,locked=True):
    require(case in CASES and (locked or case!="lock failure"),"unknown parent get_seed route")
    x=Run(raw,ENTRY,416);s=x.s;a=s.a
    par=x.object("ready CT parent",0x51002000,288);gp=x.object("parent registered ancestor",0x51004000,256)
    slot=x.object("caller output pointer",0x51006000,8);seed=x.object("secure 48-byte allocation",0x51008000,48,live=False)
    mutex=x.object("optional mutex",0x5100a000,16) if locked else s.bv(0)
    s.domain.append((seed&15)==0)
    child_input=x.object("caller supplied child pointer",0x5100c000,8,False)
    # An unpublished slot may already contain unrelated bits.
    before=s.symbol("old caller output pointer bits",0xa123);x.init(slot,before)
    payload=s.symbol("complete or partial parent-produced octets",0x4411cc,384)
    pid=s.symbol("same process id",234,32);count=s.symbol("current requests",12,32)
    limit=s.symbol("positive parent request interval",100,32)
    old_time=s.symbol("recorded generation time",700);now=s.symbol("current time",730);period=s.symbol("clock period",1000)
    epoch=s.symbol("last upstream epoch",6,32);current=s.symbol("current upstream epoch",7 if case.startswith("reseed") else 6,32)
    s.domain.extend([a.bvult(count,limit),a.bvsgt(period,s.bv(0)),a.bvsge(now,old_time),a.bvslt(now-old_time,period),
                     epoch!=current if case.startswith("reseed") else epoch==current])
    for off,val in ((0,mutex),(40,s.bv(0x4f1fa8)),(48,gp),(112,pid),(120,s.bv(256,32)),(128,s.bv(65536)),
                    (176,s.bv((1<<31)-1)),(184,count),(188,limit),(192,old_time),(200,period),(216,epoch),(232,s.bv(1,32))):
        x.init(par+off,val)
    x.actual_default(0x607dc8,0x429b48)
    for r,t in dict(x0=par,x1=slot,x2=384,x3=48,x4=2*((1<<31)-1),x5=0,x6=child_input,x7=8).items():put(s,r,t)
    success=case in ("returned","reseed then returned")
    generated=success or case=="algorithm failure"
    calls=[]
    for _ in range(470):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x429ddc:
            registers(s,x0=48);calls.append("allocate 48")
            if case!="allocation failure":
                x.live.add("secure 48-byte allocation");write(x,seed,s.symbol("old malloc bytes",0x3344,384),48)
            x.returned(0x4ef438,0 if case=="allocation failure" else seed)
        elif pc==0x4ef4cc:
            registers(s,x0=par,x1=seed,x2=48,x3=256,x4=0,x5=x.sp-40,x6=8)
            s.add("parent address in its caller frame",cell(s,x.sp-40,8),par);x.step(pc)
        elif pc==0x434390:
            x.returned(0x4ef514,a.zx(32,pid))
        elif pc==0x57027c:
            registers(s,x0=0);x.returned(0x4ef528,now)
        elif pc==0x43423c:
            registers(s,x0=mutex);calls.append("lock");x.returned(0x4ef548,int(case!="lock failure"))
        elif pc==0x4ef6d0:conditional_clock_cmp(s)
        elif pc==0x4f0384:
            registers(s,x0=par);calls.append("upstream epoch");x.returned(0x4ef6e8,a.zx(32,current))
        elif pc==0x4f0074:
            registers(s,x0=par,x1=0,x2=0,x3=0,x4=x.sp-40,x5=8);calls.append("reseed with address")
            s.add("same parent at intermediary reseed",cell(s,x.sp-40,8),par)
            if case=="reseed then returned":x.init(par+184,s.bv(1,32))
            x.returned(0x4ef718,int(case=="reseed then returned"))
        elif pc==0x4f1fa8:
            due=case=="reseed then returned"
            registers(s,x0=par,x1=seed,x2=48,x3=0 if due else x.sp-40,x4=0 if due else 8)
            if not due:s.add("same parent enters algorithm's original additional input",cell(s,x.sp-40,8),par)
            calls.append("algorithm 48");write(x,seed,payload,48);x.returned(0x4ef740,int(success))
        elif pc==0x434258:
            registers(s,x0=mutex);calls.append("unlock");x.returned(0x4ef7cc)
        elif pc==0x560a74:
            registers(s,x0=seed);s.add("all 48 provisional seed bytes cleared before returning to allocator",read(x,seed,48),0)
            calls.append("free 48");x.live.remove("secure 48-byte allocation");x.returned(0x4ef488)
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):x.returned(s.word("x30").evaluate())
        else:x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=48 if success else 0,**x.saved)
    s.add("publish buffer only after all required native returns",cell(s,slot,8),seed if success else before)
    plan=["allocate 48"]
    if case!="allocation failure":
        if locked:plan.append("lock")
        if case!="lock failure":
            plan.append("upstream epoch")
            if case.startswith("reseed"):plan.append("reseed with address")
            if generated:plan.append("algorithm 48")
            if locked:plan.append("unlock")
        if not success:plan.append("free 48")
    require(calls==plan,"parent get_seed call order")
    if success:
        s.add("published original parent payload",read(x,seed,48),payload)
        s.add("parent generation count",cell(s,par+184,4),2 if case=="reseed then returned" else count+1)
    if case=="algorithm failure":s.add("parent marked error",cell(s,par+232,4),2)
    require(("secure 48-byte allocation" in x.live)==success,"provisional seed lifetime")
    s.discharged()
    return dict(calls=calls,claims=len(s.claims),instructions=len(s.steps),issued_bytes=48 if success else 0)
