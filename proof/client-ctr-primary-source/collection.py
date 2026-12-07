"""Symbolic iteration at the original OpenSSL pool's Linux getrandom retry head."""
from execution import Run, require
from native import cell, put, registers
from bootstrap import SVC, trap

HEAD=0x4f7d60
CASES=("partial", "full", "zero", "interrupt", "zero last", "interrupt last", "other errno")

def run(raw,case):
    require(case in CASES,"unknown collection case")
    x=Run(raw,HEAD,160)
    s=x.s
    pool=x.object("live pool descriptor",0x51002000,64)
    buf=x.object("secure destination",0x51004000,48)
    err=x.object("thread errno",0x51006000,4)
    used=s.symbol("accepted prefix in bytes",17)
    s.domain.append(s.a.bvult(used,s.bv(48)))
    remaining=s.bv(48)-used
    last=case.endswith("last")
    retries=s.symbol("remaining syscall attempts",1 if last else 3)
    if last:
        s.domain.append(retries==1)
    else:
        lower=2 if case in ("zero","interrupt") else 1
        s.domain.extend([s.a.bvuge(retries,s.bv(lower)),s.a.bvule(retries,s.bv(3))])
    for off,v in ((0,buf),(8,used),(24,s.bv(48)),(32,s.bv(12288)),(40,s.bv(48)),(48,used*8),(56,s.bv(384))):
        x.init(pool+off,v)
    for r,v in dict(x19=pool,x20=remaining,x23=0,x24=retries).items():put(s,r,v)
    if case=="partial":
        n=s.symbol("strictly positive short kernel count",3)
        s.domain.extend([s.a.bvult(s.bv(0),n),s.a.bvult(n,remaining)])
    elif case=="full":n=remaining
    else:n=s.bv(0)
    if case.startswith("interrupt"):
        result=s.bv(2**64-4)
    elif case=="other errno":
        error=s.symbol("Linux errno other than EINTR",5)
        s.domain.extend([s.a.bvule(s.bv(1),error),s.a.bvule(error,s.bv(4095)),error!=4])
        result=s.bv(0)-error
    else:result=n
    calls=0
    for step in range(300):
        pc=s.word("pc").evaluate()
        if pc!=HEAD and pc in (0x4f81ac,0x4f7de0):break
        if pc==HEAD and step and not last:break
        if pc==SVC:
            registers(s,x8=278,x0=buf+used,x1=remaining,x2=0)
            # The Linux contract writes exactly its positive result at this slice.
            # No userspace instruction loads/stores the pool's data in this transfer.
            trap(x,result)
            calls+=1
        elif pc==0x560038:
            x.returned(s.word("x30").evaluate(),err)
        else:x.step(pc)
    require(calls==1,"different number of kernel calls in iteration")
    stop=0x4f81ac if case=="full" else 0x4f7de0 if (last or case=="other errno") else HEAD
    registers(s,pc=stop,x19=pool,x20=remaining-n,sp=x.sp)
    if stop==HEAD:registers(s,x24=3 if case=="partial" else retries-1)
    elif case=="full":registers(s,x0=384)
    else:registers(s,x0=0)
    s.add("accepted positive bytes exactly once",cell(s,pool+8,8),used+n)
    s.add("eight accounted bits per returned byte",cell(s,pool+48,8),(used+n)*8)
    s.add("same secure pool data allocation",cell(s,pool,8),buf)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),stop=hex(stop),positive=case in ("full","partial"))
