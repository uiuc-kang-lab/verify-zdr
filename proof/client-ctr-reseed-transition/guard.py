"""Execute every ready private-generator guard branch on the pinned ARM64 image."""
from itertools import product
from execution import Run, require
from native import cell, put, registers

GENERATE = 0x4ef4cc
RESEED = 0x4f0074
ALGORITHM = 0x4f1fa8
FORK_ID = 0x434390
PARENT_COUNT = 0x4f0384
CLOCK = 0x57027c
PROVIDER_RUNNING = 0x46ea48
WRITE_LOCK = 0x43423c
UNLOCK = 0x434258


def conditional_clock_cmp(s):
    # ARM CCMP X25,X8,#8,LT. For the register form, a successful
    # condition uses SubtractWithCarry; otherwise the immediate is NZCV.
    pc=0x4ef6d0
    require(s.static(pc,4,5)==bytes.fromhex("28b348fa"),"different conditional clock compare")
    a=s.a;left=s.word("x25");right=s.word("x8");result=left-right
    taken=s.word("n")!=s.word("v")
    negative=a.extract(63,63,result);left_sign=a.extract(63,63,left);right_sign=a.extract(63,63,right)
    overflow=(left_sign^right_sign)&(negative^left_sign)
    flags={"n":negative,"z":a.ite(left==right,s.bv(1,1),s.bv(0,1)),
           "c":a.ite(a.bvuge(left,right),s.bv(1,1),s.bv(0,1)),"v":overflow}
    s.add("conditional clock compare PC",s.word("pc"),pc)
    for name,value in flags.items():
        put(s,name,a.ite(taken,value,s.bv(int(name=="n"),1)))
    put(s,"pc",pc+4);s.steps.append(pc)


def ready(image, changed_pid, count_limit, timed, parent, locked):
    x = Run(image, GENERATE, 96)
    s, a = x.s, x.s.a
    obj = x.object("live_ready_child", 0x51002000, 256)
    buf = x.object("caller_output", 0x51004000, 48)
    mu = x.object("child_lock", 0x51006000, 8) if locked else s.bv(0)
    par = x.object("parent", 0x51008000, 8) if parent else s.bv(0)
    pid = s.symbol("process_id", 420, 32)
    before = s.symbol("recorded_id", 419 if changed_pid else 420, 32)
    limit = s.symbol("request_interval", 37 if count_limit else 0, 32)
    count = s.symbol("generation_count", 36, 32)
    interval = s.symbol("signed_time_interval", 20 if timed else 0)
    now = s.symbol("time_result", 123)
    last = s.symbol("last_reseed_time", 100)
    seen = s.symbol("recorded_parent_generation", 98, 32)
    sampled = s.symbol("queried_parent_generation", 98, 32)
    strength = s.symbol("configured_strength", 256, 32)
    max_request = s.symbol("live_maximum_request", 65536)
    additional = s.symbol("live_maximum_additional", 4096)
    s.domain.extend([before != pid if changed_pid else before == pid,
                     limit != 0 if count_limit else limit == 0,
                     a.bvsgt(interval, s.bv(0)) if timed else a.bvsle(interval, s.bv(0)),
                     a.bvuge(max_request, s.bv(48))])
    for offset, value in ((0, mu), (0x30, par), (0x70, before), (0x78, strength),
                          (0x80, max_request), (0xb0, additional), (0xb8, count), (0xbc, limit),
                          (0xc0, last), (0xc8, interval), (0xd8, seen), (0xe8, s.bv(1, 32))):
        x.init(obj+offset, value)
    x.init(obj+0x28,s.bv(ALGORITHM))
    for reg, value in dict(x0=obj, x1=buf, x2=48, x3=0, x4=0, x5=0, x6=0).items():
        put(s, reg, value)
    calls=[]
    for _ in range(125):
        pc=s.word("pc").evaluate()
        if pc == 0x4ef6f8:
            break
        if pc == PROVIDER_RUNNING:
            x.returned(0x4ef50c, 1)
        elif pc == FORK_ID:
            calls.append("process ID");x.returned(0x4ef514, a.zx(32, pid))
        elif pc == CLOCK:
            registers(s, x0=0);calls.append("time");x.returned(0x4ef528, now)
        elif pc == WRITE_LOCK:
            registers(s, x0=mu);calls.append("child lock");x.returned(0x4ef548, 1)
        elif pc == 0x4ef6d0:
            conditional_clock_cmp(s)
        elif pc == PARENT_COUNT:
            registers(s, x0=obj);calls.append("parent epoch");x.returned(0x4ef6e8, a.zx(32, sampled))
        else:
            x.step(pc)
    due=a.lor([before!=pid, a.land([limit!=0, a.bvuge(count,limit)]),
               a.land([a.bvsgt(interval,s.bv(0)),a.lor([a.bvslt(now,last),a.bvsge(now-last,interval)])]),
               a.land([par!=0,sampled!=seen])])
    registers(s, pc=0x4ef6f8, x19=obj, x20=48, x21=0, x22=0, x23=buf, x24=0)
    s.add("fork id synchronized", cell(s,obj+0x70,4),pid)
    s.add("original counter before any generation",cell(s,obj+0xb8,4),count)
    s.add("ready state before decision",cell(s,obj+0xe8,4),1)
    s.add("exact reseed guard",s.word("x8"),a.ite(due,s.bv(1),s.bv(0)))
    x.step(0x4ef6f8)
    s.add("original branch chooses reseed or generation",s.word("pc"),a.ite(due,s.bv(0x4ef6fc),s.bv(0x4ef724)))
    expected=["process ID"]+(["time"] if timed else [])+(["child lock"] if locked else [])+(["parent epoch"] if parent else [])
    require(calls==expected,"different ready guard service sequence")
    s.discharged()
    return {"instructions": len(s.steps), "claims": len(s.claims), "calls": calls}


def all_ready(image):
    return {"".join(str(int(i)) for i in values): ready(image, *values) for values in product((False, True), repeat=5)}


def prefix(image, due, ok, locked=False):
    # Exact successor block of the conditional branch proved by ready().
    pc=0x4ef6fc if due else 0x4ef724
    x=Run(image,pc,96)
    s=x.s
    obj=x.object("same_ready_private",0x51002000,256)
    buf=x.object("same_caller_output",0x51004000,48)
    x.init(obj+0x28,s.bv(ALGORITHM))
    put(s,"sp",x.stack)
    for offset,reg in enumerate((29,30,28,27,26,25,24,23,22,21,20,19)):
        x.init(x.stack+offset*8,x.lr if reg==30 else x.saved["x"+str(reg)])
    lock=x.object("child_lock",0x51006000,8) if locked else s.bv(0)
    x.init(obj,lock)
    for reg,value in dict(x19=obj,x20=48,x21=0,x22=0,x23=buf,x24=0).items():
        put(s,reg,value)
    for _ in range(32):
        pc=s.word("pc").evaluate()
        if pc in (0x4ef788,ALGORITHM):
            break
        if pc==RESEED:
            registers(s,x0=obj,x1=0,x2=0,x3=0,x4=0,x5=0)
            x.returned(0x4ef718,int(ok))
        else:
            x.step(pc)
    end=0x4ef788 if due and not ok else ALGORITHM
    registers(s,pc=end)
    if end==ALGORITHM:
        registers(s,x0=obj,x1=buf,x2=48,x3=0,x4=0,x30=0x4ef740)
    else:
        # Error reason 197 escapes through the actual return epilogue.
        from execution import ERR_NEW,ERR_DEBUG,ERR_SET
        for _ in range(35):
            pc=s.word("pc").evaluate()
            if pc==x.lr.evaluate():
                break
            if pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
                if pc==ERR_SET:registers(s,x0=57,x1=197,x2=0)
                x.returned({ERR_NEW:0x4ef78c,ERR_DEBUG:0x4ef7a4,ERR_SET:0x4ef7b4}[pc])
            elif pc==UNLOCK:
                registers(s,x0=lock);x.returned(0x4ef7cc)
            else:x.step(pc)
        registers(s,pc=x.lr,x0=0,sp=x.sp,**x.saved)
    s.discharged()
    return {"end":hex(end),"instructions":len(s.steps),"claims":len(s.claims)}
