"""Local ARM64 rules for document freshness and the three certificate time checks."""
from triton import MemoryAccess
from response_loops import Slice

PARSER_RETURN = 0x382FAC
FIELDS = 0x383048
COMPARE = 0x383054
PASS = 0x383080
FAIL = 0x383440
NO_CLAIMS = 0x383458
MAX = 2**64-1
SECONDS_LIMIT = MAX//1000
TIME_ERROR = 0x389D40
ROLES = {"first_ca":(0x3899B0, 0x3899E4), "intermediate":(0x389C40, 0x389CCC),
         "leaf":(0x389AD8, 0x389B34)}
REGS = {"sp","n","z","c","v","xzr",*(f"x{i}" for i in range(31)),*(f"q{i}" for i in range(4))}
CODE = {"claims_return_to_freshness":(PARSER_RETURN, PASS-PARSER_RETURN),
        "approval_reject_cleanup":(FAIL,0x383460-FAIL),
        "path_verify":(0x389894,1460), "DER_profile":(0x5239EC,1280),
        "DER_time":(0x523470,740)}


def frame(raw,pc,size):
    s=Slice(raw,pc)
    base=s.region("native_frame",0x55000000,size).pointer
    s.reg(s.r.sp,base)
    s.domain.append(s.a.equal(base&s.bv(15),s.bv(0)))
    for reg in ("q0","q1","q2","q3"):
        s.t.symbolizeRegister(getattr(s.r,reg),reg)
    return s,base


def put(s,base,off,v):
    s.mem((base+s.bv(off)).evaluate(),v)


def get(s,base,off,width):
    return s.t.getMemoryAst(MemoryAccess((base+s.bv(off)).evaluate(),width))


def step(s,pc):
    ins=s.step(pc,REGS)
    for writing,accesses in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
        for m,_ in accesses:
            addr,width=m.getAddress(),m.getSize()
            hits=[r for r in s.regions if r.witness<=addr and addr+width<=r.witness+r.size
                  and (not writing or r.writable)]
            if len(hits)!=1:
                raise ValueError(f"unowned memory operand at {pc:#x}")
            region=hits[0]
            s.add("native memory operand",m.getLeaAst(),region.pointer+s.bv(addr-region.witness))
    return ins


def result(s):
    s.discharged()
    return {"instructions":len(s.steps),"symbolic_claims":len(s.claims)}


def parser_gate(raw,case):
    s,sp=frame(raw,PARSER_RETURN,0xD00)
    a=s.a
    sec=s.symbol("sampled_seconds",SECONDS_LIMIT+1 if case=="overflow" else 1234)
    ts=s.symbol("parsed_timestamp_ms",0 if case=="zero" else 1234000)
    cap=s.symbol("parsed_capacity_tag",MAX if case=="no_claims" else 4)
    for n in range(0xB80,0xC60,16):
        put(s,sp,n,s.symbol(f"returned_{n:x}",0,128))
    put(s,sp,0xB80,cap)
    put(s,sp,0xBA8,ts)
    s.reg(s.r.x25,sec)
    s.domain.append(a.equal(cap,s.bv(MAX)) if case=="no_claims" else a.distinct(cap,s.bv(MAX)))
    if case=="zero":s.domain.append(a.equal(ts,s.bv(0)))
    if case=="overflow":s.domain.extend([a.distinct(ts,s.bv(0)),a.bvugt(sec,s.bv(SECONDS_LIMIT))])
    if case=="admitted":s.domain.extend([a.distinct(ts,s.bv(0)),a.bvule(sec,s.bv(SECONDS_LIMIT))])
    end={"no_claims":NO_CLAIMS, "zero":FAIL, "overflow":FAIL, "admitted":FIELDS}[case]
    while s.word("pc").evaluate() not in (NO_CLAIMS,FAIL,FIELDS):
        pc=s.word("pc").evaluate()
        if not PARSER_RETURN<=pc<FIELDS:raise ValueError("different claims gate")
        step(s,pc)
    s.add("zero timestamp or overflow decision",s.word("pc"),end)
    if case!="no_claims":
        s.add("original parsed timestamp reached X8",s.word("x8"),ts)
        s.add("sampled authority second retained",s.word("x25"),sec)
        s.add("restored original capacity for error cleanup",get(s,sp,0x9E0,8),cap)
    if case=="admitted":
        for pc in range(FIELDS,COMPARE,4):step(s,pc)
        s.add("exact seconds converted to milliseconds",s.word("x9"),sec*s.bv(1000))
        s.add("original parsed timestamp retained",s.word("x8"),ts)
        s.add("actual future comparison threshold",s.word("x11"),30001)
        s.add("distance decision",s.word("pc"),COMPARE)
    return result(s)


def distance(raw):
    s,sp=frame(raw,COMPARE,32)
    a=s.a
    ts=s.symbol("parsed_nonzero_timestamp",1234567)
    now=s.symbol("sample_milliseconds",1234000)
    s.reg(s.r.x8,ts)
    s.reg(s.r.x9,now)
    s.reg(s.r.x11,s.bv(30001))
    for pc in range(COMPARE,PASS,4):step(s,pc)
    # The independent specification widens before addition to retain the carry
    # at UINT64_MAX; the binary compares differences in the chosen direction.
    wide_ts,wide_now=a.zx(1,ts),a.zx(1,now)
    ok=a.land([a.bvule(wide_ts,wide_now+s.bv(30000,65)),a.bvule(wide_now,wide_ts+s.bv(300000,65))])
    s.add("exact inclusive asymmetric freshness",s.word("pc"),a.ite(ok,s.bv(PASS),s.bv(FAIL)))
    return result(s)


def certificate(raw,role,mode):
    start,end=ROLES[role]
    s,sp=frame(raw,start,0x640)
    a=s.a
    now=s.symbol("saved_path_time",20)
    lower=s.symbol("parsed_not_before",21 if mode=="before" else 12)
    upper=s.symbol("parsed_not_after",19 if mode=="after" else 27)
    before=a.bvult(now,lower)
    s.domain.append(before if mode=="before" else a.lnot(before))
    if mode!="before":
        s.domain.append(a.bvugt(now,upper) if mode=="after" else a.bvule(now,upper))
    # The complete input profile is unconstrained apart from the two time
    # words; the scratch and register data used by vector moves is arbitrary.
    for off in range(0x440,0x630,16):
        put(s,sp,off,s.symbol(f"profile_{off:x}",0,128))
    put(s,sp,0x48,now)
    put(s,sp,0x5C0,lower)
    put(s,sp,0x5C8,upper)
    s.reg(s.r.x27,sp+s.bv(0x210))
    s.reg(s.r.x28,sp+s.bv(0x440))
    while s.word("pc").evaluate() not in (end,TIME_ERROR):
        pc=s.word("pc").evaluate()
        if not start<=pc<end:raise ValueError("different certificate timing path")
        ins=step(s,pc)
        if pc==0x389C94:
            # Concrete original arguments. The nonoverlapping 316-byte copy
            # ends at SP+0x3d0; none of the later loads use its destination.
            s.add("middle CA copy target",s.word("pc"),0x56C2F0)
            s.add("middle CA copy destination",s.word("x0"),sp+s.bv(0x294))
            s.add("middle CA copy source",s.word("x1"),sp+s.bv(0x484))
            s.add("middle CA copy size",s.word("x2"),316)
            s.add("middle CA copy return address",s.word("x30"),0x389C98)
            s.havoc("ordinary_profile_memcpy")
            s.reg(s.r.pc,s.bv(0x389C98))
        if role=="intermediate" and pc>=0x389C98:
            for mem,_ in ins.getLoadAccess():
                lo=mem.getAddress()-sp.evaluate()
                if lo<0x3d0 and lo+mem.getSize()>0x294:
                    raise ValueError("later load depends on abstract copy contents")
    s.add("inclusive certificate date decision",s.word("pc"),end if mode=="in_range" else TIME_ERROR)
    return result(s)


def time_error(raw,allocated):
    s,sp=frame(raw,TIME_ERROR,0x640)
    out=s.region("original_result",0x58000000,16).pointer
    capacity=s.symbol("profile_capacity",4 if allocated else 0)
    put(s,sp,0x50,out)
    put(s,sp,0x58,capacity)
    s.domain.append(s.a.distinct(capacity,s.bv(0)) if allocated else s.a.equal(capacity,s.bv(0)))
    for pc in range(TIME_ERROR,0x389D58,4):step(s,pc)
    if not allocated:step(s,0x389D58)
    s.add("Time rejected with original null result niche",get(s,out,0,8),0)
    s.add("Time rejection discriminant",get(s,out,8,1),4)
    s.add("original cleanup/epilogue path",s.word("pc"),0x389D70 if allocated else 0x389960)
    return result(s)

def saved_clock(raw):
    caller,_=frame(raw,0x3830A4,32)
    sampled=caller.word("x25")
    step(caller,0x3830A4)
    step(caller,0x3830A8)
    caller.add("passes approval time into PKI",caller.word("x6"),sampled)
    caller.add("original verification target",caller.word("pc"),0x389894)
    s,sp=frame(raw,0x389908,0x640)
    descriptors=s.region("chain_descriptors",0x58000000,16).pointer
    s.reg(s.r.x24,descriptors)
    sec=s.word("x6")
    for pc in range(0x389908,0x38992C,4):step(s,pc)
    s.add("first profile call",s.word("pc"),0x5239EC)
    s.add("sample saved in date-comparison slot",get(s,sp,0x48,8),sec)
    return {"caller":result(caller),"path_frame":result(s)}
