"""Original primary instantiation, Linux seed pool, pointer mix, publication and cleanup."""
from execution import Run, require, ERR_NEW, ERR_DEBUG, ERR_SET
from native import cell, put, registers
from instance import read, write, ENTRY as INITIALIZE, DEFAULT, PERS

START, GET, SVC = 0x4ef8a4, 0x4f7154, 0x5632f8
WEAK, CAP = 0x5f3c10, 2**31-1

def trap(x, result):
    s = x.s
    require(s.static(SVC, 4, 5) == bytes.fromhex("010000d4"), "different Linux supervisor instruction")
    registers(s, pc=SVC)
    put(s, "x0", result)
    put(s, "pc", SVC+4)

def masked(x, word, address):
    a=x.s.a
    pieces=[]
    for j in range(48):
        b=a.extract(8*(48-j)-1,8*(47-j),word)
        if j < 8:
            b=b ^ a.extract(8*j+7,8*j,address)
        pieces.append(b)
    return a.concat(pieces)

def boot(raw, case):
    require(case in ("issued", "algorithm refusal", "pool allocation failure", "buffer allocation failure"),"unknown primary case")
    x=Run(raw,START,1344)
    s=x.s
    primary=x.object("primary CTR context",0x51002000,288)
    source=x.object("seed source context",0x51004000,16)
    pool=x.object("pool descriptor",0x51006000,64,live=False)
    buf=x.object("pool buffer",0x51008000,48,live=False)
    s.domain.append((buf&15)==0)
    os_bytes=s.symbol("arbitrary OS return bytes in memory order",0xaabbccdd,384)
    epoch=s.symbol("incoming primary epoch",1,32)
    now=s.symbol("sampled seconds",1200)
    for off,v in ((16,s.bv(INITIALIZE)),(48,source),(64,s.bv(0x4f6f54)),(72,s.bv(0x4f6f5c)),
                  (80,s.bv(0x4f6f6c)),(88,s.bv(0)),(96,s.bv(GET)),(104,s.bv(0x4f7248)),(120,s.bv(256,32)),(136,s.bv(32)),
                  (144,s.bv(CAP)),(152,s.bv(16)),(160,s.bv(CAP)),(168,s.bv(CAP)),
                  (208,epoch),(232,s.bv(0,32))):
        x.init(primary+off,v)
    for ptr,string in ((0x202cd0,b"strength\0"),(0x21b86f,b"ength\0")):
        require(s.static(ptr,len(string),4)==string,"changed seed-source parameter name")
        for j,b in enumerate(string):x.global_at(ptr+j,1,s.bv(b,8))
    x.global_at(0x2017e0,16,s.bv(int.from_bytes(s.static(0x2017e0,16,4),"little"),128))
    x.actual_default(WEAK,0)
    x.actual_default(0x607dc8,0x429b48)
    require(s.static(PERS,29,4)==DEFAULT,"different personalization")
    for r,v in dict(x0=primary,x1=256,x2=0,x3=0,x4=0).items():put(s,r,v)
    events=[]
    for _ in range(1450):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x4efde0:
            registers(s,x9=256,x10=1024)
            x.step(pc)
        elif pc==GET:
            registers(s,x0=source,x1=x.sp-96,x2=384,x3=48,x4=2*CAP,x5=0,x6=x.sp-168,x7=8)
            s.add("primary address in seed-source caller",cell(s,s.word("x6"),8),primary)
            events.append("seed source request")
            x.step(pc)
        elif pc==0x429784:
            registers(s,x0=64,x30=0x4468b4)
            events.append("allocate descriptor")
            if case!="pool allocation failure":
                x.live.add("pool descriptor")
                for j in range(0,64,8):x.init(pool+j,s.bv(0))
            x.returned(0x4468b4,0 if case=="pool allocation failure" else pool)
        elif pc==0x429de0:
            registers(s,x0=48,x30=0x446908)
            events.append("allocate secure 48")
            if case!="buffer allocation failure":
                x.live.add("pool buffer")
            x.returned(0x446908,0 if case=="buffer allocation failure" else buf)
        elif pc==SVC:
            registers(s,x8=278,x0=buf,x1=48,x2=0)
            events.append("Linux getrandom 48")
            write(x,buf,os_bytes,48)
            trap(x,48)
        elif pc==0x446eac:
            registers(s,x0=pool,x1=x.sp-168,x2=8)
            s.add("initial pool byte provenance",read(x,buf,48),os_bytes)
            s.add("384 credited bits after actual syscall",cell(s,pool+48,8),384)
            events.append("mix primary address")
            x.step(pc)
        elif pc==0x4f71bc:
            registers(s,x0=buf,x20=x.sp-96,x21=48)
            s.add("detached buffer",cell(s,pool,8),0)
            s.add("unpublished buffer has exact address mask",read(x,buf,48),masked(x,os_bytes,primary))
            events.append("publish pool allocation")
            x.step(pc)
        elif pc==INITIALIZE:
            registers(s,x0=primary,x1=buf,x2=48,x3=0,x4=0,x5=PERS,x6=29)
            s.add("same mixed seed at original CTR initializer",read(x,buf,48),masked(x,os_bytes,primary))
            events.append("primary CTR instantiate")
            x.returned(0x4efb0c,int(case=="issued"))
        elif pc==0x560a74:
            pointer=s.word("x0")
            if pointer.evaluate()==pool.evaluate():
                registers(s,x0=pool)
                events.append("free descriptor")
                x.live.remove("pool descriptor")
            elif pointer.evaluate()==buf.evaluate():
                registers(s,x0=buf)
                s.add("source seed cleared at free",read(x,buf,48),0)
                events.append("free cleared seed")
                x.live.remove("pool buffer")
            else:raise ValueError("unexpected freed object")
            x.returned(s.word("x30").evaluate())
        elif pc==0x56ff38:
            registers(s,x0=0)
            x.init(s.word("x1"),now)
            x.init(s.word("x1")+8,s.bv(7))
            events.append("clock")
            x.returned(0x570298,0)
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
            x.returned(s.word("x30").evaluate())
        else:x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=int(case=="issued"),**x.saved)
    s.add("common primary state",cell(s,primary+232,4),1 if case=="issued" else 2)
    expected=["seed source request","allocate descriptor"]
    if case!="pool allocation failure":
        expected.append("allocate secure 48")
        if case!="buffer allocation failure":
            expected+=["Linux getrandom 48","mix primary address","publish pool allocation"]
        expected+=["free descriptor"]
        if case!="buffer allocation failure":
            expected+=["primary CTR instantiate","free cleared seed"]
    if case=="issued":
        expected+=["clock"]
        s.add("initial generate count",cell(s,primary+184,4),1)
        s.add("initial recorded seconds",cell(s,primary+192,8),now)
        expected_epoch=s.a.ite(epoch==0,s.bv(0,32),s.a.ite(epoch==0xffffffff,s.bv(1,32),epoch+1))
        s.add("initial published epoch",cell(s,primary+208,4),expected_epoch)
    require(events==expected,"incomplete primary lifecycle: "+str(events))
    require(not({"pool buffer","pool descriptor"}&x.live),"unreleased pool storage")
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),events=events,returned=int(case=="issued"))


def seed_source(raw, case):
    """The native root provider has no parent and marks itself ready before any draw."""
    x=Run(raw,0x4f6d0c,48)
    s=x.s
    ctx=x.object("core provider",0x51002000,16)
    src=x.object("seed source",0x51004000,16,live=False)
    other=x.object("unexpected parent",0x51006000,16) if case=="has parent" else s.bv(0)
    put(s,"x0",ctx)
    put(s,"x1",other)
    allocated=False
    for _ in range(70):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x429784:
            registers(s,x0=16)
            allocated=True
            if case=="ready":
                x.live.add("seed source")
                x.init(src,s.bv(0,128))
            x.returned(0x4f6d68,src if case=="ready" else 0)
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):x.returned(s.word("x30").evaluate())
        else:x.step(pc)
    require(allocated==(case!="has parent"),"unexpected seed source allocation")
    registers(s,pc=x.lr,sp=x.sp,x0=src if case=="ready" else 0,**x.saved)
    if case=="ready":
        s.add("new seed source state",cell(s,src+8,4),0)
        s.add("original provider identity",cell(s,src,8),ctx)
        put(s,"pc",0x4f6d90)
        for pc in range(0x4f6d90,0x4f6da4,4):x.step(pc)
        registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
        s.add("ready seed source state",cell(s,src+8,4),1)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),allocated=allocated,ready=case=="ready")
