"""Quantified native execution at the selected ECDSA scratch calls and pool extension."""
import struct

from machine import Slice, cell, region, setmem
from native import put, preserved, registers, resume, REGS

GET = 0x3a2fc4
ALLOC, ZALLOC, CALLOC, FREE = 0x4296d4, 0x429784, 0x41f754, 0x429b48
DIAG = (0x3e9cec,0x3e9de0,0x3e9ee0)
LITERAL, PATH, STOP = 0x22dd18, 0x21e963, 0x74000000
CALLER, ADVANCE = 0x3cb998, 0x3cb9e0
ALLOWED=REGS|{"q0","q1"}


class Execution:
    def __init__(self,image,entry):
        s=self.s=Slice(image,entry)
        self.ctx=region(s,"context",0x50000000,72)
        self.new=region(s,"new_block",0x50010000,400)
        self.stack=region(s,"live_stack",0x50020000,112)
        self.sp=self.stack+96
        s.domain.append((self.sp & 15)==0)
        self.saved=preserved(s)
        self.events=[]
        self.writes=[]
        self.borrowed=[]
        self.initialized=set()
        for i in range(0,400,8):
            # CRYPTO_malloc returns uninitialized bytes. No assumption about
            # their initial contents may supply a zero descriptor or linkage.
            self.seed(self.new+i,s.symbol("uninitialized_block_"+str(i),0x7777+i))
        raw=s.static(LITERAL,8,4)
        if raw!=struct.pack("<II",1,16):
            raise ValueError("different used/capacity increment vector")
        s.mem(LITERAL,s.bv(int.from_bytes(raw,"little")))
        put(s,"sp",self.sp)
        self.lr=s.symbol("return_address",STOP)
        put(s,"x30",self.lr)

    def seed(self,ptr,value):
        setmem(self.s,ptr,value)
        self.initialized.update(range(ptr.evaluate(),ptr.evaluate()+value.getBitvectorSize()//8))

    def field(self,offset,width,value):
        self.s.add("context field "+str(offset),cell(self.s,self.ctx+offset,width),value)

    def step(self,pc):
        s=self.s
        ins=s.step(pc,ALLOWED)
        for writing,accesses in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
            for mem,_ in accesses:
                at,size=mem.getAddress(),mem.getSize()
                if not writing and at==LITERAL and size==8:
                    s.add("linked pair load",mem.getLeaAst(),LITERAL)
                    continue
                candidates=[r for r in s.regions if r.witness<=at and at+size<=r.witness+r.size]
                if len(candidates)!=1 or writing and not candidates[0].writable:
                    raise ValueError("access outside owned runtime memory")
                r=candidates[0]
                s.add("native effective address",mem.getLeaAst(),r.pointer+(at-r.witness))
                if writing:
                    self.writes.append((r.name,at-r.witness,size))
                    self.initialized.update(range(at,at+size))
                elif any(byte not in self.initialized for byte in range(at,at+size)):
                    raise ValueError("read outside initialized data at "+hex(pc))

    def run(self,stop,allocations):
        s=self.s
        for _ in range(1800):
            pc=s.word("pc").evaluate()
            if pc==stop:
                s.add("checked stop",s.word("pc"),self.lr if stop==STOP else stop)
                return
            if pc in (ALLOC,ZALLOC,CALLOC,FREE,*DIAG):
                s.add("reached linked external",s.word("pc"),pc)
                ret=s.word("x30").evaluate()
                self.events.append((pc,ret))
                if pc in (ALLOC,ZALLOC,CALLOC):
                    requested={(ALLOC,0x3a3014):(400,PATH,0x144),
                               (ZALLOC,0x3a2ba8):(72,PATH,0x7e),
                               (CALLOC,0x3a2e8c):(32,4,PATH,0x111)}
                    wanted=requested[(pc,ret)]
                    registers(s,**{"x"+str(i):v for i,v in enumerate(wanted)})
                    obj=allocations[pc]
                    if obj is not None and pc in (ZALLOC,CALLOC):
                        count=72 if pc==ZALLOC else 128
                        for off in range(0,count,8):
                            self.seed(obj+off,s.bv(0))
                    resume(s,ret,0 if obj is None else obj)
                else:
                    # Public C helper contracts preserve all modeled live objects.
                    match (pc,ret):
                        case (0x429b48,0x3a2ec4): registers(s,x0=0,x1=PATH,x2=0x115)
                        case (0x3e9cec,0x3a30f8|0x3a2f00): pass
                        case (0x3e9de0,0x3a3110): registers(s,x0=PATH,x1=0xe7,x2=0x21ff42)
                        case (0x3e9de0,0x3a2f18): registers(s,x0=PATH,x1=0xc1,x2=0x20a29f)
                        case (0x3e9ee0,0x3a3120|0x3a2f28): registers(s,x0=3,x1=0x6d,x2=0)
                        case _: raise ValueError("unexpected external return site")
                    resume(s,ret,0)
                continue
            if pc in (0x3cb9b4,0x3cb9c0,0x3cb9cc,0x3cb9d8):
                self.borrowed.append(s.word("x0"))
            self.step(pc)
        raise ValueError("native execution did not reach the requested cut")

    def block(self,used,capacity,secure,previous):
        s=self.s
        for i in range(16):
            d=self.new+24*i
            for off,n,value in ((0,8,0),(8,4,0),(12,4,0),(16,4,0),(20,4,8 if secure else 0)):
                s.add("initialized descriptor %d field %d"%(i,off),cell(s,d+off,n),value)
        s.add("predecessor",cell(s,self.new+384,8),previous)
        s.add("no successor",cell(s,self.new+392,8),0)
        self.field(8,8,self.new);self.field(16,8,self.new)
        self.field(24,4,used);self.field(28,4,capacity);self.field(48,4,used)

    def finish(self):
        self.s.discharged()
        return {"steps":len(self.s.steps),"symbolic_claims":len(self.s.claims),
                "external_call_return_pcs":[hex(x) for _,x in self.events]}


def verifier(image,failure=None):
    x=Execution(image,CALLER)
    s=x.s
    key=region(s,"signing_key",0x50030000,88,False)
    libctx=s.symbol("library_context",0x52000000)
    indexes=region(s,"frame_indexes",0x50040000,128)
    x.seed(key+80,libctx)
    put(s,"x19",key)
    allocations={ZALLOC:None if failure=="context" else x.ctx,
                 CALLOC:None if failure=="frame" else indexes,
                 ALLOC:None if failure=="pool" else x.new}
    stop={"context":0x3cbaf0,"frame":0x3cbb1c,"pool":0x3cbb1c}.get(failure,ADVANCE)
    x.run(stop,allocations)
    s.add("caller SP restored through all subroutines",s.word("sp"),x.sp)
    wanted=[ZALLOC]
    if failure!="context":
        x.field(64,8,libctx)
        wanted.append(CALLOC)
        if failure!="frame": wanted.extend((FREE,ALLOC))
        if failure in ("frame","pool"):wanted.extend(DIAG)
        if len(x.borrowed)!=4:
            raise ValueError("expected all four actual verifier calls")
        for i,result in enumerate(x.borrowed):
            s.add("ECDSA scratch %d"%i,result,0 if failure else x.new+24*i)
        if failure=="frame":
            x.field(52,4,1);x.field(40,4,0);x.field(32,8,0)
        else:
            x.field(32,8,indexes);x.field(40,4,1);x.field(44,4,32)
            s.add("saved zero scratch count",cell(s,indexes,4),0)
        if failure:
            for off,n in ((0,8),(8,8),(16,8),(24,4),(28,4),(48,4)): x.field(off,n,0)
            x.field(56,4,1 if failure=="pool" else 0)
        else:
            x.field(0,8,x.new);x.field(52,4,0);x.field(56,4,0)
            x.block(4,16,False,0)
            registers(s,x19=x.ctx,x22=x.new,x26=x.new+24,x24=x.new+48,x21=x.saved["x21"])
            s.add("fourth scratch retained for the affine coordinate",cell(s,x.sp+8,8),x.new+72)
    if [p for p,_ in x.events]!=wanted:
        raise ValueError("incorrect allocation/diagnostic history")
    return x.finish()


def pair(image, topology, spare, secure, fail):
    """Two actual scratch requests, with zero or one available descriptor."""
    if topology=="empty" and spare:raise ValueError("empty pool cannot have a spare")
    x=Execution(image,GET)
    s=x.s;a=s.a
    capacity=s.symbol("pool_capacity",{"empty":0,"one":16,"chain":48}[topology],32)
    if topology=="empty":
        s.domain.append(capacity==0)
        head=tail=s.bv(0)
    else:
        tail=region(s,"old_tail",0x50030000,400)
        head=tail if topology=="one" else region(s,"old_head",0x50040000,400)
        if topology=="one":
            s.domain.append(capacity==16)
        else:
            s.domain.extend([(capacity & 15)==0,a.bvuge(capacity,s.bv(32,32)),
                             a.bvule(capacity,s.bv(0xffffffe0,32))])
        x.seed(tail+392,s.bv(0))
    used=capacity-spare
    flags=s.symbol("context_flags",0x128 if secure else 0x120,32)
    s.domain.append((flags&8)==(8 if secure else 0))
    for off,expr in ((0,head),(8,tail),(16,tail),(24,used),(28,capacity),(48,used),
                     (52,s.bv(0,32)),(56,s.bv(0,32)),(60,flags)):
        x.seed(x.ctx+off,expr)
    if spare:
        ordinal=15*24
        ptr=s.symbol("retained_backing",0x52030000)
        prior_cap=s.symbol("retained_capacity",8,32)
        prior_flags=s.symbol("retained_descriptor_flags",0x20,32)
        for off,value in ((0,ptr),(8,s.symbol("previous_top",5,32)),(12,prior_cap),
                          (16,s.symbol("previous_sign",1,32)),(20,prior_flags)):
            x.seed(tail+ordinal+off,value)
    answers=[]
    for i in range(2):
        put(s,"pc",GET);put(s,"x0",x.ctx);put(s,"x30",x.lr)
        x.run(STOP,{ALLOC:None if fail else x.new})
        registers(s,sp=x.sp,x30=x.lr,**x.saved)
        s.add("returned logical scratch",s.word("x0"),
              tail+15*24 if i<spare else (s.bv(0) if fail else x.new+24*(i-spare)))
        answers.append("old last" if i<spare else ("null" if fail else "new "+str(i-spare)))
    x.field(52,4,0);x.field(56,4,1 if fail else 0);x.field(60,4,flags)
    if fail:
        x.field(0,8,head);x.field(8,8,tail);x.field(16,8,tail)
        x.field(24,4,capacity);x.field(28,4,capacity);x.field(48,4,capacity)
        if topology!="empty":s.add("old tail has no successor",cell(s,tail+392,8),0)
    else:
        x.field(0,8,x.new if topology=="empty" else head)
        if topology!="empty":s.add("old tail points to new block",cell(s,tail+392,8),x.new)
        x.block(used+2,capacity+16,secure,tail)
    if spare:
        for off,n,value in ((0,8,ptr),(8,4,0),(12,4,prior_cap),(16,4,0),(20,4,prior_flags&0xfffffffb)):
            s.add("returned former last descriptor",cell(s,tail+15*24+off,n),value)
    # Inspect every native store, including the nested initialization/zero and
    # flag routines. Old descriptors outside the borrowed slot are preserved.
    for owner,off,n in x.writes:
        if owner=="old_head":raise ValueError("changed earlier pool block")
        if owner=="old_tail":
            allowed=((392,400),) if not fail else ()
            if spare:allowed+=((368,372),(376,384))
            if not any(lo<=off and off+n<=hi for lo,hi in allowed):
                raise ValueError("old block write outside selected descriptor/link")
        if owner=="live_stack" and off+n>96:raise ValueError("escaped callee stack")
        if owner=="new_block" and fail:raise ValueError("wrote nonexistent allocation")
        if owner=="context":
            if not any(lo<=off and off+n<=hi for lo,hi in ((0,32),(48,52),(56,60))):
                raise ValueError("changed unrelated context metadata")
    if [p for p,_ in x.events]!=[ALLOC]+(list(DIAG) if fail else []):
        raise ValueError("unexpected pool allocation history")
    return dict(x.finish(),answers=answers)
