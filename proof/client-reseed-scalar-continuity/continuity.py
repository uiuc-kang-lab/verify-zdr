"""Check byte ownership between the child's final reseed rekeys and first output."""
from types import FunctionType
from execution import Run,require
from native import put,registers,cell


def tails(raw):
    import mix
    calls=[];covered=[]
    class Tail(Run):
        def returned(self,site,ret=None):
            if site in (0x4f2c4c,0x4f2c6c):
                regs={r.name:r.pointer for r in self.s.regions}
                ctx=regs["child_ECB" if site==0x4f2c4c else "child_CTR"]
                registers(self.s,x0=ctx,x1=0,x2=0,x3=regs["AES256_state"]+52,x4=0)
                calls.append(site)
            super().returned(site,ret)

        def step(self,pc):
            # After the first final EVP call, the only scoped callee in this
            # function is the distinct second final EVP call in returned().
            if calls:
                old=self.s.step
                def local(at,regs):
                    ins=old(at,regs)
                    for mem,_ in ins.getStoreAccess():
                        addr=mem.getAddress()
                        require(self.stack.evaluate()<=addr and addr+mem.getSize()<=self.sp.evaluate(),
                                "store after final rekey reaches outside caller stack")
                    return ins
                self.s.step=local
                try:super().step(pc)
                finally:self.s.step=old
                covered.append(pc)
            else:super().step(pc)
    fn=mix.bind
    result=FunctionType(fn.__code__,fn.__globals__|{"Run":Tail},fn.__name__)(raw)
    require(calls==[0x4f2c4c,0x4f2c6c] and covered[-1]==0x4f2ed0,"different final rekey tail")
    return dict(first_rekey_return=hex(calls[0]),second_rekey_return=hex(calls[1]),last_ret=hex(covered[-1]),
                instructions_after_first_rekey=len(covered),reseed_steps=result["instructions"])


def wide(x,p,size):
    return x.s.a.concat([cell(x.s,p+i,1) for i in range(size)])


def write(x,p,val,size):
    for i in range(size):
        x.init(p+i,x.s.a.extract(8*(size-i)-1,8*(size-i-1),val))


def constants(x):
    # Read-only strings compared by the actual selected parent's parameter
    # reader, and the OSSL_PARAM integer descriptor layout.
    s=x.s
    for address,n in ((0x2017e0,16),):
        x.global_at(address,n,s.bv(int.from_bytes(s.static(address,n,4),"little"),8*n))
    for address in [*range(0x2071eb,0x2071eb+15),*range(0x22dae1,0x22dae1+7)]:
        x.global_at(address,1,s.bv(s.static(address,1,4)[0],8))
    x.actual_default(0x607dc8,0x429b48)


def across(raw,parent_lock=False):
    x=Run(raw,0x4ef6fc,1200);s=x.s;a=s.a;constants(x)
    original=s.step
    s.step=lambda pc,r:original(pc,r|{"q1","q2","q3","q4"})
    child=x.object("same child",0x51002000,256)
    parent=x.object("distinct parent",0x51004000,256)
    state=x.object("child CTR state",0x51006000,176)
    ec=x.object("ECB EVP",0x51008000,192);ct=x.object("CTR EVP",0x5100a000,192)
    ae=x.object("ECB physical context",0x5100c000,436);ac=x.object("CTR physical context",0x5100e000,436)
    output=x.object("caller output",0x51010000,48)
    seed=x.object("allocated 32-byte seed",0x51012000,32)
    lock=x.object("parent RW lock",0x51014000,64)
    pm=x.object("parent CTR state",0x51016000,176)
    s.domain.append((seed&7)==0)
    e=s.symbol("parent current epoch",2,32);old=s.symbol("child old epoch",1,32)
    maximum=s.symbol("configured maximum seed length",65536)
    s.domain.append(a.bvuge(maximum,s.bv(32)))
    v=s.symbol("full reseed V",0xfab1ff,128);key=s.symbol("full reseed K",0x122344,256)
    kernel=s.symbol("installed selected hardware CTR32",0x3f2860)
    s.domain.append(a.lor([kernel==0x3f2860,kernel==0x3f1e20]))
    table=[s.symbol("expanded round key "+str(j),0x1234+j,128) for j in range(15)]
    # The 240-byte table values may be arbitrary. Equality after the two
    # physical installers follows from deterministic FIPS expansion of K.
    for offset,val in ((0x20,s.bv(0x4f1ecc)),(0x28,s.bv(0x4f1fa8)),(0x30,parent),(0x40,s.bv(0x4ef3d4)),
                       (0x48,s.bv(0x4ef3dc)),(0x50,s.bv(0x4f0db4)),(0x68,s.bv(0x4ef7ec)),
                       (0x78,s.bv(256,32)),(0x88,s.bv(32)),(0x90,maximum),(0xd0,old),
                       (0xe8,s.bv(1,32)),(0xf0,state)):x.init(child+offset,val)
    x.init(parent,lock if parent_lock else s.bv(0));x.init(parent+0xd0,e);x.init(parent+0xf0,pm)
    x.init(state,ec);x.init(state+8,ct);x.init(ec+176,ae);x.init(ct+176,ac)
    for reg,val in dict(x19=child,x20=48,x21=0,x22=0,x23=output,x24=0).items():put(s,reg,val)
    calls=[];stores=set();watch=False
    forward=s.step
    def step(pc,r):
        ins=forward(pc,r)
        if watch:
            for mem,_ in ins.getStoreAccess():
                at,n=mem.getAddress(),mem.getSize()
                if x.stack.evaluate()<=at and at+n<=x.sp.evaluate():continue
                found=next((g for g in s.regions if g.witness<=at and at+n<=g.witness+g.size),None)
                require(found is not None,"unattributed native write")
                off=at-found.witness;stores.add((found.name,off,n))
                permitted={"same child":{(232,4),(184,4),(192,8),(208,4),(216,4)},
                           "allocated 32-byte seed":{(j,8) for j in range(0,32,8)},
                           "child CTR state":{(84+j,1) for j in range(16)},
                           "caller output":{(0,16),(16,16),(32,16)}}
                require((off,n) in permitted.get(found.name,set()),"native write escapes post-reseed frame")
        return ins
    s.step=step
    for _ in range(1500):
        pc=s.word("pc").evaluate()
        if pc==0x4f21d0:break
        if pc==0x4efd84:
            registers(s,x0=child,x1=x.sp-80+8,x2=256,x3=32,x4=maximum,x5=0)
            x.init(x.sp-80+8,seed);x.init(seed,s.symbol("parent-generated seed",0xaadd,256))
            calls.append("return parent seed");x.returned(0x4f027c,32)
        elif pc==0x4f1ecc:
            registers(s,x0=child,x1=seed,x2=32,x3=0,x4=0,x30=0x4f0348)
            # Postcondition of the separately replayed seed-mix, rekey path and
            # two physical installers. No condition here asserts preservation
            # past this return: all code to the following generation is stepped.
            write(x,state+52,key,32);write(x,state+84,v,16)
            for obj,mode_fn in ((ae,s.bv(0x3f0d00)),(ac,kernel)):
                x.init(obj+48,s.bv(0x3f0c40));x.init(obj+56,mode_fn)
                x.init(obj+176,obj+192);x.init(obj+240+192,s.bv(14,32))
                for j,symbol in enumerate(table):write(x,obj+192+16*j,symbol,16)
                flags=s.symbol("other surviving mode flags "+str(obj.evaluate()),10,8)
                s.domain.append((flags&10)==10)
                x.init(obj+108,flags);x.init(obj+160,s.bv(0,32));x.init(obj+96,s.bv(0))
            calls.append("returned final reseed rekeys");x.returned(0x4f0348,1);watch=True
        elif pc==0x56ff38:
            registers(s,x0=0,x1=x.sp-80-48+32)
            slot=s.word("x1");x.init(slot,s.symbol("clock seconds",123));x.init(slot+8,s.symbol("clock nanoseconds",34))
            calls.append("clock_gettime");x.returned(0x570298,0)
        elif pc==0x560a74:
            registers(s,x0=seed);s.add("all seed bytes cleansed before deallocation",wide(x,seed,32),0)
            x.live.remove("allocated 32-byte seed")
            calls.append("free cleared original seed");x.returned(0x4eff64)
        else:
            if pc==0x4f0db4:calls.append("original parent parameter callback")
            if pc==0x4f1fa8:
                registers(s,x0=child,x1=output,x2=48,x3=0,x4=0,x30=0x4ef740)
                s.add("same parent epoch was committed",cell(s,child+216,4),e)
                calls.append("same child generates")
            x.step(pc)
    registers(s,pc=0x4f21d0,x0=ct,x1=0,x2=0,x3=0,x4=state+84)
    s.add("first output IV after reseed",wide(x,state+84,16),v+1)
    s.add("same post-reseed key",wide(x,state+52,32),key)
    s.add("original output is zeroed",wide(x,output,48),0)
    for evp,alg,mode_fn in ((ec,ae,s.bv(0x3f0d00)),(ct,ac,kernel)):
        s.add("selected cipher mode callback",cell(s,alg+56,8),mode_fn)
        s.add("single block callback",cell(s,alg+48,8),0x3f0c40)
        s.add("clear buffer length",cell(s,alg+96,8),0)
        s.add("clear stream position",cell(s,alg+160,4),0)
        s.add("same physical object",cell(s,evp+176,8),alg)
        s.add("same installed schedule pointer",cell(s,alg+176,8),alg+192)
        s.add("same AES-256 round count",cell(s,alg+432,4),14)
        s.add("ready-key and encrypt bits preserved",cell(s,alg+108,1)&10,10)
        for j,k in enumerate(table):s.add("same installed round key",wide(x,alg+192+16*j,16),k)
    expected=["return parent seed","returned final reseed rekeys","clock_gettime","original parent parameter callback"]
    expected+=["free cleared original seed","same child generates"]
    require(calls==expected,"different handoff sequence "+repr(calls))
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),parent_lock=parent_lock,calls=calls,
                protected_schedule_bytes_per_context=244,returned_seed_cleansed_bytes=32,
                explicit_nonstack_writes=sorted([list(v) for v in stores]))


def stable_stream(raw,case):
    """Check which native caller stores and callees occur across split output."""
    import blocks
    events=[];writes=set()
    class StreamFrame(Run):
        def returned(self,site,ret=None):
            if site in (0x4f21d4,0x4f22b4):
                ctx=next(r.pointer for r in self.s.regions if r.name=="CTR_cipher_context")
                registers(self.s,x0=ctx)
                events.append("IV" if site==0x4f21d4 else "CTR")
            elif events and events[-1]!="stop":
                require(site==0x4f2618,"another external operation during stream");events.append("stop")
            super().returned(site,ret)

        def step(self,pc):
            old=self.s.step
            def inside(at,r):
                ins=old(at,r)
                if events and events[-1]!="stop":
                    for mem,_ in ins.getStoreAccess():
                        addr,n=mem.getAddress(),mem.getSize()
                        [g]=[g for g in self.s.regions if g.witness<=addr and addr+n<=g.witness+g.size]
                        off=addr-g.witness
                        require(g.name=="stack" or g.name=="caller_output" or
                                (g.name=="CTR_state" and 84<=off and off+n<=100),
                                "caller overwrites stream context or its identity")
                        if g.name!="stack":writes.add((g.name,off,n))
                return ins
            self.s.step=inside
            try:super().step(pc)
            finally:self.s.step=old
    base=blocks.generation
    proof=FunctionType(base.__code__,base.__globals__|{"Run":StreamFrame},base.__name__,base.__defaults__)
    result=proof(raw,case)
    require(events in (["IV","CTR","stop"],["IV","CTR","IV","CTR","stop"]),"wrong stream provenance")
    return dict(caller_instructions=result["steps"],ordered_calls=events[:-1],
                nonstack_write_sites=sorted([list(v) for v in writes]))
