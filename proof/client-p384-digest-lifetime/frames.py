"""Replay the linked context services with symbolic descriptor bytes and region addresses."""
from execution import Run, cell, put, preserved, registers, require

SERVICES = {"BN_CTX_start":0x3a2e1c, "BN_CTX_get":0x3a2fc4, "BN_CTX_end":0x3a2f38, "BN_CTX_free":0x3a2c8c}
EXP, TO, FROM = "bn_mod_exp_mont_fixed_top", "bn_to_mont_fixed_top", "bn_from_mont_fixed_top"


def schedule(routes,width):
    def expand(events, replacements):
        result=[]
        for name,site in events:
            result.extend(replacements[name] if name in replacements else [(name,site)])
        return result
    inner = expand(routes["window"]["events"],{
        TO:routes["encoding"][str(width)]["events"], FROM:routes["decoding"]["events"]})
    return [tuple(event) for event in expand(routes["outer"]["events"],{EXP:inner})]


def context(image, calls, prefix=4, actual=True):
    """Start from an occupied single-block prefix; run a nested borrowing schedule."""
    x = Run(image,0x3a2e1c,128)
    s = x.s
    base = x.object("caller_pool",0x51002000,400)
    ctx = x.object("context",0x51003000,72)
    indexes = x.object("indexes",0x51004000,128)
    snapshots = [s.symbol("initial_descriptor_word_%d"%i,0x110022003300+i) for i in range(48)]
    for i,word in enumerate(snapshots):
        x.init(base+8*i,word)
    x.init(base+384,s.bv(0)); x.init(base+392,s.bv(0))
    for off,val,width in ((0,base,8),(8,base,8),(16,base,8),(24,prefix,4),(28,16,4),
                          (32,indexes,8),(40,1,4),(44,32,4),(48,prefix,4),(52,0,4),(56,0,4),(60,0,4)):
        x.init(ctx+off,s.bv(val,width*8) if isinstance(val,int) else val)
    x.init(indexes,s.bv(0,32))
    frames, used, maximum, deepest = [0],prefix,prefix,1
    slots, accessed = [],set()
    original_step = s.step
    def checked_step(pc, allowed):
        ins = original_step(pc,allowed)
        for write,accesses in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
            for m,_ in accesses:
                off=m.getAddress()-base.evaluate()
                if 0 <= off < 400:
                    require(operation=="BN_CTX_get" and used*24 <= off and off+m.getSize() <= (used+1)*24,
                            "context touched a descriptor outside its own borrow")
                    accessed.add(off//24)
        return ins
    s.step=checked_step
    for ordinal,(operation,site) in enumerate(calls):
        target,pc = SERVICES[operation],int(site,16)
        if actual:
            word=int.from_bytes(s.static(pc,4,5),"little")
            require(word == (0x94000000 | (((target-pc)//4)&0x3ffffff)), "different linked context call")
        put(s,"pc",target); put(s,"x0",0 if operation=="BN_CTX_free" else ctx); put(s,"sp",x.sp)
        put(s,"x30",pc+4)
        saved=preserved(s)
        x.initialized.difference_update(range(x.stack.evaluate(),x.sp.evaluate()))
        for _ in range(120):
            here=s.word("pc").evaluate()
            if here==pc+4:
                break
            x.step(here)
        registers(s,pc=pc+4,sp=x.sp,**saved)
        if operation=="BN_CTX_start":
            s.add("new saved use count",cell(s,indexes+4*len(frames),4),used)
            frames.append(used)
        elif operation=="BN_CTX_get":
            slot=base+24*used
            registers(s,x0=slot)
            require(used>=prefix and used<16,"borrow crossed a live frame or block")
            for off in (8,16):
                s.add("borrowed top and sign cleared",cell(s,slot+off,4),0)
            s.add("borrowed constant-time bit clear",cell(s,slot+20,4)&4,0)
            slots.append(used)
            # The numerical routines own the returned descriptor. Its value,
            # pointer, flags and capacity may all change before the next borrow.
            for j in range(3):
                x.init(slot+8*j,s.symbol("after_borrow_%d_%d"%(ordinal,j),0x7700+ordinal+j))
            used+=1
        elif operation=="BN_CTX_end":
            require(len(frames)>1,"attempt to end caller frame")
            used=frames.pop()
        for off,n,val in ((0,8,base),(8,8,base),(16,8,base),(24,4,used),(28,4,16),
                          (32,8,indexes),(40,4,len(frames)),(44,4,32),(48,4,used),(52,4,0),(56,4,0)):
            s.add("post-service context field %d"%off,cell(s,ctx+off,n),val)
        for i,value in enumerate(frames):
            s.add("live frame index",cell(s,indexes+4*i,4),value)
        for i in range(3*prefix):
            s.add("entire earlier descriptor prefix",cell(s,base+8*i,8),snapshots[i])
        maximum=max(maximum,used); deepest=max(deepest,len(frames))
    require(frames==[0] and used==prefix and accessed==set(slots),"balanced complete context history")
    s.discharged()
    return dict(slots=slots,highest_use_count=maximum,maximum_frame_depth=deepest,
                context_instruction_steps=len(s.steps),symbolic_claims=len(s.claims))


def frames_written(solver, wrong=False):
    """Exact mathematical byte intervals for nonwrapping native objects."""
    import subprocess
    cases = {}
    for role,offset in (("inverse output",24),("exponent",96),("conversion temporary",120),
                        ("separately owned stack or heap",None)):
        limit=2**64
        region = (f"(and (= a (+ pool {offset})) (= n 24))" if offset is not None else
                  "(or (<= (+ a n) pool) (<= (+ pool 400) a))")
        if wrong and role=="inverse output":
            region="(and (= a (+ pool 48)) (= n 24))"
        query=f"""(set-logic QF_LIA)
(declare-const pool Int) (declare-const a Int) (declare-const n Int)
(declare-const i Int) (declare-const width Int)
(assert (and (<= 0 pool) (<= (+ pool 400) {limit})
             (<= 0 a) (< 0 n) (<= (+ a n) {limit}) {region}
             (<= 0 i) (< 0 width) (<= (+ i width) n)))
(check-sat)
(assert (not (or (<= (+ a i width) (+ pool 48)) (<= (+ pool 72) (+ a i)))))
(check-sat)
"""
        answer=subprocess.run([solver,"-in"],input=query,text=True,capture_output=True,check=True,timeout=10)
        require(answer.stdout.split()==["sat","unsat"] and not answer.stderr,"write interval "+role)
        cases[role]="arbitrary valid write size and offset"
    return cases


def caller(image, order, flag, success):
    """Execute the native handoff, including the actual order getter/bit-count instructions."""
    x=Run(image,0x3cb9e0,96,16)
    s=x.s
    block=x.object("original_pool",0x51002000,400)
    group=x.object("group",0x51003000,160,False)
    mod=x.object("order",0x51004000,24,False)
    digits=x.object("order_limbs",0x51005000,48,False)
    sig=x.object("signature",0x51006000,16,False)
    r=x.object("r",0x51007000,24,False); scalar=x.object("s",0x51008000,24,False)
    raw=x.object("digest",0x51009000,48,False); ctx=x.object("context",0x5100a000,72)
    x.init(group+16,mod); x.init(sig,r); x.init(sig+8,scalar)
    for off,n,val in ((0,8,digits),(8,4,6),(12,4,6),(16,4,0),(20,4,flag)):
        x.init(mod+off,s.bv(val,n*8) if isinstance(val,int) else val)
    for i in range(6):x.init(digits+8*i,s.bv((order>>(64*i))&((1<<64)-1)))
    for i in (0,8,16):x.init(block+48+i,s.bv(0))
    for reg,val in dict(x19=ctx,x20=sig,x21=group,x22=block,x24=block+48,x26=block+24,x27=48,x28=raw).items():
        put(s,reg,val)
    visited=[]
    stop=0x3a690c if success else 0x3cbcd8
    for _ in range(3000):
        pc=s.word("pc").evaluate()
        if pc==stop:break
        if pc==0x3cb9f0:
            registers(s,x20=sig,x25=mod)
            # The pinned scalar-gate proof validates its read-only callees and
            # this unique advancing successor for 0<r,s<n.
            s.havoc("checked_pure_range")
            put(s,"pc",0x3cbba4)
            visited.append("admitted scalars")
        elif pc==0x3c7b3c:
            registers(s,x0=group,x1=block+24,x2=scalar,x3=ctx,x24=block+48)
            x.returned(0x3cbbb8,int(success))
            visited.append("inverse")
        else:
            x.step(pc)
    require(visited==["admitted scalars","inverse"],"accepted gate and one original inverse")
    registers(s,pc=stop,sp=x.sp,x24=block+48)
    if success:
        registers(s,x0=raw,x1=48,x2=block+48,x30=0x3cbbf4)
    for i in (0,8,16):
        s.add("entire zero digest descriptor at outgoing cut",cell(s,block+48+i,8),0)
    s.discharged()
    return dict(steps=len(s.steps),claims=len(s.claims),stop=hex(stop))


def cleanse_table(image):
    x=Run(image,0x41f080,32)
    s=x.s
    table=x.object("private_table",0x51010000,1792)
    s.domain.append((table & 63)==0)
    put(s,"x0",table);put(s,"x1",1792)
    for _ in range(1000):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,**x.saved)
    for i in range(224):
        s.add("cleansed stack-table word",cell(s,table+8*i,8),0)
    require(all(table.evaluate()+i in x.initialized for i in range(1792)),"complete private table cleanse")
    s.discharged()
    return dict(words=224,bytes=1792,steps=len(s.steps),symbolic_claims=len(s.claims))


def zero_table(image, zva):
    """Original 1792-byte memset on the 64-byte-aligned private exponent table."""
    x=Run(image,0x56c480,32)
    s=x.s
    table=x.object("private_table",0x51010000,1792)
    s.domain.append((table & 63)==0)
    config=s.symbol("dczid_el0",4 if zva else 3)
    s.domain.append((config&31)==4 if zva else (config&31)!=4)
    put(s,"x0",table);put(s,"x1",0);put(s,"x2",1792)
    cache_lines=[]
    for _ in range(1200):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc in (0x56c518,0x56c544):
            s.add("system instruction PC",s.word("pc"),pc)
            if pc==0x56c518:
                require(int.from_bytes(s.static(pc,4,5),"little")==0xd53b00e5,"DCZID register read")
                put(s,"x5",config)
            else:
                require(zva and int.from_bytes(s.static(pc,4,5),"little")==0xd50b7423,"DC ZVA on permitted 64-byte blocks")
                addr=s.word("x3")
                off=addr.evaluate()-table.evaluate()
                require(off%64==0 and 0<=off<=1792-64,"cache zero outside private table")
                s.add("aligned DC ZVA cache line",addr,table+off)
                for i in range(0,64,8):
                    x.init(table+off+i,s.bv(0))
                cache_lines.append(off)
            put(s,"pc",pc+4);s.steps.append(pc)
        else:
            x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=table,**x.saved)
    require(all(table.evaluate()+i in x.initialized for i in range(1792)),"entire table initialized")
    for i in range(224):
        s.add("initialized private table word",cell(s,table+8*i,8),0)
    s.discharged()
    return dict(bytes=1792,steps=len(s.steps),zva_lines=len(cache_lines),symbolic_claims=len(s.claims))
