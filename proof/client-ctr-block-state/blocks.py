"""Symbolic execution of the selected no-additional-input AES-256 generation and update."""
from execution import Run, require
from native import cell,put,registers

ENTRY=0x4f1fa8
UPDATE=0x4f240c
INIT=0x403844
CIPHER=0x403850
MOD32=1<<32
CLASSES={"ordinary":7,"exact boundary":MOD32-3,"two then one":MOD32-2,"one then two":MOD32-1}


def generation(image,case,df=True,failure=None):
    x=Run(image,ENTRY,336)
    s=x.s;a=s.a
    # The update uses Q1 to stage its second counter. All native memory accesses
    # still go through the original mapped-region and initialized-byte checks.
    native_step=s.step
    s.step=lambda pc,regs:native_step(pc,regs|{"q1"})
    priv=x.object("valid_initialized_DRBG",0x51002000,256)
    ctr=x.object("CTR_state",0x51004000,128)
    ecb=x.object("ECB_context",0x51006000,8)
    stream=x.object("CTR_cipher_context",0x51008000,8)
    out=x.object("caller_output",0x5100a000,48)
    x.init(priv+0xf0,ctr);x.init(ctr,ecb);x.init(ctr+8,stream)
    x.init(ctr+0x28,s.bv(32));x.init(ctr+0x30,s.bv(int(df),32))
    v=s.symbol("original_big_endian_V",(0xbb<<64)+((CLASSES[case]-1)%MOD32),128)
    initial=s.symbol("original_AES256_key",0xabad0931,256)
    def write_block(p,val,n):
        for i in range(n):
            x.init(p+i,a.extract(8*(n-i)-1,8*(n-i-1),val))
    def read_block(p,n):
        return a.concat([cell(s,p+j,1) for j in range(n)])
    write_block(ctr+0x34,initial,32);write_block(ctr+0x54,v,16)
    low=a.extract(31,0,v+s.bv(1,128))
    s.domain.append(a.bvult(low,s.bv(MOD32-3,32)) if case=="ordinary" else low==CLASSES[case])
    for reg,val in dict(x0=priv,x1=out,x2=48,x3=0,x4=0).items():put(s,reg,val)
    # Each Ei is an unconstrained 128-bit result for the checked (K,V+i).
    # This proves routing for *any* block function; permutation support is a
    # separate theorem for an injective block function.
    blocks=[s.symbol("AES_old_key_counter_plus_"+str(i+1),0xaedefda100+i,128) for i in range(6)]
    plan={"ordinary":[48],"exact boundary":[48],"two then one":[32,16],"one then two":[16,32]}[case]
    processed=0;calls=[];segment=0
    def expect_key():
        s.add("original key storage",read_block(ctr+0x34,32),initial)
    def expect_v(pointer,step):
        s.add("full big-endian counter block",read_block(pointer,16),v+s.bv(step,128))
    def reply(at,ok):
        x.returned(at,1 if ok else 0)
    for _ in range(810):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==INIT:
            at=s.word("x30").evaluate()
            if at==0x4f21d4:
                registers(s,x0=stream,x1=0,x2=0,x3=0,x4=ctr+0x54)
                s.add("reuse encryption direction",a.extract(31,0,s.word("x5")),0xffffffff)
                expect_v(ctr+0x54,1+processed//16);expect_key()
                calls.append("load IV"); reply(at,failure!="IV setup")
            else:
                require(at in (0x4f2c4c,0x4f2c6c),"unknown native rekey site")
                which="ECB" if at==0x4f2c4c else "CTR"
                registers(s,x0=ecb if which=="ECB" else stream,x1=0,x2=0,x3=ctr+0x34,x4=0)
                s.add("reuse encryption direction",a.extract(31,0,s.word("x5")),0xffffffff)
                s.add("new key passed to context",read_block(ctr+0x34,32),a.concat(blocks[3:5]))
                s.add("new V installed",read_block(ctr+0x54,16),blocks[5])
                calls.append("rekey "+which);reply(at,failure!="rekey "+which)
        elif pc==CIPHER:
            at=s.word("x30").evaluate()
            if at==0x4f22b4:
                require(segment<len(plan),"extra CTR request")
                n=plan[segment];segment+=1
                registers(s,x0=stream,x1=out+processed,x2=x.sp-96+28,x3=out+processed,x4=n)
                s.add("zero CTR plaintext",read_block(out+processed,n),0)
                expect_key();expect_v(ctr+0x54,1+(processed+n)//16)
                calls.append("CTR "+str(n))
                if failure!="output update":
                    for offset in range(0,n,16):write_block(out+processed+offset,blocks[(processed+offset)//16],16)
                    x.init(x.sp-96+28,s.bv(n-1 if failure=="short output" else n,32))
                processed+=n;reply(at,failure!="output update")
            else:
                require(at==0x4f2618,"unexpected EVP cipher update")
                registers(s,x0=ecb,x1=x.sp-336+32,x2=x.sp-336+0x90-12,
                          x3=x.sp-336+0x90-64,x4=48)
                require(processed==48,"state updated before full output")
                expect_key()
                for j in range(3):expect_v(x.sp-336+0x90-64+16*j,4+j)
                calls.append("ECB 48")
                if failure!="state update":
                    for j in range(3):write_block(x.sp-336+32+16*j,blocks[j+3],16)
                    x.init(x.sp-336+0x90-12,s.bv(47 if failure=="short update" else 48,32))
                reply(at,failure!="state update")
        else:x.step(pc)
    registers(s,pc=x.lr,x0=int(failure is None),sp=x.sp,**x.saved)
    expected=[]
    for n in plan:expected+=["load IV","CTR "+str(n)]
    expected+=["ECB 48","rekey ECB","rekey CTR"]
    if failure:
        stop={"IV setup":"load IV","output update":"CTR "+str(plan[0]),"short output":"CTR "+str(plan[0]),
              "state update":"ECB 48","short update":"ECB 48","rekey ECB":"rekey ECB","rekey CTR":"rekey CTR"}[failure]
        expected=expected[:expected.index(stop)+1]
    require(calls==expected,"original generation and rekey call order")
    if failure is None:
        for j in range(3):s.add("caller output AES block",read_block(out+16*j,16),blocks[j])
        s.add("next key",read_block(ctr+0x34,32),a.concat(blocks[3:5]))
        s.add("next counter",read_block(ctr+0x54,16),blocks[5])
    s.discharged()
    return dict(calls=calls,steps=len(s.steps),claims=len(s.claims),native_status=int(failure is None))


def constructor_slot(image):
    x=Run(image,0x4f0b2c,128)
    s=x.s
    obj=x.object("allocated_provider_DRBG",0x51002000,288)
    for _ in range(90):
        pc=s.word("pc").evaluate()
        if pc==0x4f05a0:break
        if pc==0x46ea48:x.returned(0x4f0570,1)
        elif pc==0x429784:
            registers(s,x0=288)
            x.returned(0x4f0588,obj)
        else:x.step(pc)
    registers(s,pc=0x4f05a0,x20=obj)
    s.add("installed original 48-byte algorithm callback",cell(s,obj+40,8),ENTRY)
    s.discharged()
    return dict(store="0x4f059c",slot=40,target=hex(ENTRY),steps=len(s.steps),claims=len(s.claims))


def common(image,ok,locked):
    from execution import ERR_NEW,ERR_DEBUG,ERR_SET
    x=Run(image,0x4ef724,96)
    s=x.s
    obj=x.object("live_provider_DRBG",0x51002000,288)
    buf=x.object("provider_output",0x51004000,48)
    lock=x.object("optional_provider_lock",0x51005000,8,False)
    n=s.symbol("generation_counter",8,32)
    x.init(obj+40,s.bv(ENTRY));x.init(obj+184,n);x.init(obj+232,s.bv(1,32))
    x.init(obj,lock if locked else s.bv(0))
    for off,reg in ((0,29),(8,30),(16,28),(24,27),(32,26),(40,25),(48,24),
                    (56,23),(64,22),(72,21),(80,20),(88,19)):
        x.init(x.stack+off,x.lr if reg==30 else x.saved["x"+str(reg)])
    for reg,value in dict(sp=x.stack,x19=obj,x23=buf,x20=48,x21=0,x22=0).items():put(s,reg,value)
    calls=[]
    for _ in range(90):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==ENTRY:
            registers(s,pc=ENTRY,x0=obj,x1=buf,x2=48,x3=0,x4=0)
            x.returned(0x4ef740,int(ok));calls.append("generate")
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
            ret={ERR_NEW:0x4ef764,ERR_DEBUG:0x4ef77c,ERR_SET:0x4ef7b4}[pc]
            x.returned(ret);calls.append("error")
        elif pc==0x434258:
            registers(s,pc=pc,x0=lock);x.returned(0x4ef7cc);calls.append("unlock")
        else:x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=int(ok),**x.saved)
    s.add("provider generation count",cell(s,obj+184,4),n+int(ok))
    s.add("provider ready or error state",cell(s,obj+232,4),1 if ok else 2)
    require(calls==["generate"]+([] if ok else ["error"]*3)+(["unlock"] if locked else []),"provider return sequence")
    s.discharged()
    return dict(status=int(ok),ready_state=1 if ok else 2,steps=len(s.steps),claims=len(s.claims))
