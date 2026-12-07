"""Constructor slots, fixed AES derivation key and attached initial seed semantics."""
import hashlib
from execution import Run,require
from native import cell,put,registers
from instance import INIT,PERS,DEFAULT,ENTRY,read,write

NEW=0x402ee0
PUBLIC_KEY=0x3058b5
CAP=(1<<31)-1


def vector_literals(x,addresses):
    s=x.s
    for addr in addresses:x.global_at(addr,16,s.bv(int.from_bytes(s.static(addr,16,4),"little"),128))


def duplicate(x,pc,reg,word,original):
    s=x.s
    require(s.static(pc,4,5)==bytes.fromhex(original),"changed DUP integer-to-vector width")
    s.add("original DUP address",s.word("pc"),pc)
    val=s.word(word);put(s,reg,s.a.concat([val,val]));put(s,"pc",pc+4);s.steps.append(pc)


def constructor(raw):
    x=Run(raw,0x4f0b2c,176);s=x.s
    child=x.object("new common child",0x51002000,288)
    for _ in range(78):
        pc=s.word("pc").evaluate()
        if pc==0x4f05a0:break
        if pc==0x429784:
            registers(s,x0=288);x.returned(0x4f0588,child)
        else:x.step(pc)
    registers(s,pc=0x4f05a0)
    for off,expected in ((16,ENTRY),(32,0x4f1ecc),(40,0x4f1fa8)):
        s.add("original constructor algorithm callback "+str(off),cell(s,child+off,8),expected)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),instantiate_offset=16,reseed_offset=32,generate_offset=40)


def allocate_state(raw):
    x=Run(raw,0x4f1c7c,32);s=x.s
    lift=s.step;s.step=lambda pc,r:lift(pc,r|{"q1","q2"})
    child=x.object("child",0x51002000,288);st=x.object("allocated CTR state",0x51004000,176)
    put(s,"x0",child);vector_literals(x,(0x201700,0x201110))
    for _ in range(64):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x429784:
            registers(s,x0=176)
            for off in range(0,176,16):x.init(st+off,s.bv(0,128))
            x.returned(0x4f1ca0,st)
        elif pc==0x4f1cb8:duplicate(x,pc,"q2","x11","620d084e")
        else:x.step(pc)
    registers(s,pc=x.lr,x0=1,sp=x.sp,**x.saved)
    s.add("attached algorithm",cell(s,child+240,8),st);s.add("default DF enabled",cell(s,st+48,4),1)
    for off in (0,8,16):s.add("no prior EVP instance",cell(s,st+off,8),0)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),allocation_bytes=176,default_df=True,child_state_offset=240)


def configure(raw,fresh):
    x=Run(raw,0x4f3634,48);s=x.s
    lift=s.step;s.step=lambda pc,r:lift(pc,r|{"q1"})
    child=x.object("child",0x51002000,288);st=x.object("algorithm",0x51004000,176)
    contexts=[x.object(label,0x51006000+0x2000*j,192) for j,label in enumerate(("ECB context","CTR context","DF context"))]
    em=x.object("fetched ECB method",0x5100c000,256,False);cm=x.object("fetched CTR method",0x5100e000,256,False)
    x.init(child+240,st);x.init(st+24,em);x.init(st+32,cm);x.init(st+48,s.bv(1,32));x.init(cm+8,s.bv(32,32))
    for j,ctx in enumerate(contexts):x.init(st+8*j,s.bv(0) if fresh&(1<<j) else ctx)
    put(s,"x19",child);vector_literals(x,(0x201540,))
    require(s.static(PUBLIC_KEY,32,4)==bytes(range(32)),"different linked fixed BCC key bytes")
    allocated=[];inits=[]
    for _ in range(95):
        pc=s.word("pc").evaluate()
        if pc==0x4f3514:break
        if pc==NEW:
            j={0x4f365c:0,0x4f36b4:1,0x4f372c:2}[s.word("x30").evaluate()]
            allocated.append(j);x.returned(s.word("x30").evaluate(),contexts[j])
        elif pc==INIT:
            j=len(inits)
            registers(s,x0=contexts[j],x1=cm if j==1 else em,x2=0,x3=PUBLIC_KEY if j==2 else 0,x4=0,x5=1)
            at=(0x4f36e4,0x4f3704,0x4f3750)[j];inits.append(hex(at-4));x.returned(at,1)
        elif pc==0x4f3770:duplicate(x,pc,"q1","x10","410d084e")
        else:x.step(pc)
    require(allocated==[j for j in range(3) if fresh&(1<<j)] and len(inits)==3,"different instance configuration")
    registers(s,pc=0x4f3514,x19=child)
    for j,ctx in enumerate(contexts):s.add("configured EVP at offset "+str(8*j),cell(s,st+8*j,8),ctx)
    for off,n,w in ((40,32,8),(48,1,4)):s.add("selected algorithm width/DF",cell(s,st+off,w),n)
    for off,n,w in ((120,256,4),(128,65536,8),(136,32,8),(144,CAP,8),(152,16,8),(160,CAP,8),
                    (168,CAP,8),(176,CAP,8),(224,48,8)):
        s.add("configured child field "+str(off),cell(s,child+off,w),n)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),allocations=allocated,init_calls=inits,
                fixed_df_key_sha256=hashlib.sha256(bytes(range(32))).hexdigest())


def common(raw,failed=False):
    x=Run(raw,0x4ef8a4,368);s=x.s
    child=x.object("new child",0x51002000,288);parent=x.object("live parent",0x51004000,288)
    seed=x.object("fresh secure entropy allocation",0x51006000,48,live=False);s.domain.append((seed&7)==0)
    val=s.symbol("actual parent input bytes",1234,384);epoch=s.symbol("incoming reseed generation",1,32)
    now=s.symbol("successful clock seconds",1200)
    strength=s.symbol("requested strength",256,32);s.domain.append(s.a.bvule(strength,s.bv(256,32)))
    for off,v in ((16,s.bv(ENTRY)),(48,parent),(64,s.bv(0x4ef3d4)),(72,s.bv(0x4ef3dc)),(88,s.bv(0)),(96,s.bv(0x4ef3e0)),
                  (104,s.bv(0x4ef7ec)),(120,s.bv(256,32)),(136,s.bv(32)),(144,s.bv(CAP)),(152,s.bv(16)),
                  (160,s.bv(CAP)),(168,s.bv(CAP)),(208,epoch),(232,s.bv(0,32))):x.init(child+off,v)
    x.init(parent+120,s.bv(256,32))
    x.actual_default(0x607dc8,0x429b48)
    for reg,v in dict(x0=child,x1=s.a.zx(32,strength),x2=0,x3=0,x4=0).items():put(s,reg,v)
    calls=[]
    for _ in range(460):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x4efd84:
            registers(s,x0=child,x1=x.sp-96,x2=384,x3=48,x4=2*CAP,x5=0)
            calls.append("combined parent input");x.step(pc)
        elif pc==0x4f0768:
            registers(s,x0=child,x1=x.sp-96-80+4)
            x.init(s.word("x1"),s.bv(256,32));x.returned(0x4efdd0,1)
        elif pc==0x4ef3e0:
            registers(s,x0=parent,x1=x.sp-96,x2=384,x3=48,x4=2*CAP,x5=0,x6=x.sp-96-80+8,x7=8)
            s.add("same child at get_seed",cell(s,s.word("x6"),8),child);x.step(pc)
        elif pc==0x429ddc:
            registers(s,x0=48);x.live.add("fresh secure entropy allocation")
            calls.append("allocate 48");x.returned(0x4ef438,seed)
        elif pc==0x4ef4cc:
            registers(s,x0=parent,x1=seed,x2=48,x3=256,x4=0,x5=x.sp-96-80-64+24,x6=8)
            s.add("parent address in its own generation additional input",cell(s,s.word("x5"),8),parent)
            write(x,seed,val,48);calls.append("parent generate 48");x.returned(0x4ef460,1)
        elif pc==ENTRY:
            registers(s,x0=child,x1=seed,x2=48,x3=0,x4=0,x5=PERS,x6=29)
            s.add("identical original entropy in algorithm",read(x,seed,48),val)
            calls.append("instantiate");x.returned(0x4efb0c,int(not failed))
        elif pc==0x560a74:
            registers(s,x0=seed)
            s.add("complete input is cleared before free",read(x,seed,48),0)
            calls.append("release cleared 48");x.live.remove("fresh secure entropy allocation");x.returned(0x4eff64)
        elif pc==0x56ff38:
            registers(s,x0=0,x1=x.sp-96-48+32)
            x.init(s.word("x1"),now);x.init(s.word("x1")+8,s.symbol("clock ns",10))
            calls.append("clock_gettime");x.returned(0x570298,0)
        elif pc in (0x3e9cec,0x3e9de0,0x3e9ee0):
            x.returned(s.word("x30").evaluate())
        else:x.step(pc)
    registers(s,pc=x.lr,x0=int(not failed),sp=x.sp,**x.saved)
    s.add("returned common state",cell(s,child+232,4),2 if failed else 1)
    if not failed:
        next_epoch=s.a.ite(epoch==0,s.bv(0,32),s.a.ite(epoch==0xffffffff,s.bv(1,32),epoch+1))
        s.add("first generation count",cell(s,child+184,4),1);s.add("recorded time",cell(s,child+192,8),now)
        s.add("committed instantiate epoch",cell(s,child+208,4),next_epoch)
    require(calls==["combined parent input","allocate 48","parent generate 48","instantiate","release cleared 48"]+([] if failed else ["clock_gettime"]),
            "wrong returning instantiation sequence")
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),calls=calls,returned=int(not failed),
                requested_entropy_bits=384,parent_generate_strength=256,parent_additional_input_bytes=8,entropy_len=48,explicit_nonce_len=0,default_personalization=DEFAULT.hex())
