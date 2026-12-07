"""Bind the original provider call/return and the 244-byte in-context key schedule."""
from execution import Run, require
from native import cell, put, registers
from machine_aes import ECB, EXPAND

METHOD, TABLE, CAPS = 0x5c3948, 0x5c69a0, 0x609528
BLOCK_UPDATE, HW_ECB = 0x50dc44, 0x511848


def table(s):
    pairs = []
    for i in range(17):
        raw=s.static(METHOD+16*i,16,6)
        pairs.append(tuple(int.from_bytes(raw[j:j+8],"little") for j in (0,8)))
    require(pairs[-1]==(0,0) and dict(pairs)[4]==BLOCK_UPDATE,"original AES-256-ECB update method")
    require(int.from_bytes(s.static(TABLE,8,6),"little")==0x4905f0 and
            int.from_bytes(s.static(TABLE+8,8,6),"little")==HW_ECB,"original hardware ECB table")


def frame(x, writable):
    """Keep input/output ciphertext and round-key bytes outside wrapper stores."""
    original = x.s.step
    def step(pc, allowed):
        inst = original(pc, allowed)
        for mem, _ in inst.getStoreAccess():
            addr, n = mem.getAddress(), mem.getSize()
            if x.stack.evaluate() <= addr and addr+n <= x.sp.evaluate():
                continue
            require((addr,n) in writable, "unexpected wrapper store outside its frame")
        return inst
    x.s.step = step


def update(raw,n,alias):
    x=Run(raw,0x403850,208);s=x.s;table(s)
    ctx=x.object("EVP context",0x51010000,184)
    meth=x.object("fetched AES-256-ECB",0x51011000,168,False)
    alg=x.object("ready ECB provider",0x51012000,436)
    count=x.object("caller result length",0x51013000,4)
    src=x.object("input",0x51014000,n,alias)
    dst=src if alias else x.object("output",0x51015000,n)
    direction=s.symbol("enabled EVP encryption",1,32)
    handle=s.symbol("fetched provider pointer",0x51018000)
    s.domain.extend([direction!=0,handle!=0])
    x.init(ctx,meth);x.init(ctx+16,direction);x.init(ctx+176,alg)
    x.init(meth+4,s.bv(16,32));x.init(meth+0x78,handle);x.init(meth+0xa0,s.bv(BLOCK_UPDATE))
    x.init(alg+0x38,s.bv(ECB));x.init(alg+0x58,s.bv(16))
    x.init(alg+0x60,s.bv(0));flags=s.symbol("ready_encrypt_flags",0x0a,8)
    s.domain.append((flags & 10)==10);x.init(alg+0x6c,flags);x.init(alg+0x70,s.bv(0,32))
    x.init(alg+0xa8,s.bv(TABLE));x.init(alg+0xb0,alg+0xc0)
    x.actual_default(TABLE+8,HW_ECB)
    for reg,v in (("x0",ctx),("x1",dst),("x2",count),("x3",src),("x4",n)):put(s,reg,v)
    frame(x,{(count.evaluate(),4)})
    calls=[]
    for _ in range(220):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==BLOCK_UPDATE:registers(s,x0=alg,x1=dst,x3=n+16,x4=src,x5=n);calls.append(pc)
        if pc==HW_ECB:registers(s,x0=alg,x1=dst,x2=src,x3=n);calls.append(pc)
        if pc==ECB:
            registers(s,x0=src,x1=dst,x2=n,x3=alg+0xc0,x4=1)
            calls.append(pc);x.returned(0x51189c);continue
        x.step(pc)
    require(calls==[BLOCK_UPDATE,HW_ECB,ECB],"native provider call order")
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    s.add("complete returned EVP output length",cell(s,count,4),n)
    s.add("empty provider byte buffer",cell(s,alg+0x60,8),0)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),calls=[hex(c) for c in calls],returned=n)


def install(raw,mode,fast):
    x=Run(raw,0x4905f0,64);s=x.s;table(s)
    alg=x.object("key-owning algorithm context",0x51012000,436)
    key=x.object("32 original key bytes",0x51013000,32,False)
    x.init(alg+0x40,s.bv(mode,32))
    flags=s.symbol("encryption mode flags",2,8);s.domain.append((flags&2)==2);x.init(alg+0x6c,flags)
    caps=s.symbol("ARM capability vector",4+(65536 if fast else 0),32)
    s.domain.extend([(caps&4)==4,((caps>>16)&1)==int(fast)])
    x.global_at(CAPS,4,caps);x.globals[CAPS+2,1]=False
    x.actual_default(0x5f37a8,ECB)
    for reg,v in (("x0",alg),("x1",key),("x2",32)):put(s,reg,v)
    base=alg.evaluate()
    frame(x,{(base+0xb0,8),(base+0x30,8),(base+0x38,8),(base+0x30,16)})
    calls=[]
    for _ in range(190):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==EXPAND:
            registers(s,x0=key,x1=256,x2=alg+0xc0)
            calls.append(pc);x.returned(0x49070c,0);continue
        x.step(pc)
    require(calls==[EXPAND],"different AES key schedule provider")
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    s.add("installed schedule pointer",cell(s,alg+0xb0,8),alg+0xc0)
    s.add("installed single-block callback",cell(s,alg+0x30,8),0x3f0c40)
    mode_fn=ECB if mode==1 else 0x3f1e20 if fast else 0x3f2860
    s.add("installed mode callback",cell(s,alg+0x38,8),mode_fn);s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),schedule_offset=192,mode_function=hex(mode_fn))


def selected_table(raw,hardware):
    x=Run(raw,0x490578,16);s=x.s;table(s)
    x.actual_default(0x5f3910,CAPS)
    caps=s.symbol("AES feature field",4 if hardware else 0,8)
    s.domain.append((caps&4)==(4 if hardware else 0))
    x.global_at(CAPS,1,caps)
    for _ in range(25):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        x.step(pc)
    answer=TABLE if hardware else 0x5c69b8
    registers(s,pc=x.lr,sp=x.sp,x0=answer,**x.saved);s.discharged()
    return dict(returned_table=hex(answer),instructions=len(s.steps),claims=len(s.claims))
