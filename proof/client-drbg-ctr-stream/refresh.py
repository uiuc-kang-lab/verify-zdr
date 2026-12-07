"""Refresh one ready fetched AES-CTR context with the caller's IV, preserving its key table."""
from execution import Run,require
from native import put,registers,cell
from provider import frame
from stream import interface,field,store


def context(raw,mode,iv_set=None,cached=True):
    # A fetched active EVP cipher with cached widths takes the existing-context
    # path. Direction and provider handle need only be nonzero.

    x=Run(raw,0x403844,768);s=x.s;interface(s)
    ctx=x.object("existing EVP context",0x51010000,192)
    method=x.object("existing fetched cipher",0x51011000,256,False)
    alg=x.object("fetched algorithm",0x51012000,436)
    direction=s.symbol("active encryption direction",1,32);handle=s.symbol("provider handle",0x5101f000)
    typ=s.symbol("fetched origin",0,32);options=s.symbol("EVP flags",0)
    flag=s.symbol("algorithm flags",10 if iv_set is None else int(iv_set)*4,8)
    s.domain.extend([direction!=0,handle!=0,typ!=2,(options&256)==0])
    x.init(ctx,method);x.init(ctx+8,s.bv(0));x.init(ctx+16,direction);x.init(ctx+108,s.bv(16 if cached else 0xffffffff,32))
    x.init(ctx+104,s.bv(32,32));x.init(ctx+112,options);x.init(ctx+176,alg);x.init(ctx+184,method)
    x.init(method+24,typ);x.init(method+120,handle);x.init(method+144,s.bv(0x50da58))
    x.init(alg+64,s.bv(mode,32));x.init(alg+72,s.bv(32));x.init(alg+80,s.bv(16));x.init(alg+108,flag)
    return x,ctx,method,alg,flag


def bind(raw,cached):
    x,ctx,method,alg,flag=context(raw,5,cached=cached);s=x.s
    if not cached:
        x.init(method+12,s.bv(16,32));x.init(method+240,s.bv(0x50e80c))
        for address,width in [(0x201650,16)]+[(0x21be08+j,1) for j in range(6)]:
            data=s.static(address,width,4)
            x.global_at(address,width,s.bv(int.from_bytes(data,"little"),8*width))
    s.domain.append((flag&8)==8)
    iv=x.object("new 16-byte IV",0x51013000,16,False)
    value=s.symbol("arbitrary supplied IV",0xee5533,128);store(x,iv,value,16)
    for reg,val in (("x0",ctx),("x1",0),("x2",0),("x3",0),("x4",iv),("x5",0xffffffff)):put(s,reg,val)
    base=alg.evaluate()
    frame(x,{(ctx.evaluate(),8),((ctx+108).evaluate(),4),(base+108,1),(base+96,8),(base+160,4),(base,16),(base+32,16)})
    calls=[]
    for _ in range(710):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x50da58:
            registers(s,x0=alg,x1=0,x2=0,x3=iv,x4=16,x5=0);calls.append(pc)
        elif pc==0x56c2f0:
            offset=32 if len(calls)==1 else 0
            registers(s,x0=alg+offset,x1=iv,x2=16);calls.append(pc)
        x.step(pc)
    require(calls==[0x50da58,0x56c2f0,0x56c2f0],"different EVP IV refresh")
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    s.add("cached method width after refresh",cell(s,ctx+108,4),16)
    s.add("saved original IV",field(s,x,alg,16),value)
    s.add("active IV",field(s,x,alg+32,16),value)
    s.add("fresh stream offset",cell(s,alg+160,4),0)
    s.add("internal buffer length",cell(s,alg+96,8),0)
    s.add("ready plus encryption flags",cell(s,alg+108,1)&10,10)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),preserved_schedule_bytes=244,actual_memcpy_calls=2,
                active_iv_offset=32,saved_iv_offset=0,entry_cached_iv=cached,final_cached_iv_length=16,buffered_position=0)


def rekey(raw,mode,iv_set):
    from provider import TABLE as ECB_TABLE,table as ecb_table
    from stream import TABLE as CTR_TABLE
    x,ctx,method,alg,flags=context(raw,mode,iv_set);s=x.s;ecb_table(s)
    key=x.object("new caller-owned AES key",0x51013000,32,False)
    s.domain.extend([(flags&32)==0,(flags&4)==int(iv_set)*4])
    tab=ECB_TABLE if mode==1 else CTR_TABLE
    x.init(alg+168,s.bv(tab));x.actual_default(tab,0x4905f0)
    for reg,val in (("x0",ctx),("x1",0),("x2",0),("x3",key),("x4",0),("x5",0xffffffff)):put(s,reg,val)
    base=alg.evaluate()
    frame(x,{(ctx.evaluate(),8),(base+108,1),(base+96,8),(base+160,4)})
    calls=[]
    for _ in range(350):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x50da58:
            registers(s,x0=alg,x1=key,x2=32,x3=0,x4=0,x5=0);calls.append(pc)
        elif pc==0x4905f0:
            registers(s,x0=alg,x1=key,x2=32)
            s.add("active encryption for the physical installer",cell(s,alg+108,1)&2,2)
            s.add("preserved AES mode",cell(s,alg+64,4),mode)
            # The separately replayed physical theorem installs the key and
            # mode callbacks beyond these wrapper write offsets.
            x.returned(0x50db8c,1);calls.append(pc);continue
        x.step(pc)
    require(calls==[0x50da58,0x4905f0],"different physical rekey route")
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    s.add("new key is marked usable",cell(s,alg+108,1)&10,10)
    s.add("empty stream offset",cell(s,alg+160,4),0)
    s.add("empty block buffer",cell(s,alg+96,8),0)
    s.discharged()
    return dict(mode=mode,previous_iv_set=iv_set,instructions=len(s.steps),claims=len(s.claims),
                raw_key_bytes=32,physical_install_pc="0x4905f0",key_set_on_return=True)
