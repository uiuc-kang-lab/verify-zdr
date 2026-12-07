"""Recompose the EVP/stream caller, actual low-word splitting and full-width carry."""
from execution import Run,require
from native import put,registers,cell
from provider import frame
from kernel import BASE,FAST

UPDATE,HW,CARRY,TABLE=0x50e3fc,0x511ad4,0x4379a0,0x5c6a00
METHOD=0x5c4c68
MOD32=1<<32


def field(s,x,base,n):
    return s.a.concat([cell(s,base+i,1) for i in range(n)])


def store(x,p,v,n):
    for i in range(n):
        x.init(p+i,x.s.a.extract(8*(n-i)-1,8*(n-i-1),v))


def interface(s):
    data=s.static(METHOD,272,6)
    pairs=[tuple(int.from_bytes(data[i+j:i+j+8],"little") for j in (0,8)) for i in range(0,len(data),16)]
    require(pairs.count((4,UPDATE))==1 and pairs.count((2,0x50da58))==1 and pairs.count((10,0x50e80c))==1 and pairs[-1]==(0,0),
            "original CTR provider functions")
    require(int.from_bytes(s.static(TABLE,8,6),"little")==0x4905f0 and
            int.from_bytes(s.static(TABLE+8,8,6),"little")==HW,"original ARM CTR table")


def update(raw,blocks,until_wrap,alias):
    n=blocks*16
    x=Run(raw,0x403850,224);s=x.s;interface(s)
    ctx=x.object("EVP context",0x51010000,184)
    method=x.object("fetched CTR",0x51011000,168,False)
    alg=x.object("ready streaming context",0x51012000,436)
    count=x.object("caller length",0x51013000,4)
    src=x.object("input",0x51014000,n,alias)
    dst=src if alias else x.object("output",0x51015000,n)
    enabled=s.symbol("direction",1,32);handle=s.symbol("provider",0x51016000)
    flags=s.symbol("valid encryption flags",10,8);fn=s.symbol("original CTR32 callback",BASE)
    s.domain.extend([enabled!=0,handle!=0,(flags&10)==10,s.a.lor([fn==BASE,fn==FAST])])
    x.init(ctx,method);x.init(ctx+16,enabled);x.init(ctx+176,alg)
    x.init(method+4,s.bv(1,32));x.init(method+0x78,handle);x.init(method+0xa0,s.bv(UPDATE))
    x.init(alg+0x38,fn);x.init(alg+0xb0,alg+0xc0);x.init(alg+0xa8,s.bv(TABLE))
    x.init(alg+0xa0,s.bv(0,32));x.init(alg+0x6c,flags);x.actual_default(TABLE+8,HW)
    iv=alg+32;low0=(MOD32-until_wrap if until_wrap else 17)
    start=s.symbol("arbitrary initial big endian counter",(0x865301<<32)+low0,128)
    low=s.a.extract(31,0,start);s.domain.append(low==low0 if until_wrap else s.a.bvult(low,s.bv(MOD32-blocks,32)))
    store(x,iv,start,16)
    for reg,val in (("x0",ctx),("x1",dst),("x2",count),("x3",src),("x4",n)):put(s,reg,val)
    writable={(count.evaluate(),4),((alg+0xa0).evaluate(),4),((iv+12).evaluate(),4)}
    writable.update((iv.evaluate()+i,1) for i in range(12))
    frame(x,writable)
    batches=[until_wrap,blocks-until_wrap] if 0<until_wrap<blocks else [blocks]
    calls=[];segments=[];done=0
    for _ in range(420):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==UPDATE:
            registers(s,x0=alg,x1=dst,x3=n,x4=src,x5=n);calls.append(pc)
        elif pc==HW:
            registers(s,x0=alg,x1=dst,x2=src,x3=n);calls.append(pc)
        elif pc==CARRY:
            registers(s,x0=src,x1=dst,x2=n,x3=alg+0xc0,x4=iv,x5=alg+16,x7=fn)
            s.add("zero initial buffered position",cell(s,s.word("x6"),4),0);calls.append(pc)
        elif pc==BASE:
            require(len(segments)<len(batches),"extra physical kernel")
            k=batches[len(segments)];segments.append(k)
            registers(s,pc=fn,x0=src+16*done,x1=dst+16*done,x2=k,x3=alg+0xc0,x4=iv)
            actual=field(s,x,iv,16)
            s.add("live segment starting counter",actual,start+done)
            for i in range(k):
                per_lane=s.a.concat([s.a.extract(127,32,actual),s.a.extract(31,0,actual)+i])
                s.add("fixed-prefix CTR32 equals full logical counter",per_lane,start+done+i)
            done+=k;x.returned(0x437a88);continue
        x.step(pc)
    require(calls==[UPDATE,HW,CARRY] and segments==batches and done==blocks,"different native stream call partition")
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    s.add("successful full length",cell(s,count,4),n)
    s.add("next full big endian IV",field(s,x,iv,16),start+blocks)
    s.add("empty final buffered position",cell(s,alg+0xa0,4),0)
    s.discharged()
    return dict(bytes=n,in_place=alias,until_low_wrap=until_wrap or None,batches=batches,instructions=len(s.steps),
                claims=len(s.claims),next_full_counter_increment=blocks)


def selected_table(raw,hardware):
    from provider import CAPS
    x=Run(raw,0x4905c8,16);s=x.s;interface(s)
    x.actual_default(0x5f3910,CAPS)
    caps=s.symbol("ARM capability byte",4 if hardware else 0,8)
    s.domain.append((caps&4)==(4 if hardware else 0))
    x.global_at(CAPS,1,caps)
    for _ in range(16):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        x.step(pc)
    result=TABLE if hardware else 0x5c6a18
    registers(s,pc=x.lr,sp=x.sp,x0=result,**x.saved);s.discharged()
    return dict(hardware=hardware,table=hex(result),instructions=len(s.steps),claims=len(s.claims))
