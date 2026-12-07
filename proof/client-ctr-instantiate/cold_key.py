"""The first rekey of an initialized EVP context may need an uncached key width."""
from execution import require
from native import put,registers,cell
from refresh import context
from provider import frame,table,TABLE as ECB
from stream import TABLE as CTR


def run(raw,mode):
    x,ctx,method,alg,flags=context(raw,mode,False);s=x.s;table(s)
    key=x.object("raw initial key",0x51013000,32,False)
    old=s.symbol("nonpositive key width cache",0,32)
    s.domain.extend([(flags&36)==0,s.a.bvsle(old,s.bv(0,32))])
    x.init(ctx+104,old);x.init(method+240,s.bv(0x50e80c))
    for loc,n in [(0x201650,16)]+[(0x217ae5+j,1) for j in range(7)]+[(0x211d2e+j,1) for j in range(7)]:
        data=s.static(loc,n,4);x.global_at(loc,n,s.bv(int.from_bytes(data,"little"),n*8))
    tab=ECB if mode==1 else CTR
    x.init(alg+168,s.bv(tab));x.actual_default(tab,0x4905f0)
    for reg,v in dict(x0=ctx,x1=0,x2=0,x3=key,x4=0,x5=0xffffffff).items():put(s,reg,v)
    # The in-context width cache is the only extra mutable word relative
    # to the ready 32-byte path in the predecessor.
    base=alg.evaluate();frame(x,{(ctx.evaluate(),8),((ctx+104).evaluate(),4),(base+108,1),(base+96,8),(base+160,4)})
    seen=[]
    for _ in range(900):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x50e80c:
            registers(s,x0=alg);seen.append(pc)
        elif pc==0x50da58:
            registers(s,x0=alg,x1=key,x2=32,x3=0,x4=0,x5=0);seen.append(pc)
        elif pc==0x4905f0:
            registers(s,x0=alg,x1=key,x2=32)
            s.add("hardware key installer mode",cell(s,alg+64,4),mode)
            s.add("hardware encryption installer",cell(s,alg+108,1)&2,2)
            seen.append(pc);x.returned(0x50db8c,1);continue
        x.step(pc)
    registers(s,pc=x.lr,x0=1,sp=x.sp,**x.saved)
    require(seen==[0x50e80c,0x50da58,0x4905f0],"different uncached key installation")
    s.add("cache holds selected width",cell(s,ctx+104,4),32)
    s.add("successful first rekey usable",cell(s,alg+108,1)&10,10)
    s.add("fresh buffered offset",cell(s,alg+160,4),0)
    s.add("fresh block buffer",cell(s,alg+96,8),0)
    s.discharged()
    return dict(mode=mode,instructions=len(s.steps),claims=len(s.claims),prior_key_length_cache="signed <= 0",
                returned_cache_bytes=32,calls=list(map(hex,seen)),returned=1)
