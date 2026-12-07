"""Execute the original seed_get_seed through direct prefix, fallback and publication."""
from execution import Run, require, ERR_NEW, ERR_DEBUG, ERR_SET
from native import cell, put, registers
from bootstrap import GET,SVC,WEAK,CAP,masked,trap
from instance import read,write
from gates import FLAG,FDS,TABLE,path_table

CASES=("modern refusal","all paths absent","device suffix","split device suffix","fourth device suffix")

def joined(raw,case):
    x=Run(raw,GET,1184);s=x.s
    ctx=x.object("source state",0x51002000,16)
    primary=x.object("primary context",0x51004000,288)
    additional=x.object("pointer in caller frame",0x51006000,8,False)
    slot=x.object("caller output slot",0x51008000,8)
    pool=x.object("pool object",0x5100a000,64,live=False)
    buf=x.object("pool data allocation",0x5100c000,48,live=False)
    s.domain.append((buf&15)==0)
    errno=x.object("thread errno",0x5100e000,4)
    x.init(additional,primary)
    old=s.symbol("old unpublished pointer",12)
    x.init(slot,old)
    for r,v in {"x0":ctx,"x1":slot,"x2":384,"x3":48,"x4":2*CAP,"x5":0,"x6":additional,"x7":8}.items():put(s,r,v)
    admitted=case!="modern refusal"
    success=case not in ("modern refusal","all paths absent")
    x.actual_default(WEAK,0)
    x.actual_default(0x607dc8,0x429b48)
    x.global_at(FLAG,1,s.bv(int(admitted),8),True)
    require(s.static(0x608684,4,6)==bytes.fromhex("01000000"),"different default keep-device behavior")
    x.global_at(0x608684,4,s.bv(1,32))
    paths=path_table(s)
    for j in range(4):
        addr=FDS+40*j
        x.global_at(addr,4,s.bv(0xffffffff,32),True)
        for off,n in ((8,8),(8,16),(16,8),(24,4),(32,8)):x.global_at(addr+off,n,s.bv(0,n*8),True)
        a=TABLE+4*j;x.global_at(a,4,s.bv(int.from_bytes(s.static(a,4,4),"little"),32))
    # All data is quantified. Each positive return supplies just its actual prefix.
    tape=s.symbol("ordered 48 source octets",0x123456,384)
    parts=[]
    def append(n,i):
        start=sum(k for _,k in parts)
        require(0<n<=48-start,"bad scheduled positive read")
        v=s.a.extract((48-start)*8-1,(48-start-n)*8,tape)
        write(x,buf+start,v,n);parts.append((i,n))
    calls=0;reads=0;opened=[]
    for _ in range(2000):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x429784:
            registers(s,x0=64);x.live.add("pool object")
            for off in range(0,64,8):x.init(pool+off,s.bv(0))
            x.returned(0x4468b4,pool)
        elif pc==0x429de0:
            registers(s,x0=48);x.live.add("pool data allocation")
            write(x,buf,s.symbol("arbitrary previous buffer bits",9321,384),48)
            x.returned(0x446908,buf)
        elif pc==SVC:
            off=0 if calls==0 else 17
            registers(s,x8=278,x0=buf+off,x1=48-off,x2=0)
            if calls==0:append(17,"Linux getrandom")
            else:require(calls==1,"unexpected direct retry")
            trap(x,17 if calls==0 else 2**64-5);calls+=1
        elif pc==0x560038:x.returned(s.word("x30").evaluate(),errno)
        elif pc==0x560574:
            registers(s,x0=114,x1=1,x2=0);x.returned(0x4f7e04,2**64-1)
        elif pc==0x563308:x.returned(0x4f7e48,0)
        elif pc==0x56bb24:
            where=s.word("x30").evaluate()
            x.returned(where,6 if where==0x4f7e54 else 0)
        elif pc==0x56c7a4:x.returned(0x4f7e64,s.word("x0")+1)
        elif pc==0x56046c:
            j=len(opened);registers(s,x0=paths[j],x1=0)
            opened.append(j)
            failed=case=="all paths absent" or case=="fourth device suffix" and j<3
            x.returned(0x4f8030,2**64-1 if failed else 14+j)
        elif pc==0x5676c4:
            at=s.word("x1")
            for off,n in ((0,8),(8,8),(16,4),(32,8)):x.init(at+off,s.bv(4+off,n*8))
            x.returned(s.word("x30").evaluate(),0)
        elif pc==0x56d33c:
            j=opened[-1];off=sum(n for _,n in parts)
            registers(s,x0=63,x1=14+j,x2=buf+off,x3=48-off)
            # After its first successful short read, device zero returns EIO.
            if case=="split device suffix" and reads==1:
                ret=2**64-5
            else:
                ret=7 if case=="split device suffix" and reads==0 else 48-off
                append(ret,j)
            reads+=1
            x.returned(0x570478,ret)
        elif pc==0x5702b0:x.returned(s.word("x30").evaluate(),0)
        elif pc==0x446eac:
            registers(s,x0=pool,x1=additional,x2=8)
            s.add("mixed source bytes in OS order before address xor",read(x,buf,48),tape)
            x.step(pc)
        elif pc==0x560a74:
            p=s.word("x0")
            if p.evaluate()==buf.evaluate():
                registers(s,x0=buf)
                s.add("all partial-source bytes cleared before free",read(x,buf,48),0)
                x.live.remove("pool data allocation")
            else:registers(s,x0=pool);x.live.remove("pool object")
            x.returned(s.word("x30").evaluate())
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):x.returned(s.word("x30").evaluate())
        else:x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=48 if success else 0,**x.saved)
    s.add("returned pointer publication",cell(s,slot,8),buf if success else old)
    require(("pool data allocation" in x.live)==success and "pool object" not in x.live,"pool lifetime")
    if success:s.add("seed from joined source prefix and real primary address",read(x,buf,48),masked(x,tape,primary))
    required={"modern refusal":[], "all paths absent":[0,1,2,3], "fourth device suffix":[0,1,2,3],
              "device suffix":[0],"split device suffix":[0,1]}[case]
    require(opened==required and calls==2,"different path order across fallback")
    s.discharged()
    return dict(publication=success,parts=parts,opened=opened,device_read_calls=reads,direct_calls=calls,
                instructions=len(s.steps),claims=len(s.claims))
