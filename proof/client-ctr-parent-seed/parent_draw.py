"""Original eight-byte additional-input path from parent drbg_ctr_generate through RET."""
from execution import Run,require
from native import put,registers,cell
from instance import read,write,INIT,CIPHER
from blocks import ENTRY,UPDATE,MOD32,CLASSES

BCC=(0x4f28f4,0x4f2f94,0x4f2df4)
EXP=(0x4f2e40,0x4f2e6c,0x4f2ea0)


def run(raw,case,failed=None):
    x=Run(raw,ENTRY,448);s=x.s;a=s.a
    lift=s.step;s.step=lambda pc,r:lift(pc,r|{"q1","q2","q3","q4"})
    par=x.object("parent",0x51002000,288);st=x.object("parent algorithm",0x51004000,176)
    ec=x.object("parent ECB",0x51006000,8);ct=x.object("parent CTR",0x51008000,8)
    df=x.object("parent DF",0x5100a000,8)
    out=x.object("48 returned seed bytes",0x5100c000,48)
    address=x.object("8 bytes of caller frame holding parent",0x5100e000,8,False)
    x.init(address,par);x.init(par+240,st);x.init(par+224,s.bv(48))
    x.init(st,ec);x.init(st+8,ct);x.init(st+16,df);x.init(st+40,s.bv(32));x.init(st+48,s.bv(1,32))
    k=s.symbol("old raw AES256 key",0x21,256);v=s.symbol("old full counter",0x345,128)
    write(x,st+52,k,32);write(x,st+84,v,16)
    for loc in (0x2010c0,0x201820):
        x.global_at(loc,16,s.bv(int.from_bytes(s.static(loc,16,4),"little"),128))
    require(s.static(0x608680,1,6)==b"\x80","changed DF padding");x.global_at(0x608680,1,s.bv(128,8))
    for reg,val in dict(x0=par,x1=out,x2=48,x3=address,x4=8).items():put(s,reg,val)
    old=[s.symbol("old counter output "+str(j),j+12,128) for j in range(3)]
    bcc=[[s.symbol(f"compression {i} lane {j}",i*17+j+0x315,128) for j in range(3)] for i in range(3)]
    actual_v=(CLASSES[case]-1)%MOD32|(0x74<<64)
    ys=[s.symbol("derived input "+str(j),actual_v^old[2].evaluate() if j==2 else j+14,128) for j in range(3)]
    six=[s.symbol("working counter output "+str(j),0x148+j,128) for j in range(6)]
    working_key=a.concat([old[j]^ys[j] for j in (0,1)]);working_v=old[2]^ys[2]
    next_key=a.concat([six[j+3]^ys[j] for j in (0,1)]);next_v=six[5]^ys[2]
    low=a.extract(31,0,working_v+1)
    s.domain.append(a.bvult(low,s.bv(MOD32-3,32)) if case=="ordinary" else low==CLASSES[case])
    # The pointer integer in memory has little-endian byte order, regardless
    # of the big-endian encoding of the two DF length words.
    little=a.concat([a.extract(8*j+7,8*j,par) for j in range(8)])
    data=[a.concat([s.bv(8,32),s.bv(48,32),little]),s.bv(128<<120,128)]
    plan={"ordinary":[48],"exact boundary":[48],"two then one":[32,16],"one then two":[16,32]}[case]
    calls=[];computes=0;batch=0;chain=0;done=0;segment=0
    for _ in range(1700):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==UPDATE:
            computes+=1
            registers(s,x0=par,x1=address if computes==1 else 0,x2=8 if computes==1 else 1,x3=0,x4=0,x5=0,x6=0)
            s.add("preincrement at exact update",read(x,st+84,16),v+1 if computes==1 else working_v+4)
            if computes==2:
                s.add("same cached 48-byte derivation before sentinel update",read(x,st+128,48),a.concat(ys))
        if pc==INIT:
            at=s.word("x30").evaluate()
            registers(s,x1=0,x2=0)
            s.add("reuse active cipher mode",a.extract(31,0,s.word("x5")),0xffffffff)
            if at==0x4f21d4:
                registers(s,x0=ct,x3=0,x4=st+84);name="load output IV "+str(segment+1)
                s.add("actual working counter at segment start",read(x,st+84,16),working_v+1+done//16)
            elif at==0x4f2e20:
                registers(s,x0=ec,x3=st+128,x4=0);name="set expansion key"
                s.add("final BCC outputs become temporary key",read(x,st+128,32),a.concat(bcc[-1][:2]))
            else:
                require(at in (0x4f2c4c,0x4f2c6c),"unexpected parent rekey")
                regs=ec if at==0x4f2c4c else ct
                registers(s,x0=regs,x3=st+52,x4=0)
                name=("working " if computes==1 else "successor ")+("ECB" if at==0x4f2c4c else "CTR")
                s.add("original "+name+" key",read(x,st+52,32),working_key if computes==1 else next_key)
                s.add("original "+name+" counter",read(x,st+84,16),working_v if computes==1 else next_v)
            calls.append(name);x.returned(at,int(failed!=name));continue
        if pc==CIPHER:
            at=s.word("x30").evaluate()
            if at==0x4f2618:
                registers(s,x0=ec,x1=x.sp-304,x2=x.sp-204,x3=x.sp-256,x4=48)
                name="old counters" if computes==1 else "successor counters"
                expected=[(v+j+1 if computes==1 else working_v+j+4) for j in range(3)]
                answers=old if computes==1 else six[3:];p=s.word("x3")
                s.add("key at "+name,read(x,st+52,32),k if computes==1 else working_key)
            elif at in BCC:
                require(batch<3 and at==BCC[batch],"physical compression order")
                registers(s,x0=df,x1=st+128,x2=x.sp-(196,376,196)[batch],x3=st+128,x4=48)
                name="BCC "+str(batch+1);p=st+128
                expected=[s.bv(j<<96,128) for j in range(3)] if batch==0 else [t^data[batch-1] for t in bcc[batch-1]]
                answers=bcc[batch];batch+=1
            elif at in EXP:
                require(chain<3 and at==EXP[chain] and batch==3,"wrong parent DF expansion")
                p=st+(160,128,144)[chain]
                registers(s,x0=ec,x1=st+128+chain*16,x2=x.sp-200,x3=p,x4=16)
                expected=[bcc[-1][2] if not chain else ys[chain-1]];answers=[ys[chain]]
                name="expand "+str(chain+1);chain+=1
            else:
                require(at==0x4f22b4 and segment<len(plan),"wrong stream call")
                n=plan[segment];p=out+done
                registers(s,x0=ct,x1=p,x2=x.sp-68,x3=p,x4=n)
                name="output segment "+str(segment+1);expected=[s.bv(0,128)]*(n//16);answers=six[done//16:(done+n)//16]
                s.add("preserved working key",read(x,st+52,32),working_key)
                done+=n;segment+=1
                s.add("advanced caller IV",read(x,st+84,16),working_v+1+done//16)
            for j,wanted in enumerate(expected):
                s.add(name+" original input lane "+str(j),read(x,p+16*j,16),wanted)
            dest=s.word("x1");length=s.word("x2")
            for j,reply in enumerate(answers):
                write(x,dest+16*j,reply if failed!=name else s.symbol("partial data "+str(j),1,128),16)
            x.init(length,s.bv(16*len(answers),32) if failed!=name else s.symbol("failed length",1,32))
            calls.append(name);x.returned(at,int(failed!=name));continue
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=int(failed is None),**x.saved)
    sequence=["old counters","BCC 1","BCC 2","BCC 3","set expansion key","expand 1","expand 2","expand 3",
              "working ECB","working CTR"]
    for j in range(len(plan)):sequence+=["load output IV "+str(j+1),"output segment "+str(j+1)]
    sequence+=["successor counters","successor ECB","successor CTR"]
    require(calls==(sequence if failed is None else sequence[:sequence.index(failed)+1]),"native parent return history")
    if failed is None:
        s.add("issued seed octets",read(x,out,48),a.concat(six[:3]))
        s.add("next parent raw key",read(x,st+52,32),next_key)
        s.add("next parent raw counter",read(x,st+84,16),next_v)
        s.add("cached derivation survives both updates",read(x,st+128,48),a.concat(ys))
    s.discharged()
    return dict(steps=len(s.steps),claims=len(s.claims),calls=calls,status=int(failed is None),bytes_submitted_to_stream=done)
