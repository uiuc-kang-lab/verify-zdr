"""The selected native instantiation with the measured seed and personalization widths."""
from execution import Run,require
from native import put,registers,cell

ENTRY,UPDATE,INIT,CIPHER=0x4f1cf8,0x4f240c,0x403844,0x403850
PERS=0x305898
DEFAULT=b"OpenSSL NIST SP 800-90A DRBG\0"
BCC=(0x4f28f4,0x4f2f94,0x4f302c,0x4f302c,0x4f2f94,0x4f302c,0x4f2df4)
EXPAND=(0x4f2e40,0x4f2e6c,0x4f2ea0)


def read(x,p,n):
    return x.s.a.concat([cell(x.s,p+j,1) for j in range(n)])


def write(x,p,v,n):
    for j in range(n):x.init(p+j,x.s.a.extract(8*(n-j)-1,8*(n-j-1),v))


def run(raw,public_personal=True,fail=None):
    x=Run(raw,ENTRY,352);s=x.s;a=s.a
    lift=s.step
    s.step=lambda pc,r:lift(pc,r|{"q1","q2","q3","q4"})
    child=x.object("child",0x51002000,256)
    st=x.object("CTR state",0x51004000,176)
    ec=x.object("ECB context",0x51006000,8);ct=x.object("CTR context",0x51008000,8)
    df=x.object("DF context",0x5100a000,8)
    seed=x.object("48 parent bytes",0x5100c000,48,False)
    seedval=s.symbol("arbitrary original parent seed",0xcabed,384)
    write(x,seed,seedval,48)
    if public_personal:
        require(s.static(PERS,29,4)==DEFAULT,"different built-in personalization")
        personal=s.bv(PERS);per=s.bv(int.from_bytes(DEFAULT,"big"),232)
        # musl's short unaligned copy may issue overlapping loads within the
        # 29-byte object. Bind each loaded width to its original image bytes.
        for i in range(29):
            for n in (1,2,4,8,16):
                if i+n<=29:x.global_at(PERS+i,n,s.bv(int.from_bytes(DEFAULT[i:i+n],"little"),8*n))
    else:
        personal=x.object("29 personalization bytes",0x5100e000,29,False)
        per=s.symbol("arbitrary 29-byte personalization",0x774411,232);write(x,personal,per,29)
    x.init(child+240,st);x.init(child+224,s.bv(48));x.init(st,ec);x.init(st+8,ct);x.init(st+16,df)
    x.init(st+40,s.bv(32));x.init(st+48,s.bv(1,32))
    # Explicitly allow pre-existing nonzero raw K and V. The first install
    # is required to overwrite both before examining any seed material.
    previous_key=s.symbol("previous untrusted raw key state",123,256)
    previous_v=s.symbol("previous untrusted raw counter state",23,128)
    write(x,st+52,previous_key,32);write(x,st+84,previous_v,16)
    for addr in (0x2010c0,0x201820):
        x.global_at(addr,16,s.bv(int.from_bytes(s.static(addr,16,4),"little"),128))
    require(s.static(0x608680,1,6)==b"\x80","different DF padding")
    x.global_at(0x608680,1,s.bv(128,8))
    for reg,val in dict(x0=child,x1=0 if fail=="null entropy" else seed,x2=48,x3=0,x4=0,x5=personal,x6=29).items():
        put(s,reg,val)
    zero=[s.symbol("AES zero key counter "+str(j),331+j,128) for j in (1,2,3)]
    bcc=[[s.symbol(f"BCC stage {i} lane {j}",0x223300+3*i+j,128) for j in range(3)] for i in range(7)]
    expanded=[s.symbol("expanded "+str(j),0x553300+j,128) for j in range(3)]
    def octets(v,n):return [a.extract(8*(n-j)-1,8*(n-j-1),v) for j in range(n)]
    input_data=octets(s.bv(77,32),4)+octets(s.bv(48,32),4)+octets(seedval,48)+octets(per,29)
    padded=input_data+[s.bv(128,8)]+[s.bv(0,8)]*10
    require(len(padded)==96,"DF input width")
    data=[a.concat(padded[j:j+16]) for j in range(0,96,16)]
    newkey=a.concat([zero[0]^expanded[0],zero[1]^expanded[1]])
    newv=zero[2]^expanded[2]
    calls=[];batches=0;chain=0;seen_update=False
    for _ in range(1900):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==UPDATE:
            registers(s,x0=child,x1=seed,x2=48,x3=personal,x4=29,x5=0,x6=0,x30=x.lr)
            s.add("old key zero at initial state update",read(x,st+52,32),0)
            s.add("first big endian counter supplied to update",read(x,st+84,16),1);seen_update=True
        if pc==INIT:
            at=s.word("x30").evaluate()
            if at==0x4f1d60:
                registers(s,x0=ec,x3=st+52)
                s.add("initial ECB key is all zero",read(x,st+52,32),0)
                s.add("initial raw V is all zero",read(x,st+84,16),0)
                name="install zero ECB key"
            elif at==0x4f2e20:
                registers(s,x0=ec,x3=st+128)
                s.add("three-lane terminal compression produces expansion key",read(x,st+128,32),a.concat(bcc[-1][:2]))
                name="install expansion key"
            else:
                require(at in (0x4f2c4c,0x4f2c6c),"unknown final EVP callback")
                registers(s,x0=ec if at==0x4f2c4c else ct,x3=st+52)
                s.add("prepared joint initial raw key",read(x,st+52,32),newkey)
                s.add("prepared initial V",read(x,st+84,16),newv)
                name="install final "+("ECB" if at==0x4f2c4c else "CTR")
            registers(s,x1=0,x2=0,x4=0);s.add("existing encryption direction",a.extract(31,0,s.word("x5")),0xffffffff)
            calls.append(name);x.returned(at,int(fail!=name));continue
        if pc==CIPHER:
            at=s.word("x30").evaluate();o=s.word("x1");ln=s.word("x2");src=s.word("x3")
            if at==0x4f2618:
                registers(s,x0=ec,x1=x.sp-208,x2=x.sp-108,x3=x.sp-160,x4=48);expected=[s.bv(i,128) for i in (1,2,3)];answers=zero
                name="zero-key counters"
            elif at in BCC:
                require(batches<7 and at==BCC[batches],"different BCC input order")
                length_offset=(100,280,276,276,280,276,100)[batches]
                registers(s,x0=df,x1=st+128,x2=x.sp-length_offset,x3=st+128,x4=48)
                expected=([s.bv(j<<96,128) for j in range(3)] if batches==0
                          else [y^data[batches-1] for y in bcc[batches-1]])
                answers=bcc[batches];batches+=1;name="BCC "+str(batches)
            else:
                require(chain<3 and at==EXPAND[chain] and batches==7,"different expansion chain")
                registers(s,x0=ec,x1=st+128+16*chain,x2=x.sp-104,x3=st+(160,128,144)[chain],x4=16)
                expected=[bcc[-1][2] if chain==0 else expanded[chain-1]]
                answers=[expanded[chain]];chain+=1;name="expand "+str(chain)
            for j,value in enumerate(expected):s.add("initial "+name+" input lane "+str(j),read(x,src+16*j,16),value)
            calls.append(name)
            if name!=fail:
                for j,val in enumerate(answers):write(x,o+16*j,val,16)
                x.init(ln,s.bv(16*len(answers),32))
            else:
                # A failed returning provider operation may have changed both
                # caller-owned destinations before reporting the failure.
                for j in range(len(answers)):
                    write(x,o+16*j,s.symbol(name+" failed output "+str(j),0x123456+j,128),16)
                x.init(ln,s.symbol(name+" failed length",13,32))
            x.returned(at,int(name!=fail));continue
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=int(fail is None),**x.saved)
    full=["install zero ECB key","zero-key counters"]+["BCC "+str(i) for i in range(1,8)]+["install expansion key"]+[
            "expand 1","expand 2","expand 3","install final ECB","install final CTR"]
    expected=[] if fail=="null entropy" else full[:full.index(fail)+1] if fail else full
    require(calls==expected,"wrong instantiation path "+repr(calls))
    require(seen_update==(fail not in ("null entropy","install zero ECB key")),"wrong initial update status")
    if not fail:
        s.add("returned raw initial key",read(x,st+52,32),newkey);s.add("returned raw initial counter",read(x,st+84,16),newv)
    s.discharged()
    return dict(calls=calls,steps=len(s.steps),claims=len(s.claims),returned=int(not fail),bcc_batches=batches,
                parent_seed_bytes=48,nonce_bytes=0,personalization_bytes=29,linked_personalization=public_personal)
