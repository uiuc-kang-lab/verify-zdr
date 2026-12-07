"""Follow the returned 32-byte parent seed through the selected AES-256 derivation path."""
from execution import Run,require
from native import cell,put,registers

RESEED=0x4f1ecc
CIPHER,INIT=0x403850,0x403844
DF_INPUT_SITES=(0x4f28f4,0x4f2f94,0x4f302c,0x4f2df4)
CHAIN=(0x4f2e40,0x4f2e6c,0x4f2ea0)


def bind(raw):
    x=Run(raw,RESEED,352);s=x.s;a=s.a
    native_step=s.step
    s.step=lambda pc,allowed:native_step(pc,allowed|{"q1","q2","q3","q4"})
    private=x.object("selected_private_child",0x51002000,256)
    ctr=x.object("AES256_state",0x51004000,176)
    seed=x.object("parent_32",0x51006000,32,False)
    ecb=x.object("child_ECB",0x51008000,8)
    stream=x.object("child_CTR",0x5100a000,8)
    df=x.object("derivation_context",0x5100c000,8)
    x.init(private+0xf0,ctr);x.init(private+0xe0,s.bv(48));x.init(ctr,ecb);x.init(ctr+8,stream)
    x.init(ctr+16,df);x.init(ctr+0x28,s.bv(32));x.init(ctr+0x30,s.bv(1,32))
    def write(addr,val,size):
        for j in range(size):x.init(addr+j,a.extract(8*(size-j)-1,8*(size-j)-8,val))
    def read(addr,size):
        return a.concat([cell(s,addr+j,1) for j in range(size)])
    parent=s.symbol("original_parent_32_bytes",0xcafeddbb,256)
    oldkey=s.symbol("old_AES_key",0xbb00cc,256);v=s.symbol("counter_before_reseed",0xfffd,128)
    write(seed,parent,32);write(ctr+0x34,oldkey,32);write(ctr+0x54,v,16)
    for addr in (0x2010c0,0x201820):
        x.global_at(addr,16,s.bv(int.from_bytes(s.static(addr,16,4),"little"),128))
    require(s.static(0x608680,1,6)==b"\x80","different derivation padding byte")
    x.global_at(0x608680,1,s.bv(128,8))
    for reg,val in dict(x0=private,x1=seed,x2=32,x3=0,x4=0).items():put(s,reg,val)
    old=[s.symbol("old_block_"+str(j),0x111100+j,128) for j in range(3)]
    bcc=[[s.symbol("bcc_"+str(t)+"_"+str(j),0x222200+16*t+j,128) for j in range(3)] for t in range(4)]
    ys=[s.symbol("expanded_block_"+str(j),0x333300+j,128) for j in range(3)]
    header=s.bv((32<<32)+48,64)
    sblocks=[a.concat([header,a.extract(255,192,parent)]),a.extract(191,64,parent),
             a.concat([a.extract(63,0,parent),s.bv(1<<63,64)])]
    original_table=[s.bv(j<<96,128) for j in range(3)]
    df_round=0;expansion=0;calls=[]
    for _ in range(1200):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==CIPHER:
            at=s.word("x30").evaluate();out=s.word("x1");length=s.word("x2");src=s.word("x3")
            if at==0x4f2618:
                registers(s,x0=ecb,x4=48)
                s.add("old ECB key label",read(ctr+0x34,32),oldkey)
                expected=[v+s.bv(j+1,128) for j in range(3)];reply=old
                calls.append("old key on counters 1..3")
            elif at in DF_INPUT_SITES:
                require(df_round<4,"extra derivation compression")
                registers(s,x0=df,x4=48,x1=ctr+0x80,x3=ctr+0x80)
                expected=original_table if df_round==0 else [b^sblocks[df_round-1] for b in bcc[df_round-1]]
                reply=bcc[df_round];df_round+=1;calls.append("BCC "+str(df_round))
            elif at in CHAIN:
                require(expansion<3 and at==CHAIN[expansion] and df_round==4,"wrong derivation expansion order")
                registers(s,x0=ecb,x4=16,x1=ctr+0x80+16*expansion)
                expected=[bcc[3][2] if expansion==0 else ys[expansion-1]]
                reply=[ys[expansion]];expansion+=1;calls.append("expand "+str(expansion))
            else:raise ValueError("unexpected native cipher site "+hex(at))
            for j,want in enumerate(expected):s.add("original AES input "+calls[-1],read(src+16*j,16),want)
            for j,block in enumerate(reply):write(out+16*j,block,16)
            x.init(length,s.bv(16*len(reply),32));x.returned(at,1)
        elif pc==INIT:
            at=s.word("x30").evaluate()
            if at==0x4f2e20:
                require(df_round==4,"derivation key before BCC");registers(s,x0=ecb)
                s.add("BCC pair is expansion key",read(s.word("x3"),32),a.concat(bcc[3][:2]));calls.append("install expansion key")
            else:
                require(at in (0x4f2c4c,0x4f2c6c) and expansion==3,"different final rekey")
                registers(s,x0=ecb if at==0x4f2c4c else stream,x3=ctr+0x34)
                s.add("installed final XOR key",read(ctr+0x34,32),a.concat([old[0]^ys[0],old[1]^ys[1]]))
                s.add("installed final XOR counter",read(ctr+0x54,16),old[2]^ys[2])
                calls.append("install final "+("ECB" if at==0x4f2c4c else "CTR"))
            registers(s,x1=0,x2=0,x4=0);s.add("preserve encryption direction",a.extract(31,0,s.word("x5")),0xffffffff)
            x.returned(at,1)
        else:x.step(pc)
    registers(s,pc=x.lr,x0=1,sp=x.sp,**x.saved)
    s.add("successful reseed key bytes",read(ctr+0x34,32),a.concat([old[0]^ys[0],old[1]^ys[1]]))
    s.add("successful reseed IV bytes",read(ctr+0x54,16),old[2]^ys[2])
    s.discharged()
    return {"calls":calls,"instructions":len(s.steps),"claims":len(s.claims)}
