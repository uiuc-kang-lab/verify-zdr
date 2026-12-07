"""Prove the range-sampler comparison on the bytes of the selected prime."""
from trace import Run,L,MOD,P,EXIT
from layout import initialize,abi
from machine import constant,Value,lit
from words import solve,conjunction,sym,MASK

def verify(solver,code,pcs):
    modulus=[(P>>(64*i))&MASK for i in range(6)]
    # Partition the six-limb case by the most significant different word.
    cases=[(width,None,0) for width in range(7)]
    for i,v in enumerate(modulus):
        cases += [(6,i,d) for d in (-1,1) if 0<=v+d<=MASK]
    classes=[];six=[];decls=[sym(f'w{i}') for i in range(6)]
    for width,index,direction in cases:
        m=Run(code);initialize(m)
        for obj,ptr,w in [(L,0x310000,width),(MOD,0x320000,6)]:
            m.store(obj,constant(ptr));m.store(obj+8,constant(w,32));m.store(obj+16,constant(0,32))
        sample=modulus.copy();facts=[]
        if width==6:
            for i,v in enumerate(modulus):
                if i==index:
                    sample[i]+=direction
                    facts.append(f'({"bvult" if direction<0 else "bvugt"} w{i} {lit(v,64)})')
                elif index is None or i>index:facts.append(f'(= w{i} {lit(v,64)})')
            six.append(conjunction(facts))
        for i in range(6):
            if i<width:m.store(0x310000+8*i,Value(sample[i],64,f'w{i}'))
            m.store(0x320000+8*i,constant(modulus[i]))
        m.writable=[(1,2)];m.set('x0',L);m.set('x1',MOD)
        m.run(pcs['BN_cmp'],EXIT);abi(m)
        t=lit(0,384)
        if width:
            t='w0'
            for i in range(1,width):t=f'(concat w{i} {t})'
            if width<6:t=f'((_ zero_extend {384-width*64}) {t})'
        want=f'(ite (bvult {t} {lit(P,384)}) {lit(-1,32)} (ite (= {t} {lit(P,384)}) {lit(0,32)} {lit(1,32)}))'
        solve(solver,'QF_BV',decls+m.defs,facts,conjunction([*m.guards,f'(= {m.read("w0").term()} {want})']))
        solve(solver,'QF_BV',decls,facts,'false','sat')
        classes.append([width,index,direction])
    solve(solver,'QF_BV',decls,[],f'(or {" ".join(six)})')
    return classes
