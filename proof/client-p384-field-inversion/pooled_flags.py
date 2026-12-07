"""Check both null exits and the bit-clearing suffix of the actual pool allocator."""
from decode_machine import DecodeMachine,Value,constant,require,EXIT,SP,same

def verify(code,pcs,length,solver):
    entry=pcs['BN_CTX_get'];success=0x3a32a0
    reject=(0x3a2fd4,0x3a3120)
    # Force every syntactic path through a certified suffix, regardless of
    # the allocator outcome, frame depth or live pool index.
    frontier=[entry];visited=set()
    while frontier:
        pc=frontier.pop()
        if pc in visited:continue
        visited.add(pc)
        if pc in (success,*reject):continue
        require(entry<=pc<entry+length,'unexpected external jump in pool acquisition')
        op,s=code[pc]
        require(op not in ('ret','br','blr'),'unaccounted return or indirect jump')
        if op=='b' or op.startswith(('b.','cb','tb')):frontier.append(int(s.split(', ')[-1][1:],0))
        if op!='b':frontier.append(pc+4)
    require({success,*reject}<=visited,'missing pool branch')
    dest=0x200000;ctx=0x201000
    for cut in (success,*reject):
        m=DecodeMachine(code);m.set('sp',SP);m.set('x30',EXIT);m.set('x19',dest);m.set('x20',ctx)
        for off in range(0,48,8):m.store(SP+off,constant(EXIT if off==8 else 7))
        incoming=m.fresh('pooled_flags',32);m.store(dest+20,incoming);m.store(ctx+48,m.fresh('used',32))
        m.writable=[(dest+20,dest+24),(ctx+48,ctx+52)]
        m.run(cut,EXIT)
        if cut==success:
            require(m.read('x0')==constant(dest),'wrong pooled object')
            m.prove_words(solver,[same(m.load(dest+20,32),m.op('and',incoming,constant(0xfffffffb,32)))])
        else:require(m.read('x0')==constant(0),'pool reject returned an object')
    return {'success_mask':'0xfffffffb','success_flag_store':'0x3a32b4','null_exits':[hex(p) for p in reject]}
