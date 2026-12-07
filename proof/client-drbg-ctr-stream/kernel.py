"""Native CTR32 kernels on all positive block counts reachable from the 48-byte draw."""
import re
from types import SimpleNamespace
from certificate import Audit
from execution import Run,require
from fips import encrypt
from machine_aes import VectorRun
from native import put,registers

BASE, FAST=0x3f2860,0x3f1e20


def little_word(s,be):
    return s.a.concat([s.a.extract(j+7,j,be) for j in range(0,32,8)])


def slot(reg):
    # The parent ECB interpreter refuses writes to v8..v15. Here low halves
    # may be used only between the original save and restore. Give these saved
    # work registers their own disjoint symbolic slots in the parent data model.
    return reg+24 if 8<=reg<=15 else reg


class CTR(VectorRun):
    def __init__(self,raw,entry,audit):
        self.run=Run(raw,entry,80 if entry==FAST else 16)
        self.s,self.a=self.run.s,audit
        self.mem={};self.v={};self.writes=[];self.scalar_accesses=[];self.guard={}
        self.saved_low={};self.live_work=set();self.restored=set();self.offsets=[]
        for reg in range(8,16):
            val=[audit.variable(("caller SIMD",reg,j)) for j in range(16)]
            self.v[slot(reg)]=val;self.saved_low[reg]=val[:8]
        regular=self.s.step
        def scalar(pc,allowed):
            ins=regular(pc,allowed)
            for write,mems in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
                for mem,_ in mems:
                    at,size=mem.getAddress(),mem.getSize()
                    if self.run.stack.evaluate()<=at and at+size<=self.run.sp.evaluate():
                        require(at+size<=self.run.stack.evaluate()+16,"scalar stack access overlaps vector saves")
                        self.s.add("scalar frame record",mem.getLeaAst(),self.run.stack+at-self.run.stack.evaluate())
                        continue
                    address=self.guard.get((at,size,write))
                    require(address is not None,"unexpected scalar access to kernel data")
                    self.s.add("scalar original IV or schedule cell",mem.getLeaAst(),address)
                    self.scalar_accesses.append((at,size,write))
            return ins
        self.s.step=scalar

    def counter_tail(self,k):
        return [self.a.variable(("IV low32 plus",k,j)) for j in range(4)]

    def vector(self,ins):
        args,op=ins.op_str,ins.mnemonic
        pair=re.fullmatch(r"d(\d+), d(\d+), \[sp, #(0x[0-9a-f]+|\d+)\]",args)
        if pair and op in ("stp","ldp"):
            lo,hi=int(pair[1]),int(pair[2]);address=self.s.word("sp")+int(pair[3],0)
            require(lo in (8,10,12,14) and hi==lo+1,"different saved SIMD pair")
            self.s.add("saved pair ABI slot",address,self.run.stack+16+8*(lo-8))
            if op=="stp":
                for reg in (lo,hi):
                    require(reg not in self.live_work|self.restored,"late SIMD save")
                    self.live_work.add(reg)
                self.rd(address,16,True)
                self.source(address,self.v[slot(lo)][:8]+self.v[slot(hi)][:8])
            else:
                data=self.rd(address,16)
                for j,reg in enumerate((lo,hi)):
                    require(reg in self.live_work,"unmatched SIMD restore")
                    self.live_work.remove(reg);self.restored.add(reg)
                    self.v[slot(reg)]=data[8*j:8*j+8]+[self.a.literal(0)]*8
            return True
        regs=[int(s) for s in re.findall(r"\bv(\d+)\.",args)]
        if regs and op!="st1":
            destinations=regs if op=="ld1" else regs[:1]
            require(all(i not in range(8,16) or i in self.live_work for i in destinations),"unsaved SIMD clobber")
        lane=re.fullmatch(r"v(\d+)\.s\[3\], w(\d+)",args)
        if op=="mov" and lane:
            reg=slot(int(lane[1]));actual=self.s.a.extract(31,0,self.s.word("x"+lane[2]))
            possibles=[(k,little_word(self.s,self.low+k)) for k in range(8)]
            hits=[(k,e) for k,e in possibles if e.evaluate()==actual.evaluate()]
            require(len(hits)==1,"counter lane is not a reached consecutive low word")
            k,expected=hits[0];self.s.add("native low word plus "+str(k),actual,expected);self.offsets.append(k)
            self.v[reg]=self.v[reg][:12]+self.counter_tail(k)
            return True
        if op=="eor3":
            require(re.fullmatch(r"v\d+\.16b(?:, v\d+\.16b){3}",args),"wrong EOR3 shape")
            d,p,q,r=map(slot,regs)
            self.v[d]=[self.a.add(x,y,z) for x,y,z in zip(self.v[p],self.v[q],self.v[r])]
            return True
        if regs and any(i in range(8,16) for i in regs):
            args=re.sub(r"\bv(\d+)(?=\.)",lambda m:"v"+str(slot(int(m[1]))),args)
            ins=SimpleNamespace(mnemonic=op,op_str=args)
        return super().vector(ins)


def prove(raw,fast,blocks,alias,audit):
    entry=FAST if fast else BASE
    v=CTR(raw,entry,audit);s,a=v.s,v.a
    n=16*blocks;src=v.new("input",0x51002000,n,alias);dst=src if alias else v.new("output",0x51004000,n)
    keys=v.new("round keys",0x51006000,244,False);iv=v.new("IV",0x51008000,16,False)
    v.low=s.symbol("original low 32 counter bits",0xfffffffD,32)
    prefix=[a.variable(("IV high96",i)) for i in range(12)]
    k=[a.variable(("round key byte",j)) for j in range(240)]
    p=[a.variable(("plaintext",j)) for j in range(n)]
    v.source(src,p);v.source(keys,k);v.source(iv,prefix+v.counter_tail(0))
    v.run.init(keys+240,s.bv(14,32));v.run.init(iv+12,little_word(s,v.low))
    v.guard[(keys.evaluate()+240,4,False)]=keys+240
    v.guard[(iv.evaluate()+12,4,False)]=iv+12
    for reg,x in (("x0",src),("x1",dst),("x2",blocks),("x3",keys),("x4",iv)):put(s,reg,x)
    v.execute()
    want=[]
    for j in range(blocks):
        pad=encrypt(a,k,prefix+v.counter_tail(j))
        want.extend(a.add(x,y) for x,y in zip(p[16*j:16*j+16],pad))
    require(v.rd(dst,n)==want,"incorrect FIPS CTR output")
    require(not v.live_work and all(v.v[slot(i)][:8]==v.saved_low[i] for i in range(8,16)),"incoming low SIMD halves changed")
    require(v.restored==(set(range(8,16)) if fast else set()),"different SIMD frame")
    require(v.scalar_accesses==[(keys.evaluate()+240,4,False),(iv.evaluate()+12,4,False)],"different kernel scalar data")
    target="input" if alias else "output"
    actual=[(off,size) for label,off,size in v.writes if label==target]
    require([j for off,size in actual for j in range(off,off+size)]==list(range(n)),"different output coverage")
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),blocks=blocks,in_place=alias,
                counter_word_offsets=v.offsets,output_bytes=n,preserved_low_simd=8)
