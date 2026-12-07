"""Verify the measured AVX2 Edwards addition and four-doubling call schedules."""
import argparse
import hashlib
import json
from pathlib import Path

from triton import Instruction
from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, step
from noise_split import KEY, args, start
from sha256_digest import store, word
from snow_sha256 import returned
from x25519_affine import PRIME
from x25519_public import ADD, DOUBLE4, avx_run

PRODUCT=0x5cc40
SQUARE_NEGATE=0x59570


def packed(m,address):
    return [[m.mem(address+32*j+4*i,4) for i in range(8)] for j in range(5)]


def fresh(m,address,cached=False):
    for j in range(5):
        for i in range(8):
            radix=1<<(26 if i%4<2 else 25)
            maximum=2*radix if cached else radix+radix//64
            n=m.a.variable(m.cpu.newSymbolicVariable(32))
            store(m,address+32*j+4*i,m.a.ite(m.a.bvule(n,m.a.bv(maximum,32)),n,m.a.bv(0,32)))
    return packed(m,address)


def advance(m,pc,target,writes):
    while pc!=target:
        if not (ADD<=pc<0x5d94d or DOUBLE4<=pc<0x5c8c3):
            raise ValueError("unexpected addition control")
        ins=Instruction(pc,m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        if op=="vzeroupper":
            avx_run(m,pc,pc+ins.getSize(),((pc,pc+ins.getSize()),),writes)
        elif op in ("vpblendd","vpshufd","vbroadcasti128","vbroadcastf128","vpermd","vpermq","vinserti128"):
            dest,*operands=ins.getOperands()
            width=dest.getBitSize()
            def lanes(src):
                data=reg(m,src.getName())
                return [m.a.extract(i+31,i,data) for i in range(0,width,32)]
            if op in ("vbroadcasti128","vbroadcastf128"):
                [src]=operands
                if src.getBaseRegister().getName()!="rip" or src.getIndexRegister().getName()!="unknown" or src.getSize()!=16:
                    raise ValueError("unexpected addition broadcast")
                address=(pc+ins.getSize()+src.getDisplacement().getValue())%(1<<64)
                values=[m.mem(address+i,4) for i in range(0,16,4)]*2
            elif op=="vinserti128":
                left,right,imm=operands
                values=lanes(left)
                half=4*(imm.getValue()&1)
                chunk=reg(m,right.getName())
                values[half:half+4]=[m.a.extract(i+31,i,chunk) for i in range(0,128,32)]
            elif op=="vpermq":
                src,imm=operands
                data=lanes(src)
                values=[data[2*((imm.getValue()>>(2*(i//2)))&3)+(i%2)] for i in range(8)]
            elif op=="vpblendd":
                left,right,imm=operands
                values=[y if imm.getValue()>>i&1 else x for i,(x,y) in enumerate(zip(lanes(left),lanes(right)))]
            elif op=="vpermd":
                idx,data=map(lanes,operands)
                values=[data[m.fixed(i)&7] for i in idx]
            else:
                src,imm=operands
                data=lanes(src)
                values=[data[(i//4)*4+((imm.getValue()>>(2*(i%4)))&3)] for i in range(len(data))]
            parent=m.cpu.getParentRegister(dest)
            value=m.a.concat(list(reversed(values)))
            set_reg(m,parent.getName(),m.a.zx(parent.getBitSize()-width,value))
        else:
            pc=step(m,pc,writes)
            continue
        pc+=ins.getSize()


def bias(j,high):
    return 2*((1<<(25 if high else 26))-(19 if j==0 and not high else 1))


def operand(m,address,expected,label,quarters=13):
    for row,ref in zip(packed(m,address),expected):
        equal(m,row,ref,label)
        for i,v in enumerate(row):
            radix=1<<(26 if i%4<2 else 25)
            m.require(m.a.bvult(v,m.a.bv(quarters*radix//4,32)),"vector product input bound")


def addition(raw):
    if sum((bias(j,False)+(bias(j,True)<<26))<<(51*j) for j in range(5))!=2*PRIME:
        raise ValueError("Edwards subtraction bias")
    m,saved=start(raw)
    m.setreg("rsi",KEY)
    cache=KEY+0x200
    m.setreg("rdx",cache)
    for lo,hi in ((0x9902a0,0x990320),(0xb54d0,0xb54e0),(0xb5510,0xb5520)):
        m.cpu.setConcreteMemoryAreaValue(lo,raw[lo:hi])
    for addr in range(STACK-0x300,STACK,8):
        word(m,addr,8)
    extended=fresh(m,KEY)
    cached=fresh(m,cache,True)
    writes=((STACK-0x300,STACK),)
    advance(m,ADD,PRODUCT,writes)
    frame=m.get("rsp")+8
    args(m,[frame+0xa0,frame,cache],"first vector product arguments")
    first=[]
    for j,(x,y,hx,hy,z,t,hz,ht) in enumerate(extended):
        first.append([bias(j,False)+y-x,y+x,bias(j,True)+hy-hx,hy+hx,z,t,hz,ht])
    operand(m,frame,first,"extended difference and sum")
    operand(m,cache,cached,"cached product operand")
    product=fresh(m,frame+0xa0)
    pc=m.ret()
    advance(m,pc,PRODUCT,writes)
    args(m,[OUTPUT,frame+0x160,frame+0xa0],"second vector product arguments")
    left,right=[],[]
    for j,(a,b,ha,hb,c,d,hc,hd) in enumerate(product):
        e,h=bias(j,False)+b-a,b+a
        f,g=bias(j,False)+c-d,c+d
        he,hh=bias(j,True)+hb-ha,hb+ha
        hf,hg=bias(j,True)+hc-hd,hc+hd
        left.append([e,g,he,hg,g,e,hg,he])
        right.append([f,h,hf,hh,f,h,hf,hh])
    operand(m,frame+0x160,left,"final Edwards factors")
    operand(m,frame+0xa0,right,"final Edwards factors")
    result=fresh(m,OUTPUT)
    advance(m,m.ret(),RETURN,writes)
    if m.get("rax")!=OUTPUT:
        raise ValueError("addition return pointer")
    for row,expected in zip(packed(m,OUTPUT),result):
        equal(m,row,expected,"Edwards sum return")
    returned(m,saved)


def doublings(raw):
    m,saved=start(raw)
    m.setreg("rsi",KEY)
    m.setreg("rdx",4)
    for lo,hi in ((0x9901c0,0x990200),(0xb54a0,0xb54c0)):
        m.cpu.setConcreteMemoryAreaValue(lo,raw[lo:hi])
    for addr in range(STACK-0x300,STACK,8):
        word(m,addr,8)
    point=fresh(m,KEY)
    writes=((STACK-0x300,STACK),(OUTPUT,OUTPUT+160))
    pc=DOUBLE4
    for _ in range(4):
        advance(m,pc,SQUARE_NEGATE,writes)
        frame=m.get("rsp")+8
        args(m,[frame+0x20,frame+0xc0],"doubling square arguments")
        expected=[[x,y,hx,hy,z,x+y,hz,hx+hy] for x,y,hx,hy,z,t,hz,ht in point]
        operand(m,frame+0xc0,expected,"doubling square input",9)
        squared=fresh(m,frame+0x20)
        advance(m,m.ret(),PRODUCT,writes)
        args(m,[frame+0x1a0,frame+0xc0,frame+0x20],"doubling product arguments")
        left,right=[],[]
        for j,(a,b,ha,hb,c,d,hc,hd) in enumerate(squared):
            # The fourth output of the preceding helper represents -(X+Y)^2.
            s=a+b
            f=bias(j,False)+a-b
            g=f+2*c
            e=s+d
            hs=ha+hb
            hf=bias(j,True)+ha-hb
            hg=hf+2*hc
            he=hs+hd
            left.append([g,s,hg,hs,g,s,hg,hs])
            right.append([e,f,he,hf,f,e,hf,he])
        operand(m,frame+0xc0,left,"doubling left factors",21)
        operand(m,frame+0x20,right,"doubling right factors")
        point=fresh(m,frame+0x1a0)
        pc=m.ret()
    advance(m,pc,RETURN,writes)
    for actual,expected in zip(packed(m,OUTPUT),point):
        equal(m,actual,expected,"four-doubling result")
    if m.get("rax")!=OUTPUT:
        raise ValueError("four-doubling return pointer")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    parent=HERE/"x25519-table-evidence.json"
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    addition(raw)
    doublings(raw)
    rejected=[]
    for addr,checker,label in ((0x9902a0,addition,"extended difference and sum"),
                               (0x990300,addition,"final Edwards factors"),
                               (0x9901e0,doublings,"doubling right factors")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            checker(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered Edwards addition")
        rejected.append(hex(addr))
    sources=("x25519_edwards_rounds.py",parent.name,"x25519_public.py","x25519_affine.py","chacha_block.py",
             "chacha_bulk.py","decrypt_decision.py","noise_split.py","snow_sha256.py","sha256_digest.py","entropy.py")
    print(json.dumps(dict(service_sha256=digest,vector_product_entry=hex(PRODUCT),addition_products=2,doublings=4,
                          rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
