"""Check measured X25519 adapter calls, scalar iteration and projective point selection."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run
from noise_split import KEY, PROVIDER, args, arbitrary_digest, check_digest, start
from sha256_digest import word
from snow_sha256 import returned

PUBLIC,DH=0x4fbd0,0x4f790
BASE,LADDER=0x5a710,0x5ba40
OBJ,PEER=KEY+0x100,KEY+0x200
CHOICE,DOUBLE=0x58050,0x5a900
FRAME=STACK-0x248
SLOTS={0x9b1a28:CHOICE,0x9b13a8:DOUBLE,0x9ae928:0x501e0,0x9ae938:0x50380,0x9ae948:0x50130,0x9b15e8:0x5a650,
       0x9b17c8:0x5a6b0,0x9b1818:0x5b570,0x9b1aa8:LADDER,0x9b1de8:BASE,0x9b1ec8:0xa8023}
REGIONS=((DH,0x4f995),(PUBLIC,0x4fd05),(0x50130,0x501a3),(0x501e0,0x50354),(0x50380,0x5038a),
         (0x5a650,0x5a6a8),(0x5a6b0,0x5a708),(0x5b570,0x5b5f0),(0xa8023,0xa8055))


def clamp(m,data):
    return [data[0]&0xf8,*data[1:31],(data[31]&0x3f)|0x40]


def adapter(raw,shared):
    m,saved=start(raw)
    a=m.a
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    m.put(PROVIDER+16,8,OBJ)
    m.put(PROVIDER+24,8,0x9ae8f8)
    m.cpu.setConcreteMemoryAreaValue(0xba800,raw[0xba800:0xba820])
    m.setreg("rdx",KEY)
    m.setreg("rcx",PEER)
    secret=[m.arbitrary(KEY+i) for i in range(32)]
    peer=arbitrary_digest(m,PEER)
    for i in range(64):
        m.arbitrary(OBJ+i)
    for i in range(0,0x200,8):
        word(m,STACK-0x200+i,8)
    stack=((STACK-0x200,STACK),)
    writes=stack+((OBJ,OBJ+64),(OUTPUT,OUTPUT+(33 if shared else 32)))
    pc=DH if shared else PUBLIC
    run(m,pc,BASE,REGIONS,writes)
    scalar=m.get("rsi")
    m.equal(scalar,clamp(m,secret),"public multiplication scalar")
    m.equal(OBJ,clamp(m,secret),"installed private key")
    public=arbitrary_digest(m,m.get("rdi"))
    pc=m.ret()
    if shared:
        run(m,pc,LADDER,REGIONS,writes)
        m.equal(m.get("rdx"),clamp(m,secret),"shared multiplication scalar")
        check_digest(m,m.get("rsi"),peer,"shared multiplication coordinate")
        result=arbitrary_digest(m,m.get("rdi"))
        pc=m.ret()
    else:
        result=public
    run(m,pc,BASE,REGIONS,writes)
    m.equal(OBJ,[a.bv(0,8)]*32,"cleared provider scalar")
    m.equal(m.get("rsi"),clamp(m,[a.bv(0,8)]*32),"reset base scalar")
    reset_public=arbitrary_digest(m,m.get("rdi"))
    run(m,m.ret(),RETURN,REGIONS,writes)
    check_digest(m,OBJ+32,reset_public,"reset public coordinate")
    m.equal(OBJ,[a.bv(0,8)]*32,"provider private bytes at return")
    if shared:
        m.equal(OUTPUT,[a.bv(1,8)],"shared result discriminant")
    check_digest(m,OUTPUT+int(shared),result,"returned coordinate")
    if m.get("rax")!=OUTPUT:
        raise ValueError("incorrect coordinate return pointer")
    returned(m,saved)


def decode(raw):
    m,_=start(raw)
    a=m.a
    encoded=a.concat([m.arbitrary(PEER+i) for i in reversed(range(32))])
    limbs=[a.zx(13,a.extract(51*i+50,51*i,encoded)) for i in range(5)]
    one=[a.bv(x,64) for x in (1,0,0,0,0)]
    frame=FRAME
    m.cpu.setConcreteMemoryAreaValue(0x990680,raw[0x990680:0x9906a0])
    m.setreg("rsi",PEER)
    m.setreg("rdx",KEY)
    for off in range(0,0x218,8):
        word(m,frame+off,8)
    run(m,LADDER,0x5be65,((LADDER,0x5bb70),),((frame,STACK),))
    def row(offset):
        return [m.mem(frame+offset+8*i,8) for i in range(5)]
    equal(m,row(0x150),limbs,"Montgomery u decoding")
    equal(m,row(0x10)+row(0x38)+row(0x60)+row(0x88),one+[a.bv(0,64)]*5+limbs+one,"initial ladder points")
    equal(m,[m.mem(frame+off,8) for off in (0xc0,0x178,0x180,0x188)],
          [a.bv(n,64) for n in (OUTPUT,KEY,0,256)],"ladder arguments")

    if (m.get("rsp"),m.get("rsi"),m.get("rbx"))!=(frame,1,0):
        raise ValueError("incorrect initial bit iterator registers")


def bit_schedule(raw):
    m,_=start(raw)
    m.setreg("rsp",FRAME)
    m.setreg("rsi",1)
    m.put(FRAME+0x178,8,KEY)
    m.put(FRAME+0x180,8,0)
    m.put(FRAME+0x188,8,256)
    scalar=[m.arbitrary(KEY+i) for i in range(32)]
    regions=((0x5bb70,0x5bbc7),(0x5be65,0x5be99),(0x5c000,0x5c076))
    stores=((FRAME-16,FRAME),(FRAME+0xb8,FRAME+0xc0),(FRAME+0x188,FRAME+0x198))
    for bit in reversed(range(255)):
        entry=0x5be65 if bit==254 else 0x5bb70
        run(m,entry,0x5bbc7,regions,stores)
        expected=m.a.zx(7,m.a.extract(bit%8,bit%8,scalar[bit//8]))
        equal(m,[reg(m,"cl")],[expected],"descending scalar bit")
        if (m.fixed(m.mem(FRAME+0x188,8)),m.fixed(m.mem(FRAME+0xb8,8)),m.get("rsp"))!=(bit,0,FRAME):
            raise ValueError("incorrect remaining scalar bit count")
    run(m,0x5bb70,0x5be99,regions,stores)


def select_points(raw,final):
    m,_=start(raw)
    a=m.a
    m.setreg("rsp",FRAME)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    for offset in range(0,0x198,8):
        word(m,FRAME+offset,8)
    points=[[word(m,FRAME+offset+8*i,8) for i in range(10)] for offset in (0x10,0x60)]
    old=a.extract(0,0,m.arbitrary(KEY))
    current=a.extract(0,0,m.arbitrary(KEY+1))
    set_reg(m,"rbx",a.zx(63,old))
    set_reg(m,"rcx",a.zx(63,current))
    m.put(FRAME+0xb8,8,0)
    choice=old if final else old^current
    regions=((0x5bbc7,0x5be65),(0x5be99,0x5bf6f),(CHOICE,CHOICE+11))
    stores=((FRAME-9,FRAME),(FRAME+14,FRAME+16),(FRAME+0x10,FRAME+0xb0),(FRAME+0xc8,FRAME+0x150))
    run(m,0x5be99 if final else 0x5bbc7,0x58060 if final else DOUBLE,regions,stores)
    for side in range(1 if final else 2):
        offset=(0x10,0x60)[side]
        actual=[m.mem(FRAME+offset+8*i,8) for i in range(10)]
        expected=[a.ite(choice==a.bv(1,1),y,x) for x,y in zip(points[side],points[1-side])]
        equal(m,actual,expected,"selected projective point")
    if final:
        args(m,[FRAME+0x178,FRAME+0x38],"inversion chain arguments")
    else:
        args(m,[FRAME+0x10,FRAME+0x60,FRAME+0x150],"differential addition arguments")
        # The field routine may change both points and caller-saved registers.
        # Its ABI and its footprint on the caller's frame are premises here.
        for offset in range(0x10,0xb0,8):
            word(m,FRAME+offset,8)
        run(m,m.ret(),0x5bb70,regions,stores)
        equal(m,[reg(m,"rbx")],[a.zx(63,current)],"next previous bit")
        if m.get("rsp")!=FRAME:
            raise ValueError("incorrect round stack pointer")



if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"noise-handshake-evidence.json").read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different curve relocation")
    for shared in (False,True):
        adapter(raw,shared)
    decode(raw)
    bit_schedule(raw)
    select_points(raw,False)
    select_points(raw,True)
    rejected=[]
    for addr,fn,parameters,label in ((0x4f7be,adapter,(True,),"installed private key"),
                               (0x5ba90,decode,(),"Montgomery u decoding"),
                               (0x990680,decode,(),"initial ladder points"),
                               (0x5bbb4,bit_schedule,(),"descending scalar bit"),
                               (0x5bc38,select_points,(False,),"selected projective point"),
                               (0x5bec5,select_points,(True,),"selected projective point")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            fn(bytes(changed),*parameters)
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered X25519 adapter")
        rejected.append(hex(addr))
    sources=("x25519_adapter.py","noise_split.py","snow_sha256.py","sha256_digest.py","decrypt_decision.py",
             "chacha_block.py","chacha_bulk.py","entropy.py","noise-handshake-evidence.json")
    print(json.dumps(dict(service_sha256=digest,base_entry=hex(BASE),ladder_entry=hex(LADDER),coordinate_limbs=5,scalar_bits_checked=255,
          rejected_mutations=rejected,inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                                                   for f in sources}),indent=2))
