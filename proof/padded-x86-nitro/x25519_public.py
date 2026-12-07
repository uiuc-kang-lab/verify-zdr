"""Verify the measured public-key base point, radix-16 digits and final map."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, equal, vector
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run, step
from noise_split import KEY, args, start
from sha256_digest import store, word
from snow_sha256 import returned
from x25519_adapter import BASE
from x25519_affine import PRIME, SLOTS, check_conversion, field, fresh_field
from x25519_field_mul import RADIX

EDWARDS, RADIX16, POINT = 0x58c00, 0x58a60, 0x9906d0
COPY = 0xa8023


def public(raw):
    m,saved = start(raw)
    a = m.a
    frame = STACK-0x218
    for slot,target in {**SLOTS,0x9b1ec8:COPY}.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(POINT,raw[POINT:POINT+160])
    m.setreg("rsi",KEY)
    secret = [word(m,KEY+i,8) for i in range(0,32,8)]
    for address in range(frame-0x350,STACK,8):
        word(m,address,8)
    run(m,BASE,EDWARDS,((BASE,0x5a755),(COPY,0xa8055)),((frame-8,STACK),))
    dest,base,scalar = (m.get(r) for r in ("rdi","rsi","rdx"))
    if (dest,base,scalar)!=(frame+0x58,frame+0xf8,KEY):
        raise ValueError("Edwards multiplier arguments")
    equal(m,[m.mem(scalar+i,8) for i in range(0,32,8)],secret,"forwarded scalar")
    def coordinate(index):
        limbs = [m.fixed(v) for v in field(m,base+index*40)]
        if any(v>=RADIX for v in limbs):
            raise ValueError("base point limb bound")
        return sum(v*RADIX**i for i,v in enumerate(limbs))%PRIME
    x,y,z,t = map(coordinate,range(4))
    d = -121665*pow(121666,-1,PRIME)%PRIME
    if (z!=1 or 5*y%PRIME!=4 or x%2 or (y*y-x*x-1-d*x*x*y*y)%PRIME or (t-x*y)%PRIME):
        raise ValueError("Edwards base point")
    # Generalize the returning Edwards coordinates. Only Y and Z are consumed.
    for offset in range(0,160,8):
        word(m,dest+offset,8)
    y = fresh_field(m,dest+40,True,(53,)*5)
    z = fresh_field(m,dest+80,True,(53,)*5)
    pc = m.ret()
    regions = ((pc,0x5a8f8),(0x58060,0x5824c))
    stores = ((frame-0x350,frame),(frame+8,frame+0x58),(frame+0xf8,frame+0x1e8))
    run(m,pc,0x5a86e,regions,stores)
    numerator = [v+w for v,w in zip(z,y)]
    bias = [16*(RADIX-19)]+[16*(RADIX-1)]*4
    if sum(v*RADIX**i for i,v in enumerate(bias))!=16*PRIME:
        raise ValueError("incorrect subtraction bias")
    diff = [v+c-w for v,c,w in zip(z,bias,y)]
    carry = [a.bvlshr(v,a.bv(51,64)) for v in diff]
    denominator = [(v&(RADIX-1))+(carry[-1]*19 if i==0 else carry[i-1]) for i,v in enumerate(diff)]
    equal(m,field(m,frame+8),numerator,"Montgomery numerator")
    equal(m,field(m,frame+0x30),denominator,"Montgomery denominator")
    check_conversion(m,saved,numerator,denominator,0x5a86e,regions,stores,True)


def recode(raw):
    m,saved = start(raw)
    a = m.a
    m.cpu.setConcreteMemoryAreaValue(0xb53e0,raw[0xb53e0:0xb5410])
    m.setreg("rsi",KEY)
    nibbles = []
    for i in range(32):
        byte = m.arbitrary(KEY+i)
        if i==31:
            byte = byte&127
            store(m,KEY+i,byte)
        nibbles.extend(a.zx(4,a.extract(s+3,s,byte)) for s in (0,4))
    regions = ((RADIX16,0x58bf1),)
    stores = ((STACK-24,STACK),(OUTPUT,OUTPUT+64))
    run(m,RADIX16,0x58bb0,regions,stores)
    m.equal(OUTPUT,nibbles,"unpacked scalar")
    run(m,0x58bb0,RETURN,regions,stores)
    carry = a.bv(0,8)
    for i,nibble in enumerate(nibbles):
        value = nibble+carry
        carry = a.ite(a.bvuge(value,a.bv(8,8)),a.bv(1,8),a.bv(0,8))
        expected = value-16*carry if i<63 else value
        equal(m,[m.mem(OUTPUT+i)],[expected],"signed radix digit")
    returned(m,saved)


TABLE, DOUBLE4, SELECT, ADD = 0x5af60,0x5c490,0x5a4b0,0x5d670
PUBLIC_SLOTS = {**SLOTS,0x9b1ec8:COPY,0x9b1b00:TABLE,0x9b1ba8:DOUBLE4}


def avx_run(m,pc,target,regions,stores):
    for _ in range(1500):
        if pc==target:
            return
        if not any(lo<=pc<hi for lo,hi in regions):
            raise ValueError("unexpected AVX2 control flow")
        if m.raw[pc:pc+3]==bytes.fromhex("c5f877"):
            for i in range(16):
                parent=m.cpu.getParentRegister(getattr(m.r,f"ymm{i}"))
                low=m.a.extract(127,0,reg(m,parent.getName()))
                set_reg(m,parent.getName(),m.a.zx(parent.getBitSize()-128,low))
            pc+=3
        elif m.raw[pc:pc+5]==bytes.fromhex("c4e27d58c0"):
            vector(m,"ymm0",[m.a.extract(31,0,reg(m,"xmm0"))]*8)
            pc+=5
        else:
            pc=step(m,pc,stores)
    raise ValueError("AVX2 instruction bound exceeded")


def windows(raw):
    m,saved = start(raw)
    a = m.a
    point,scalar = KEY+0x100,KEY
    m.setreg("rsi",point)
    m.setreg("rdx",scalar)
    m.put(0x9b202a,1,1)
    for slot,target in PUBLIC_SLOTS.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(0x990540,raw[0x990540:0x9905e0])
    regions = ((EDWARDS,0x58c37),(0x59126,0x59138),(0x59150,0x59527))
    writes = ((STACK-0x1100,STACK),(OUTPUT,OUTPUT+160))
    def vectors(address,fresh=False):
        return [word(m,address+i,32) if fresh else m.mem(address+i,32) for i in range(0,160,32)]
    avx_run(m,EDWARDS,TABLE,regions,writes)
    frame = m.get("rsp")+8
    table = frame+0x280
    args(m,[table,point],"table construction arguments")
    for i in range(8):
        vectors(table+160*i,True)
    avx_run(m,m.ret(),RADIX16,regions,writes)
    args(m,[frame+0x240,scalar],"signed radix arguments")
    digits = [m.arbitrary(frame+0x240+i) for i in range(64)]
    # In the packed identity each coordinate has five low/high limb pairs.
    # The first block contains Xlow,Ylow,Xhigh,Yhigh,Zlow,Tlow,Zhigh,Thigh.
    identity = 1<<32 | 1<<128
    acc = [a.bv(identity,256)]+[a.bv(0,256)]*4
    pc = m.ret()
    # The loop must preserve its digit array and the table built before recoding.
    writes = ((frame-8,frame+0x240),(frame+0x780,STACK),(OUTPUT,OUTPUT+160))
    for i in reversed(range(64)):
        avx_run(m,pc,DOUBLE4,regions,writes)
        args(m,[frame+0x1a0,frame,4],"four doublings")
        equal(m,vectors(frame),acc,"window accumulator")
        doubled = vectors(frame+0x1a0,True)
        avx_run(m,m.ret(),SELECT,regions,writes)
        args(m,[frame+0x1a0,table,a.zx(56,digits[i])],"window digit")
        equal(m,vectors(frame),doubled,"doubled accumulator")
        selected = vectors(frame+0x1a0,True)
        avx_run(m,m.ret(),ADD,regions,writes)
        args(m,[frame+0x100,frame,frame+0x1a0],"window addition arguments")
        equal(m,vectors(frame)+vectors(frame+0x1a0),doubled+selected,"window addition operands")
        acc = vectors(frame+0x100,True)
        pc = m.ret()
    avx_run(m,pc,0x592de,regions,writes)
    equal(m,vectors(frame),acc,"last window result")
    expected = []
    for low in (0,1,4,5):
        for block in acc:
            def lane(index):
                return a.zx(32,a.extract(32*index+31,32*index,block))
            expected.append(lane(low)+(lane(low+2)<<26))
    avx_run(m,0x592de,RETURN,regions,writes)
    equal(m,[m.mem(OUTPUT+8*i,8) for i in range(20)],expected,"Edwards output packing")
    if m.get("rax")!=OUTPUT:
        raise ValueError("Edwards dispatch return pointer")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service=parser.parse_args().service
    raw=service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    parent=HERE/"x25519-differential-evidence.json"
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in PUBLIC_SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different public-key relocation")
    public(raw)
    recode(raw)
    windows(raw)
    rejected=[]
    for addr,checker,label in ((POINT,public,"Edwards base point"),(0x5a7e6,public,"Montgomery denominator"),
                               (0x58bb2,recode,"signed radix digit"),(0x59207,windows,"four doublings")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            checker(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered public-key instruction or data")
        rejected.append(hex(addr))
    sources=("x25519_public.py",parent.name,"x25519_affine.py","x25519_adapter.py","x25519_field_mul.py",
             "chacha_block.py","decrypt_decision.py","noise_split.py","entropy.py","sha256_digest.py","snow_sha256.py")
    print(json.dumps(dict(service_sha256=digest,edwards_entry=hex(EDWARDS),radix_digits=64,cached_avx2_windows=64,
                          rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
