"""Verify the cold Dalek feature dispatch and replay the measured public provider."""
import argparse
import ctypes
import hashlib
import json
import subprocess
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import run
from native_noise_flights import measured_image
from noise_split import KEY, args, start
from x25519_adapter import PUBLIC
from x25519_public import EDWARDS, POINT
from x25519_vector_field import constant, variable

CACHE=0x9b202a
REGIONS=((EDWARDS,0x58c59),(0xb7d0,0xb823),(0x59530,0x5956b),(0x59140,0x5914d))


def dispatch(raw,features):
    m,_=start(raw)
    a=m.a
    m.setreg("rsi",POINT)
    m.setreg("rdx",KEY)
    if raw[CACHE]!=255:
        raise ValueError("unexpected cold backend cache")
    m.put(CACHE,1,raw[CACHE])
    writes=((STACK-0x880,STACK),(CACHE,CACHE+1))
    def cpu_word(mask=0,bits=0):
        return (a.variable(m.cpu.newSymbolicVariable(32)) & (0xffffffff^mask))|bits
    pc=EDWARDS
    for leaf,site in ((1,0x5955a),(7,0x5953a)):
        run(m,pc,site,REGIONS,writes)
        if raw[site:site+2]!=b"\x0f\xa2" or (m.get("eax"),m.get("ecx"))!=(leaf,0):
            raise ValueError("processor feature query")
        for name in ("rax","rbx","rcx","rdx"):
            if leaf==1 and name=="rcx":
                value=cpu_word(7<<26,(features&7)<<26)
            elif leaf==7 and name=="rbx":
                value=cpu_word(1<<5,((features>>3)&1)<<5)
            else:
                value=cpu_word()
            set_reg(m,name,a.zx(32,value))
        pc=site+2
    regions=REGIONS
    if features&3==3:
        site=0x59142
        run(m,pc,site,REGIONS,writes)
        if raw[site:site+3]!=b"\x0f\x01\xd0" or m.get("ecx")!=0:
            raise ValueError("OS vector-state query")
        set_reg(m,"rax",a.zx(32,cpu_word(6,(features>>4)<<1)))
        set_reg(m,"rdx",a.zx(32,cpu_word()))
        pc=site+3
    else:
        # With either prerequisite absent, no XGETBV instruction may execute.
        regions=tuple(r for r in REGIONS if r[0]!=0x59140)
    enabled=features==63
    run(m,pc,0x59150 if enabled else 0x58c59,regions,writes)
    equal(m,[m.mem(CACHE)],[a.bv(int(enabled),8)],"derived AVX2 cache")
    args(m,[OUTPUT,POINT,KEY],"cold Edwards arguments")


def projective_laws():
    # Compare integer polynomial coefficients before reducing in the field.
    x,y,z,t,u,v,w,q,d=[variable(name,1) for name in "xyztuvwqd"]
    two,four=constant(2),constant(4)
    a=(y-x)*(v-u)
    b=(y+x)*(v+u)
    c=two*z*w
    n=two*d*t*q
    measured=((b-a)*(c-n),(c+n)*(b+a),(c+n)*(c-n),(b-a)*(b+a))
    e,h=x*v+y*u,y*v+x*u
    f,g=z*w-d*t*q,z*w+d*t*q
    standard=(four*e*f,four*h*g,four*g*f,four*e*h)
    if any((i-j).terms for i,j in zip(measured,standard)):
        raise ValueError("projective sum identity")
    a,b,c,n=x*x,y*y,z*z,(x+y)*(x+y)
    s=a+b
    f=a-b
    g=f+two*c
    e=s-n
    measured=(e*g,f*s,f*g,e*s)
    e,h,g=two*x*y,b+a,b-a
    f=two*c-g
    standard=(e*f,h*g,g*f,e*h)
    if any((i+j).terms for i,j in zip(measured,standard)):
        raise ValueError("projective double scale")


def public_cases(raw,relocs):
    seeds=[bytes(32),bytes([255])*32,bytes([0x88])*32,bytes([0x77])*32]
    seeds.extend((1<<bit).to_bytes(32,"little") for bit in range(256))
    seeds.extend(hashlib.sha256(bytes([i])).digest() for i in range(32))
    ptr=ctypes.c_void_p
    with measured_image(raw,relocs,()) as base:
        public=ctypes.CFUNCTYPE(ptr,ptr,ptr,ptr)(base+PUBLIC)
        obj=ctypes.create_string_buffer(64)
        provider=(ptr*4)(0,0,ctypes.addressof(obj),base+0x9ae8f8)
        output=ctypes.create_string_buffer(32)
        for seed in seeds:
            expected=X25519PrivateKey.from_private_bytes(seed).public_key().public_bytes(Encoding.Raw,PublicFormat.Raw)
            if public(output,provider,seed)!=ctypes.addressof(output) or output.raw!=expected or obj.raw[:32]!=bytes(32):
                raise ValueError("native public-key adapter mismatch")
        if ctypes.c_ubyte.from_address(base+CACHE).value!=1:
            raise ValueError("native replay did not select AVX2")
    return len(seeds)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service=parser.parse_args().service
    raw=service.read_bytes()
    parent=HERE/"x25519-vector-field-evidence.json"
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    projective_laws()
    for features in range(64):
        dispatch(raw,features)
    cases=public_cases(raw,subprocess.check_output(["readelf","-rW",service],text=True))
    sources=("x25519_provider.py",parent.name,"x25519_public.py","x25519-public-evidence.json","x25519_adapter.py","x25519_vector_field.py","native_noise_flights.py",
             "chacha_block.py","chacha_bulk.py","decrypt_decision.py","noise_split.py","entropy.py")
    print(json.dumps(dict(service_sha256=digest,cold_feature_cases=64,native_public_cases=cases,
                          inputs_sha256={s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
