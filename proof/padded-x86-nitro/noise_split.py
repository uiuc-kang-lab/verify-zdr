"""Check the measured fixed-profile Noise HMAC, two-slice hash and Split."""
import argparse
import ctypes
import hashlib
import hmac
import json
import re
import subprocess
import tempfile
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, STATE, equal
from chacha_bulk import reg
from decrypt_decision import RETURN, run
from sha256_digest import RELOCS, word
from snow_sha256 import INPUT, RESET, RESULT, METHODS, context, returned

HMAC, SPLIT, HASH = 0x140d0,0x14250,0x4f9a0
TABLE, PROVIDER, KEY = 0x9ae958,OUTPUT+0x1000,OUTPUT+0x2000
SLOTS = RELOCS|METHODS|{0x9b1958:0x4ee80,0x9b19c8:0x4fbc0}
REGIONS = ((HMAC,0x144f5),(HASH,0x4fa2f),(0x4fbc0,0x4fbcc),(0x4ee80,0x4eefd))


def start(raw):
    m,saved=context(raw)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(0xb5020,raw[0xb5020:0xb5040])
    m.setreg("rdi",OUTPUT)
    m.setreg("rsi",PROVIDER)
    m.put(PROVIDER+0x20,8,STATE)
    m.put(PROVIDER+0x28,8,TABLE)
    return m,saved


def args(m,expected,label):
    registers=("rdi","rsi","rdx","rcx","r8","r9")
    equal(m,[reg(m,r) for r in registers[:len(expected)]],
          [m.a.bv(x,64) if isinstance(x,int) else x for x in expected],label)


def arbitrary_digest(m,addr):
    return [word(m,addr+i,8) for i in range(0,32,8)]


def check_digest(m,addr,expected,label):
    equal(m,[m.mem(addr+i,8) for i in range(0,32,8)],expected,label)


def hash_adapter(raw):
    m,saved=start(raw)
    inputs=[m.a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in ("rdx","rcx","r8","r9")]
    frame=STACK-0x68
    stack=((frame-8,STACK),)
    pc=HASH
    for target,operands in ((RESET,[STATE]),(INPUT,[STATE,*inputs[:2]]),(INPUT,[STATE,*inputs[2:]]),
                            (RESULT,[STATE,frame+16,32])):
        run(m,pc,target,REGIONS,stack)
        args(m,operands,"two-slice hash call")
        # Each method can change all live context fields within its footprint.
        for i in range(0,104,8):
            word(m,STATE+i,8)
        m.arbitrary(STATE+104)
        pc=m.ret()
    digest=arbitrary_digest(m,frame+16)
    run(m,pc,RETURN,REGIONS,((OUTPUT,OUTPUT+32),))
    check_digest(m,OUTPUT,digest,"two-slice hash return")
    returned(m,saved)


def mac(raw):
    m,saved=start(raw)
    m.setreg("rdx",KEY)
    key=[m.arbitrary(KEY+i) for i in range(32)]+[m.a.bv(0,8)]*32
    msg,size=[m.a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in ("rcx","r8")]
    frame=STACK-0xd8
    stack=((frame-8,STACK),)
    run(m,HMAC,HASH,REGIONS,stack)
    args(m,[frame,PROVIDER,frame+32,64,msg,size],"inner hash arguments")
    m.equal(frame+32,[b^0x36 for b in key],"inner HMAC pad")
    inner=arbitrary_digest(m,frame)
    run(m,m.ret(),HASH,REGIONS,stack)
    args(m,[OUTPUT,PROVIDER,frame+96,64,frame,32],"outer hash arguments")
    m.equal(frame+96,[b^0x5c for b in key],"outer HMAC pad")
    check_digest(m,frame,inner,"outer HMAC message")
    run(m,m.ret(),RETURN,REGIONS,stack)
    m.equal(frame,[m.a.bv(0,8)]*160,"HMAC local cleanup")
    returned(m,saved)


def split(raw,initiator):
    m,saved=start(raw)
    m.setreg("rdx",KEY)
    m.setreg("rcx",int(initiator))
    for i in range(0,64,8):
        word(m,KEY+i,8)
    frame=STACK-0xf8
    stack=((frame-8,STACK),)
    run(m,SPLIT,HMAC,REGIONS,stack)
    args(m,[frame+12,PROVIDER,KEY,1,0],"extract with empty input")
    prk=arbitrary_digest(m,frame+12)
    run(m,m.ret(),HMAC,REGIONS,stack)
    args(m,[frame+48,PROVIDER,frame+12,frame+11,1],"first expansion")
    check_digest(m,frame+12,prk,"first expansion key")
    m.equal(frame+11,[m.a.bv(1,8)],"first expansion label")
    first=arbitrary_digest(m,frame+48)
    run(m,m.ret(),HMAC,REGIONS,stack)
    args(m,[frame+160,PROVIDER,frame+12,frame+80,33],"second expansion")
    check_digest(m,frame+12,prk,"second expansion key")
    check_digest(m,frame+80,first,"second expansion prefix")
    m.equal(frame+112,[m.a.bv(2,8)],"second expansion label")
    second=arbitrary_digest(m,frame+160)
    run(m,m.ret(),RETURN,REGIONS,stack+((OUTPUT,OUTPUT+64),(KEY,KEY+64)))
    sending,receiving=(first,second) if initiator else (second,first)
    check_digest(m,OUTPUT,sending,"sending key")
    check_digest(m,OUTPUT+32,receiving,"receiving key")
    for address,count in ((KEY,64),(frame+12,32),(frame+80,33)):
        m.equal(address,[m.a.bv(0,8)]*count,"Split cleanup")
    returned(m,saved)


def native(raw):
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        (root/"text.bin").write_bytes(raw[HMAC:0xba800])
        asm=[".text",".p2align 6",".space 16","image:",'.incbin "text.bin"']
        for name,addr in (("noise_mac",HMAC),("noise_split",SPLIT)):
            asm.extend([f".globl {name}",f".set {name},image+{addr-HMAC}"])
        for slot,target in sorted(SLOTS.items()):
            asm.extend([f".org image+{slot-HMAC}",f".quad image+{target-HMAC}"])
        asm.extend([f".org image+{0x9b202b-HMAC}",".byte 1",'.section .note.GNU-stack,"",@progbits'])
        (root/"noise.S").write_text("\n".join(asm)+"\n")
        subprocess.run(["cc","-shared","-nostdlib","-Wl,-z,notext","noise.S","-o","noise.so"],cwd=root,check=True)
        lib=ctypes.CDLL(str(root/"noise.so"))
        ptr=ctypes.c_void_p
        lib.noise_mac.argtypes=[ptr,ptr,ptr,ptr,ctypes.c_size_t]
        lib.noise_split.argtypes=[ptr,ptr,ptr,ctypes.c_uint]
        lib.noise_mac.restype=lib.noise_split.restype=None
        ctx=ctypes.create_string_buffer(112)
        provider=(ptr*8)()
        provider[4]=ctypes.addressof(ctx)
        provider[5]=ctypes.cast(lib.noise_mac,ptr).value+TABLE-HMAC
        for seed in range(16):
            key=bytes((i*31+seed*13)%256 for i in range(32))
            for size in (0,1,32,33,55,56,63,64,65,161,4097):
                msg=bytes((i*37+seed)%256 for i in range(size))
                out=ctypes.create_string_buffer(32)
                lib.noise_mac(out,provider,key,msg,size)
                if out.raw!=hmac.digest(key,msg,"sha256"):
                    raise ValueError("native Noise HMAC mismatch")
            prk=hmac.digest(key,b"","sha256")
            first=hmac.digest(prk,b"\x01","sha256")
            second=hmac.digest(prk,first+b"\x02","sha256")
            for role in (0,1):
                state=ctypes.create_string_buffer(key+b"Z"*32,64)
                out=ctypes.create_string_buffer(64)
                lib.noise_split(out,provider,state,role)
                if out.raw!=(first+second if role else second+first) or state.raw!=bytes(64):
                    raise ValueError("native Noise Split mismatch")
    return 16*11,16*2


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    contract=json.loads((HERE/"snow-sha256-evidence.json").read_bytes())
    if digest!=contract["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different Noise helper relocation")
    hash_adapter(raw)
    mac(raw)
    for role in (False,True):
        split(raw,role)
    h_cases,s_cases=native(raw)
    rejected=[]
    for address,fn,params,label in ((0xb5020,mac,(),"inner HMAC pad"),
                                   (0x142c3,split,(False,),"second expansion label"),
                                   (0x143bd,split,(True,),"sending key")):
        changed=bytearray(raw)
        changed[address]^=1
        try:
            fn(bytes(changed),*params)
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered Noise derivation")
        rejected.append(hex(address))
    sources=("noise_split.py","snow_sha256.py","sha256_digest.py","chacha_bulk.py","chacha_block.py","entropy.py",
             "decrypt_decision.py","snow-sha256-evidence.json")
    print(json.dumps(dict(service_sha256=digest,hash_method_table=hex(TABLE),hmac_entry=hex(HMAC),split_entry=hex(SPLIT),
          native_hmac_cases=h_cases,native_role_cases=s_cases,rejected_mutations=rejected,
          inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources}),indent=2))
