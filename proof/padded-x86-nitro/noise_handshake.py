"""Verify the measured fixed-profile Noise read and write handshake transitions."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, branch, run
from native_noise_flights import replay
from noise_split import HASH, HMAC, KEY, PROVIDER, args, arbitrary_digest, check_digest, start
from sha256_digest import store, word
from snow_sha256 import returned

READ, WRITE, PUBLIC, DH, OPEN, SEAL = 0x12d00,0x139e0,0x4fbd0,0x4f790,0x4fa30,0x4fb00
PRIVATE,PEER,PACKET=KEY+0x100,KEY+0x200,KEY+0x300
SLOTS={0x9b12c0:HASH,0x9b1858:OPEN,0x9b1890:SEAL,0x9b18f0:DH,0x9b1b58:PUBLIC,
       0x9b19c8:0x4fbc0,0x9b1958:0x4ee80,0x9aea28:0x50600,0x9aea30:0x50970,0x9aea38:0x50620}
REGIONS=((READ,0x140c4),(0x4fbc0,0x4fbcc),(0x4ee80,0x4eefd))


def check(raw,reading,outcome):
    m,saved=start(raw)
    a=m.a
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    # The disjoint caller buffers and stack hold arbitrary input data.
    initial=arbitrary_digest(m,KEY)+arbitrary_digest(m,KEY+32)
    caller=arbitrary_digest(m,PACKET)
    packet_tail=word(m,PACKET+32,16)
    frame=STACK-(0x1a8 if reading else 0x178)
    for slot in range(frame,STACK-48,8):
        word(m,slot,8)
    stack=((frame-48,STACK),)
    def follow(pc,target,writes=stack):
        run(m,pc,target,REGIONS,writes)
    def finish(pc):
        writes=stack+(((OUTPUT,OUTPUT+1),) if reading else ())
        follow(pc,RETURN,writes)
        equal(m,[m.mem(OUTPUT) if reading else reg(m,"al")],[a.bv(0,8)],"handshake rejection")
        check_digest(m,KEY,initial[:4],"rejected chaining state")
        check_digest(m,KEY+32,initial[4:],"rejected transcript")
        returned(m,saved)

    if reading:
        m.setreg("rdx",KEY)
        m.setreg("rcx",PRIVATE)
        m.setreg("r8",PACKET)
        length=a.variable(m.cpu.symbolizeRegister(m.r.r9))
        follow(READ,0x12d18)
        branch(m,0x12d18,length!=48,0x136c0,0x12d1e,stack,"flight length")
        if outcome=="length":
            finish(0x136c0)
            return
        m.setreg("r9",48)
        pc=0x12d1e
        pub=frame+0x150
        public_bytes=caller
        ad=frame+0x65
    else:
        for r,v in zip(("rdi","rsi","rdx","rcx","r8"),(PROVIDER,KEY,PRIVATE,PEER,PACKET)):
            m.setreg(r,v)
        follow(WRITE,PUBLIC)
        pub=frame+0x128
        args(m,[pub,PROVIDER,PRIVATE],"local public key")
        public_bytes=arbitrary_digest(m,pub)
        pc=m.ret()
        ad=frame+0x7f
    follow(pc,HASH)
    args(m,[ad,PROVIDER,KEY+32,32,pub,32],"ephemeral transcript operands")
    check_digest(m,pub,public_bytes,"ephemeral transcript bytes")
    associated=arbitrary_digest(m,ad)
    follow(m.ret(),DH)
    option=frame+(0xc0 if reading else 0xa0)
    args(m,[option,PROVIDER,PRIVATE,pub if reading else PEER],"DH arguments")
    if reading:
        check_digest(m,pub,public_bytes,"received DH public key")
    m.put(option,1,int(outcome!="absent"))
    shared=arbitrary_digest(m,option+1)
    pc=m.ret()
    if outcome=="absent":
        finish(pc)
        return
    guard=0x12dc4 if reading else 0x13a8b
    follow(pc,guard)
    zero=a.land([v==0 for v in shared])
    bad,good=(0x136d0,0x12dca) if reading else (0x13f14,0x13a91)
    branch(m,guard,zero,bad,good,stack,"DH zero check")
    if outcome=="zero":
        finish(bad)
        return
    # The nonzero arm is valid for arbitrary shared bytes at the KDF boundary.
    prk=frame+(0x10f if reading else 0x50)
    shared_copy=frame+(0x40 if reading else 0)
    follow(good,HMAC)
    args(m,[prk,PROVIDER,KEY,shared_copy,32],"handshake extract")
    check_digest(m,KEY,initial[:4],"extract chaining key")
    check_digest(m,shared_copy,shared,"extract shared secret")
    extract=arbitrary_digest(m,prk)
    follow(m.ret(),HMAC)
    first=frame+(0x130 if reading else 0x30)
    label=frame+(0xf if reading else 0x2f)
    args(m,[first,PROVIDER,prk,label,1],"first handshake expansion")
    check_digest(m,prk,extract,"first expansion key")
    m.equal(label,[a.bv(1,8)],"first expansion label")
    next_ck=arbitrary_digest(m,first)
    follow(m.ret(),HMAC)
    second=frame+(0xe0 if reading else 0x100)
    message=frame+(0x10 if reading else 0xa0)
    args(m,[second,PROVIDER,prk,message,33],"second handshake expansion")
    check_digest(m,prk,extract,"second expansion key")
    check_digest(m,message,next_ck,"second expansion prefix")
    m.equal(message+32,[a.bv(2,8)],"second expansion label")
    cipher_key=arbitrary_digest(m,second)
    follow(m.ret(),OPEN if reading else SEAL)
    cipher=frame+(0x10 if reading else 0x30)
    wire_tag=PACKET+32 if reading else frame+0x50
    args(m,[PROVIDER,cipher,0,ad,32,wire_tag if reading else frame+0x9f],"flight cipher arguments")
    check_digest(m,cipher,cipher_key,"flight cipher key")
    check_digest(m,ad,associated,"flight associated data")
    sp=m.get("rsp")
    params=[16,frame+0x12f,0] if reading else [0,wire_tag,16]
    equal(m,[m.mem(sp+i,8) for i in (8,16,24)],[a.bv(v,64) for v in params],"flight cipher slices")
    if reading:
        pc=m.ret()
        tag=a.variable(m.cpu.symbolizeRegister(m.r.al))
        size=a.variable(m.cpu.symbolizeRegister(m.r.rdx))
        follow(pc,0x1328e)
        ok=a.land([(tag & 1)==1,size==0])
        branch(m,0x1328e,ok,0x13294,0x136d8,stack,"authenticated empty payload")
        if outcome=="auth":
            finish(0x136d8)
            return
        pc=0x13294
        expected_tag=packet_tail
    else:
        expected_tag=word(m,wire_tag,16)
        pc=m.ret()
    follow(pc,HASH)
    new_hash=frame+(0xe0 if reading else 0xc0)
    args(m,[new_hash,PROVIDER,ad,32,wire_tag,16],"final transcript operands")
    check_digest(m,ad,associated,"final transcript prefix")
    equal(m,[m.mem(wire_tag,16)],[expected_tag],"final transcript tag")
    transcript=arbitrary_digest(m,new_hash)
    writes=stack+((KEY,KEY+64),)+(((OUTPUT,OUTPUT+33),) if reading else ((PACKET,PACKET+48),))
    follow(m.ret(),RETURN,writes)
    check_digest(m,KEY,next_ck,"committed chaining key")
    check_digest(m,KEY+32,transcript,"committed transcript")
    if reading:
        m.equal(OUTPUT,[a.bv(1,8)],"accepted peer")
        check_digest(m,OUTPUT+1,public_bytes,"returned peer")
    else:
        equal(m,[reg(m,"al"),m.mem(PACKET+32,16)],[a.bv(1,8),expected_tag],"outgoing tag")
        check_digest(m,PACKET,public_bytes,"outgoing public key")
    returned(m,saved)


def cipher_adapter(raw,opening,success=True):
    m,saved=start(raw)
    a=m.a
    obj=PEER
    m.put(PROVIDER+0x30,8,obj)
    m.put(PROVIDER+0x38,8,0x9aea08)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(0xba800,raw[0xba800:0xba820])
    m.setreg("rdi",PROVIDER)
    m.setreg("rsi",KEY)
    key=arbitrary_digest(m,KEY)
    nonce,ad,ad_size,src=[a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in ("rdx","rcx","r8","r9")]
    size=word(m,STACK+8,8)
    dest=word(m,STACK+16,8)
    cap=word(m,STACK+24,8)
    frame=STACK-(0x78 if opening else 0x68)
    stack=((frame-8,STACK),)
    regions=((OPEN,0x4fad8),(SEAL,0x4fb8d),(0x50600,0x5060f))
    pc=OPEN if opening else SEAL
    target=0x50620 if opening else 0x50970
    run(m,pc,target,regions,stack+((obj,obj+32),))
    check_digest(m,obj,key,"installed cipher key")
    if opening:
        args(m,[frame+0x38,obj,nonce,ad,ad_size,src],"Snow open arguments")
        expected=[size,dest,cap]
    else:
        args(m,[obj,nonce,ad,ad_size,src,size],"Snow seal arguments")
        expected=[dest,cap]
    sp=m.get("rsp")
    equal(m,[m.mem(sp+8*i,8) for i in range(1,len(expected)+1)],expected,"Snow output slice")
    pc=m.ret()
    if opening:
        m.put(frame+0x38,1,int(not success))
        store(m,frame+0x40,size-16)
    else:
        set_reg(m,"rax",size+16)
    run(m,pc,RETURN,regions,stack+((obj,obj+32),))
    m.equal(obj,[a.bv(0,8)]*32,"cleared cipher key")
    if opening:
        equal(m,[reg(m,"al")],[a.bv(int(success),8)],"open result discriminant")
        if success:
            equal(m,[reg(m,"rdx")],[size-16],"open result length")
    else:
        equal(m,[reg(m,"rax")],[size+16],"seal result length")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    evidence=json.loads((HERE/"noise-split-evidence.json").read_bytes())
    if digest!=evidence["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different handshake relocation")
    for opening,success in ((False,True),(True,True),(True,False)):
        cipher_adapter(raw,opening,success)
    for reading in (False,True):
        for outcome in (("length","auth") if reading else ())+("absent","zero","success"):
            check(raw,reading,outcome)
    native_sessions=replay(raw,relocs,READ,WRITE)
    rejected=[]
    for addr,reading,label in ((0x13aee,False,"second expansion label"),(0x12e2c,True,"second expansion label"),
                               (0x1328e+1,True,"authenticated empty payload")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            check(bytes(changed),reading,"success")
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted changed handshake")
        rejected.append(hex(addr))
    sources=("noise_handshake.py","native_noise_flights.py","noise_split.py","snow_sha256.py","sha256_digest.py","decrypt_decision.py",
             "chacha_bulk.py","chacha_block.py","entropy.py","noise-split-evidence.json",
             "encrypt-result-evidence.json","decrypt-decision-evidence.json")
    print(json.dumps(dict(service_sha256=digest,native_two_flight_sessions=native_sessions,cipher_adapter_paths=3,write_paths=3,read_paths=5,rejected_mutations=rejected,
          inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources}),indent=2))
