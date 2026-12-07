"""Replay the private-ingress recipient's accepted slot callback on arbitrary slot bytes."""
import argparse
from hashlib import sha256
from pathlib import Path
from check_private_ingress_abi import ORIGIN
from check_recipient_slot_count import Image, machine, private_slots, substitute, STATE, STACK, OUTPUT, SLOTS
from check_child_start import native_row
from check_recipient_completion_order import require

START, STOP = 0x1aabb8, 0x1aac91
VALIDATE, BRANCH = 0x1b3ee0, 0x1b44de


def replay(image, payload=None):
    m=machine(image,START,VALIDATE+image.sizes[VALIDATE])
    if payload is None:
        private_slots(m)
    else:
        slots=bytearray(SLOTS)
        for i,demand in enumerate((1,3,1024,1024)):
            used=min(len(payload),demand)
            start=i*1120
            slots[start:start+used]=payload[:used]
            payload=payload[used:]
            slots[start+1088:start+1096]=used.to_bytes(8,"little")
            slots[start+1100]=int(used!=0)|16
        m.cpu.setConcreteMemoryAreaValue(STATE,bytes(slots))
    for name,value in (("rcx",STATE-9),("r14",SLOTS+9),("r12",OUTPUT),("rbx",11),
                       ("r15",OUTPUT+64),("rbp",STATE-9)):
        m.setreg(name,value)
    m.put(STACK+0x80,8,OUTPUT+128)
    m.put(OUTPUT,1,0)
    m.put(OUTPUT+138,1,0)
    got=0x53ca38
    require(image.relative[got]==VALIDATE,"different recipient validator")
    m.put(got,8,VALIDATE)
    wr=[(STACK-512,STACK),(OUTPUT,OUTPUT+1),(OUTPUT+138,OUTPUT+139)]
    rd=wr+[(STACK,STACK+0x88),(STATE,STATE+SLOTS),(got,got+8)]
    rd.extend((base,base+size) for typ,flags,_,base,_,size,_,_ in image.loads if typ==1 and flags==4)
    pc=START
    trace=[]
    decision=None
    while pc!=STOP:
        require(len(trace)<40000 and (START<=pc<=0x1aad69 or VALIDATE<=pc<=0x1b44f0),
                "unexpected recipient callback control")
        if pc==BRANCH:
            flag=m.cpu.getRegisterAst(m.r.zf)
            require(decision is None and flag.isSymbolized()==(payload is None),
                    "unexpected slot validity decision")
            decision=len(trace)+1
            # This branch defines the accepted class. Continue with its successful edge.
            if payload is None:
                m.setreg("zf",0)
            else:
                require(m.get("zf")==0,"valid slots rejected")
        trace.append(native_row(m,image.load(pc,15,5),pc,rd,wr))
        pc=m.get("rip")
    require(decision is not None and m.fixed(m.mem(OUTPUT))==1 and m.fixed(m.mem(OUTPUT+138))==1
            and m.get("r9")==0,"different recipient consumption or acknowledgment")
    return decision,trace


def check(path):
    image=Image(path)
    require(sha256(image.data).hexdigest()==ORIGIN,"different private ingress origin")
    decision,reference=replay(image)
    require((decision,len(reference))==(27764,27784),"different recipient slot instruction counts")
    for payload in (b"",b"2 +"):
        require(replay(image,payload)==(decision,reference),"different accepted slot trace")
    print(f"Accepted slot callback: {len(reference)} instructions, validity branch at {decision}",flush=True)
    changed=substitute(image,0x1aad5e,bytes.fromhex("41c6470a01"),bytes.fromhex("41c6470a00"))
    try:
        replay(changed)
    except ValueError as error:
        require(str(error)=="different recipient consumption or acknowledgment","unexpected control failure")
    else:
        raise ValueError("altered callback acknowledged")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin",type=Path)
    check(cli.parse_args().origin)
