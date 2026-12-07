"""Run the candidate stack-wire worker's live receive ABI to its native decrypt provider."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_child_start import native_row
from check_genuine_entry import Image,require
from check_recipient_slot_count import substitute
from check_stack_response_wire import replay,RECEIVE,STACK,PIN

CIPHER=0x64300000
TLS=0x64400000


class Reached(Exception):
    pass


def observe(m,image,rr,ww,grants):
    require(m.get("rip")==RECEIVE and grants and all(n>0 for n in grants) and sum(grants)==50,
            "expected positive receive grants totaling 50")
    sp=m.get("rsp")
    session=m.get("rsi")
    wire=m.get("rcx")
    body=m.fixed(m.mem(sp+16,8))
    intermediate=m.get("r9")
    io=m.get("rdx")
    require(m.get("r8")==50 and m.fixed(m.mem(sp+8,8))==30 and m.fixed(m.mem(sp+24,8))==26,
            "wrong candidate receive dimensions")
    require(STACK-0x1000<=wire and wire+50<=STACK and m.fixed(m.mem(m.fixed(m.mem(io,8)),4))==11,
            "unexpected inline wire or stream")
    # The worker's SEND grant has returned a pending session. Instantiate its
    # public approval, unused receive nonce and live cipher object. Keep its
    # directional key and every received ciphertext byte independent.
    for offset,width,value in [(0x130,4,16),(8+0x121,1,0),(8+0x122,1,0),(8+0xb0,8,CIPHER)]:
        m.put(session+offset,width,value)
    decrypt=0xd14180
    vtable, = [slot-0x30 for slot,target in image.relative.items() if target==decrypt and
               image.relative.get(slot-0x10)==0xd14160 and image.relative.get(slot-8)==0xd144d0]
    m.put(session+8+0xb8,8,vtable)
    key=[m.mem(session+8+0x20+i) for i in range(32)]
    rr.extend([(TLS,TLS+0x1000),(CIPHER,CIPHER+32),(STACK-0x3000,STACK+8)])
    ww.extend([(TLS,TLS+0x1000),(CIPHER,CIPHER+32),(STACK-0x3000,STACK+8)])
    m.setreg("fs",TLS)
    m.put(TLS+16,8,TLS)
    # The normal threaded cancellation state, warm global IFUNCs and
    # concrete image relocations are shared runtime premises.
    for typ,mode,offset,base,_,n,mem,_ in image.loads:
        if typ==1 and mode in (4,6):
            rr.append((base,base+mem))
            m.cpu.setConcreteMemoryAreaValue(base,image.data[offset:offset+n])
    for addr,value in image.relative.items():
        m.put(addr,8,value)
    for addr,resolved,target in [(0xeadb18,0xdc14c0,0xdc7210),(0xeadb20,0xdc1e60,0xdc93c0)]:
        require(image.irelative[addr]==resolved,"different libc memory resolver")
        m.put(addr,8,target)
    m.put(0xeb5a78,1,0)
    for addr in (0xeb4728,0xeb4738,0xeb9d00):
        m.put(addr,8,4096)
    pc=RECEIVE
    rows=[]
    offset=0
    pending=list(grants)
    while pc!=decrypt:
        require(len(rows)<6000,f"unexpected pending receive loop at {pc:x}")
        if image.load(pc,2,5)==b"\x0f\x05":
            require(m.get("rax")==45 and m.get("rdi")==11 and m.get("rsi")==wire+offset and
                    m.get("rdx")==50-offset and all(m.get(reg)==0 for reg in ("r10","r8","r9")),
                    "wrong receive syscall or buffer")
            n=pending.pop(0)
            for i in range(offset,offset+n):
                if i<4:
                    m.put(wire+i,1,(46).to_bytes(4,"big")[i])
                else:
                    m.arbitrary(wire+i)
            offset+=n
            rows.append((pc,[],[]))
            m.setreg("rax",n)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
        else:
            code=image.load(pc,15,5)
            row=native_row(m,code,pc,rr,ww)
            while m.get("rip")==pc:
                require(code[:2] in (b"\xf3\xa4",b"\xf3\xaa") or code[:3] in (b"\xf3\x48\xa5",b"\xf3\x48\xab"),"unrecognized repeated instruction")
                extra=native_row(m,code,pc,rr,ww)
                row=(pc,row[1]+extra[1],row[2]+extra[2])
            pc=m.get("rip")
            rows.append(row)
    top=m.get("rsp")
    require(not pending and offset==50 and m.get("rsi")==CIPHER and m.get("rdx")==m.get("r8")==0
            and m.get("r9")==wire+4 and m.fixed(m.mem(top+8,8))==46
            and m.fixed(m.mem(top+16,8))==intermediate and m.fixed(m.mem(top+24,8))==30,
            "wrong native response provider entry")
    m.equal(CIPHER,key,"response provider lacks the directional session key")
    require(body!=intermediate and sp-0x10000<wire<STACK,"wrong working wire allocation")
    return rows


def check(image,grants):
    def continuation(m,image,rr,ww):
        raise Reached(observe(m,image,rr,ww,grants))
    try:
        replay(image,16,on_receive=continuation)
    except Reached as end:
        return end.args[0]
    raise ValueError("worker never entered the receive path")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    args=cli.parse_args()
    image=Image(args.client)
    require(sha256(image.data).hexdigest()==PIN,"wrong candidate client")
    cases=[
        ([50],405,"28efb7328af3e5b4d7d43779a4aaf1d115988288c1ae671da9942bd004a6d3ec"),
        ([4,17,29],601,"1265530d4dc603daa57f3bf8c75c92aa3e3080dae1e35d82c96796f748c1e2f3"),
        ([1]*50,5207,"67917cb41a81fb16204f798811a8d5cf4bf357f918a5ac15c5cb667b13ba576e"),
    ]
    for grants,count,expected in cases:
        rows=check(image,grants)
        actual=sha256(b"".join(pack("<Q",row[0]) for row in rows)).hexdigest()
        require(len(rows)==count and actual==expected,"different live candidate receive trace")
        print(len(grants),len(rows),actual)
    for pc,old,new in ((0xa7a59e,"31d2","b201"), (0xa7a583,"4983c504","4983c505")):
        try:
            check(substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new)),[50])
        except ValueError as err:
            require(str(err)=="wrong native response provider entry",f"unexpected failure {err}")
        else:
            raise ValueError("changed candidate decrypt argument passed")
