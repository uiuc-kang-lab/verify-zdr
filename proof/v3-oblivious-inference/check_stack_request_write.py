"""Replay the candidate's framed request through its stream writes from a live worker call."""
import argparse
from hashlib import sha256
from pathlib import Path
from json import dumps

from check_public_fixture_input import fixture
from check_service_response_wire import transcript
from check_genuine_entry import Image,require
from check_stack_response_wire import PIN,SEND,STACK,replay
from check_stack_receive_entry import TLS,CIPHER
from check_recipient_slot_count import substitute
from check_worker_provider_fixture import Provider
from check_worker_request_write import retired_row,vector_row


class Reached(Exception):
    pass


def observe(m,image,rr,ww,grants,prepared=None,live=False):
    sp=m.get("rsp")
    return_pc=m.fixed(m.mem(sp,8))
    channel=m.get("rsi")
    payload=m.get("r8")
    identity=m.get("rcx")
    record,scratch,wire=[m.fixed(m.mem(sp+i,8)) for i in (8,24,40)]
    result=m.get("rdi")
    require(m.get("rip")==SEND and m.get("r9")==1052 and
            [m.fixed(m.mem(sp+i,8)) for i in (16,32,48)]==[1061,1065,1085],
            "different request buffers")
    rr.extend([(TLS-0x40,TLS+0x1000),(CIPHER,CIPHER+32),(STACK-0x5000,STACK+8)])
    ww.extend([(TLS-0x40,TLS+0x1000),(CIPHER,CIPHER+32),(STACK-0x5000,STACK+8)])
    for typ,mode,offset,base,_,n,mem,_ in image.loads:
        if typ==1 and mode in (4,6):
            rr.append((base,base+mem))
            m.cpu.setConcreteMemoryAreaValue(base,image.data[offset:offset+n])
    for addr,value in image.relative.items():
        m.put(addr,8,value)
    for addr,resolver,target in [(0xeadb18,0xdc14c0,0xdc7210),(0xeadb20,0xdc1e60,0xdc93c0)]:
        require(image.irelative[addr]==resolver,"different libc memory resolver")
        m.put(addr,8,target)
    m.setreg("fs",TLS)
    m.put(TLS+16,8,TLS)
    m.put(TLS,8,TLS)
    m.put(0xeb5a78,1,0)
    require(image.relative[0xeac898]==0xeb6140,"different Rust error-function slot")
    ww.append((0xeb6140,0xeb6148))
    for addr in (0xeb4728,0xeb4738,0xeb9d00):
        m.put(addr,8,4096)
    m.put(0xeb3ca4,2,0x0101)
    for off,width,value in ((0xb0,8,CIPHER),(0xb8,8,0xea5098),(0x120,1,0),(0x121,1,0),(0x122,1,0),(0x123,1,0)):
        m.put(channel+off,width,value)
    require([image.relative[0xea5098+i] for i in (32,40,48)]==[0xd14160,0xd144d0,0xd14180],
            "different cipher vtable")
    if prepared is not None:
        provider,body,key=prepared
        if live:
            m.equal(payload,[m.a.bv(v,8) for v in body],"worker lost prepared payload")
            m.equal(channel,[m.a.bv(v,8) for v in key],"worker lost outgoing key")
        else:
            m.cpu.setConcreteMemoryAreaValue(payload,body)
            m.cpu.setConcreteMemoryAreaValue(channel,key)
    else:
        for i in range(1052):
            m.arbitrary(payload+i)
    key=[m.mem(channel+i) for i in range(32)]
    original=[m.mem(payload+i) for i in range(1052)]
    ident=[m.mem(identity+i) for i in range(8)]
    expected=[m.a.bv(1,8),*ident,*original]
    pc=SEND
    rows=[]
    used=0
    issued=[]
    cipher=None
    while pc!=return_pc:
        require(len(rows)<20000+150*len(grants),f"unexpected candidate send loop {pc:x}")
        if pc==0xd144d0:
            require((m.get("rdi"),m.get("rsi"),m.get("rcx"),m.get("r8"),m.get("r9"))==
                    (CIPHER,0,0,scratch,1065),"different request seal operands")
            m.equal(CIPHER,key,"wrong outgoing key")
            m.equal(scratch,[m.a.bv(v,8) for v in (1061).to_bytes(4,"big")]+expected,
                    "different provider request")
            top=m.get("rsp")
            require(m.fixed(m.mem(top+8,8))==wire+4 and m.fixed(m.mem(top+16,8))==1081,
                    "different provider output")
            if prepared is not None:
                cipher=provider.encrypt(bytes(m.fixed(v) for v in key),bytes(m.fixed(m.mem(scratch+i)) for i in range(1065)))
        if pc==0xa7a77a and cipher is not None:
            require(m.get("rax")==len(cipher)==1081,"different native cipher width")
            m.cpu.setConcreteMemoryAreaValue(wire+4,cipher)
        if image.load(pc,2,5)==b"\x0f\x05":
            require((m.get("rax"),m.get("rdi"),m.get("rsi"),m.get("rdx"),m.get("r10"),m.get("r8"),m.get("r9"))==
                    (44,11,wire+used,1085-used,0x4000,0,0),"different request write arguments")
            require(bytes(m.fixed(m.mem(wire+i)) for i in range(4))==(1081).to_bytes(4,"big"),
                    "different wire header")
            require(len(issued)<len(grants),"missing public write grant")
            if not issued:
                require(all(m.fixed(m.mem(a+i))==0 for a,n in ((scratch,1065),(record,1061),(CIPHER,32)) for i in range(n)),
                        "uncleared request storage")
                if cipher is not None:
                    require(bytes(m.fixed(m.mem(wire+4+i)) for i in range(1081))==cipher,"wrong ciphertext on stream")
            n=grants[len(issued)]
            require(n==-4 or 0<n<=1085-used,"invalid public write grant")
            used+=max(n,0)
            rows.append((pc,[],[]))
            issued.append(len(rows))
            m.setreg("rax",n%(1<<64))
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
            continue
        try:
            code=image.load(pc,15,5)
            row=vector_row(m,code,pc,rr) if 0xd14000<=pc<0xd1bc00 and code[0] in (0xc4,0xc5) else None
            if row is None:
                row,pc=retired_row(m,image,pc,rr,ww)
            else:
                pc=m.get("rip")
        except ValueError as err:
            raise ValueError(f"{err} at {pc:x} after {len(rows)}") from err
        rows.append(row)
    require(used==1085 and len(issued)==len(grants) and m.get("rsp")==sp+8 and m.get("rax")==result and
            m.fixed(m.mem(result+0x12b))!=2,"incomplete candidate request")
    m.equal(result,ident,"wrong identity on pending receive")
    return rows,issued


def live_sender(peer,grants=(1085,)):
    """Return an on_send callback that carries the actual pending session back into replay."""
    def on_send(m,image,rr,ww):
        ctx=m.get("rsi")
        payload=m.get("r8")
        ident=image.load(m.get("rcx"),8,4)
        sp=m.get("rsp")
        pending=m.get("rdi")
        wire=m.fixed(m.mem(sp+40,8))
        m.equal(payload,[m.a.bv(v,8) for v in peer.payload],"different prepared worker input")
        m.equal(ctx,[m.a.bv(v,8) for v in peer.outgoing+peer.incoming],"different worker session keys")
        # Qualify the initial session and owner allocation class at the send ABI.
        channel=bytearray(peer.initial_channel.raw)
        require(channel[:64]==peer.outgoing+peer.incoming and channel[0x120:0x124]==bytes(4)
                and channel[0x128:0x130]==bytes.fromhex("1c04000010000000"),"wrong initial peer channel")
        for off,address,table in [(0x80,1,0xea4fc8),(0x90,0x64500000,0xea4f68),
                                  (0xa0,0x64600000,0xea4fe8),(0xb0,CIPHER,0xea5098)]:
            channel[off:off+16]=address.to_bytes(8,"little")+table.to_bytes(8,"little")
        m.cpu.setConcreteMemoryAreaValue(ctx,channel)
        rows,steps=observe(m,image,rr,ww,grants,(peer.provider,peer.payload,peer.outgoing),live=True)
        frame=bytes(m.fixed(m.mem(wire+i)) for i in range(1085))
        require(peer.send(ident,peer.payload)==frame,"candidate local stream and original worker frame differ")
        channel[0x120]=1
        # The Rust pending type packs the original state through the response limit.
        m.equal(pending,[m.a.bv(v,8) for v in ident+channel[:0x123]],"different pending identity or channel")
        require(m.fixed(m.mem(pending+0x12b))==channel[0x123] and
                m.fixed(m.mem(pending+0x12c,4))==int.from_bytes(channel[0x124:0x128],"little") and
                m.fixed(m.mem(pending+0x130,4))==16,"different pending mode or response limit")
        peer.sender_rows=rows
        peer.sender_cuts=steps
        peer.live_pending=True
        return True
    return on_send


def run(image,grants,prepared=None):
    def on_send(m,image,rr,ww):
        raise Reached(observe(m,image,rr,ww,grants,prepared))
    try:
        replay(image,16,on_send=on_send)
    except Reached as end:
        return end.args[0]
    raise ValueError("missing worker send")


def check(image):
    require(sha256(image.data).hexdigest()==PIN,"different inline-wire client")
    provider=Provider(image)
    samples=[None]
    for arm in (0,1):
        admitted,body,_,_=provider.prepare(fixture(arm))
        require(admitted==(arm==0),"different candidate tokenizer result")
        samples.append((provider,body,transcript()[-2]))
    classes=[
        ([1085],[15301],15443,"912fd81cc610c2c80ca70197f7399250d001590d649f80605c683fdc3897af97"),
        ([1,512,572],[15301,15398,15495],15637,"2aa019086a1f307d0cec412a9d99dcb98fda046eea59f771d98d16210dbd050f"),
        ([-4,1,-4,1084],[15301,15462,15559,15712],15854,"836fcdecd942715d5fd312696eee2618185f6f18aedf6491bf5a78ed94e9fdff"),
    ]
    traces=[]
    for grants,cuts,count,pin in classes:
        reference=None
        for sample in samples:
            rows,issued=run(image,grants,sample)
            require(issued==cuts and len(rows)==count and (reference is None or rows==reference),
                    "different candidate sender trace")
            reference=rows
        require(sha256(dumps(rows,separators=(",",":")).encode()).hexdigest()==pin,
                "different candidate sender instruction or memory address")
        traces.append(rows)
    for pc,old,new,reason in [(0xa7a762,"31d2","b201","different request seal operands"),
                              (0xa7dd05,"498d342e","498d342f","different request write arguments")]:
        bad=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            run(bad,[1085])
        except ValueError as err:
            require(str(err).startswith(reason),f"unexpected negative sender result {err}")
        else:
            raise ValueError("changed candidate sender accepted")
    from check_stack_send_table import validate
    validate(traces)
    return traces


def check_live(image,service):
    from check_stack_client_transport import Exchange
    from check_stack_response_table import validate
    for arm in (0,1):
        peer=Exchange(image,service,arm)
        try:
            rows,frees=replay(image,16,peer=peer,on_send=live_sender(peer))
            require(peer.live_pending and len(peer.sender_rows)==15443 and peer.sender_cuts==[15301]
                    and len(frees)==4,"different resumed worker path")
            validate(rows)
        finally:
            peer.framed.close()


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("--service",type=Path)
    args=cli.parse_args()
    image=Image(args.client)
    print([len(t) for t in check(image)],flush=True)
    if args.service is not None:
        check_live(image,args.service)
        print("Both native pending sessions returned to the caller",flush=True)
