"""Replay the genuine candidate caller's choice of wire storage and all its successful frees."""
import argparse
from hashlib import sha256
from pathlib import Path
import json

from check_child_start import native_row
from check_genuine_entry import Image,arbitrary,require
from check_recipient_slot_count import Machine,substitute
from check_stack_response_table import validate
from check_worker_response_return import store
from check_worker_response_publish import expected_fields

PIN="e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43"
START=0xa71550
END=0x61000000
STACK=0x62010008
CAPTURE=0x63000000
SESSION=CAPTURE+0x20
SLOT=0x63100000
ARG=0x63200000
HEAP=0x64000000
COPY=0x65000000
SECRET,ALLOC,SHIM,FREE=0xd12760,0xa85690,0xa85695,0xa85680
SEND,RECEIVE,CONSTRUCT=0xa7db10,0xa7d510,0xd12f10


def replay(image,limit,*,status=None,early=True,peer=None,on_receive=None,on_send=None):
    m=Machine(b"")
    for reg in ("rax","rbx","rcx","rdx","rdi","rsi","rbp",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    stack_range=(STACK-0x1000,STACK+8)
    rr=[stack_range,(CAPTURE,CAPTURE+0x160),(SLOT,SLOT+56),(ARG,ARG+1052),(0xeb9c28,0xeb9c30)]
    ww=[stack_range,(SLOT,SLOT+56)]
    rr.append((0xad810,0xad820))
    m.cpu.setConcreteMemoryAreaValue(0xad810,image.load(0xad810,16,4))
    m.put(0xeb9c28,8,0)
    m.put(SLOT,4,0);m.put(SLOT+4,1,0);m.put(SLOT+8,8,(1<<64)-1)
    for address in (0xeac878,0xeac8b0,0xeac8b8,0xeac8f0,0xeac8f8,0xeacba8,0xeac988,0xeac910):
        m.put(address,8,image.relative[address])
        rr.append((address,address+8))
    require(image.irelative[0xeadb18]==0xdc14c0,"different memcpy slot")
    m.put(0xeadb18,8,COPY)
    rr.append((0xeadb18,0xeadb20))
    arbitrary(m,STACK-0x1000,0x1000)
    arbitrary(m,SESSION,304)
    m.put(SESSION+0x128,4,1052)
    m.put(SESSION+0x12c,4,limit)
    m.put(STACK,8,END)
    m.put(CAPTURE,8,2000);m.put(CAPTURE+8,8,SLOT)
    m.put(CAPTURE+16,8,ARG);m.put(CAPTURE+24,8,1052)
    m.put(CAPTURE+0x150,4,11)
    m.assign(CAPTURE+0x158,m.arbitrary(CAPTURE+0x158)&m.a.bv(1,8))
    if peer is not None:
        m.cpu.setConcreteMemoryAreaValue(ARG,peer.payload)
        m.cpu.setConcreteMemoryAreaValue(SESSION,peer.outgoing+peer.incoming)
        m.put(CAPTURE+0x158,1,int(peer.admitted))
    m.setreg("rsp",STACK);m.setreg("rdi",CAPTURE)
    functions=(0xa7cc30,START,CONSTRUCT,0xa7b590,0xa7b5a0,0xa7e1a0,0xa73db0,0xa83740)
    regions=[(addr,addr+image.sizes[addr]) for addr in functions]
    allocations=[]
    frees=[]
    grants=[]
    rows=[]
    pc=0xa7cc30
    while pc!=END:
        require(len(rows)<9000 and any(low<=pc<high for low,high in regions),f"unexpected caller continuation {pc:x}")
        rows.append(native_row(m,image.load(pc,15,5),pc,rr,ww))
        pc=m.get("rip")
        if pc==COPY:
            dst,src,n=[m.get(r) for r in ("rdi","rsi","rdx")]
            require(n in (328,304,291) and any(a<=src and src+n<=b for a,b in rr)
                    and any(a<=dst and dst+n<=b for a,b in ww),"invalid caller copy")
            for i in range(n):
                m.assign(dst+i,m.mem(src+i))
            value=dst
        elif pc in (SECRET,ALLOC):
            n=m.get("rsi" if pc==SECRET else "rdi")
            require(n in (1061,1065,1085,limit+10,limit+14,limit+34),"unexpected allocation width")
            base=HEAP+len(allocations)*0x10000
            allocations.append((base,n))
            rr.append((base,base+n));ww.append((base,base+n))
            if pc==SECRET:
                dst=m.get("rdi")
                for off,x in ((0,n),(8,base),(16,n)):
                    m.put(dst+off,8,x)
                value=dst
            else:
                require(m.get("rsi")==1,"different wire alignment")
                value=base
        elif pc==SHIM:
            value=None
        elif pc==SEND:
            require(not grants and [n for _,n in allocations]==[1061,1065,1085],"different request buffers")
            dest=m.get("rdi")
            for base,n in allocations:
                arbitrary(m,base,n)
            sp=m.get("rsp")
            return_pc=m.fixed(m.mem(sp,8))
            if on_send is not None and on_send(m,image,rr,ww):
                require(m.get("rip")==return_pc and m.get("rsp")==sp+8 and m.get("rax")==dest
                        and m.fixed(m.mem(dest+0x12b))!=2,"native sender did not return a pending request")
                # Resume the outer caller's existing memcpy ABI model.
                m.put(0xeadb18,8,COPY)
                grants.append("send")
                pc=return_pc
                continue
            if peer is not None:
                require(m.get("r8")==ARG and m.get("r9")==1052,"different worker request payload")
                ctx=m.get("rsi")
                require(bytes(m.fixed(m.mem(ctx+i)) for i in range(64))==peer.outgoing+peer.incoming,
                        "different worker transport keys")
                identity=image.load(m.get("rcx"),8,4)
                payload=bytes(m.fixed(m.mem(ARG+i)) for i in range(1052))
                frame=peer.send(identity,payload)
                m.cpu.setConcreteMemoryAreaValue(allocations[2][0],frame)
            arbitrary(m,dest,0x138)
            m.put(dest+0x12b,1,0)
            grants.append("send")
            value=dest
        elif pc==RECEIVE:
            if on_receive is not None:
                on_receive(m,image,rr,ww)
            sp=m.get("rsp")
            dst,wire,n=m.get("rdi"),m.get("rcx"),m.get("r8")
            body=m.fixed(m.mem(sp+16,8))
            require(grants==["send"] and body==allocations[-1][0] and
                    m.fixed(m.mem(sp+24,8))==limit+10 and n==limit+34,"wrong receive ABI")
            if limit==16:
                require(stack_range[0]<=wire and wire+n<=STACK and len(allocations)==5,
                        "response wire is not inline")
            else:
                require((wire,n)==allocations[3] and len(allocations)==6,"wrong dynamic response wire")
            arbitrary(m,allocations[-2][0],limit+14)
            arbitrary(m,wire,n)
            arbitrary(m,body,limit+10)
            code=m.arbitrary(body+9)&m.a.bv(3,8)
            if status is not None:
                code=m.a.bv(status,8)
            raw=m.arbitrary(body)
            bounded=m.a.ite(m.a.bvule(raw,m.a.bv(limit,8)),raw,m.a.bv(limit,8))
            used=m.a.zx(56,m.a.ite(code==m.a.bv(0,8),bounded,m.a.bv(0,8)))+10
            if peer is not None:
                frame,record=peer.receive()
                m.cpu.setConcreteMemoryAreaValue(wire,frame)
                m.cpu.setConcreteMemoryAreaValue(body,record)
                code=m.mem(body+9)
                used=m.a.bv(len(record),64)
            m.assign(body+9,code)
            data=[m.mem(body+i) for i in range(limit+10)]
            m.put(dst,1,3);m.assign(dst+1,code);store(m,dst+8,used)
            value=dst
            if limit>=16:
                ready=expected_fields(m,body,code,used,m.mem(CAPTURE+0x158),early)
            else:
                ready=m.a.bv(0,8)
            grants.append("receive")
        elif pc==0xde9840:
            require(m.get("edi")==11 and grants==["send","receive"],"different stream close")
            grants.append("close")
            value=0
        elif pc==0xde6b00:
            require(m.get("edi")==1 and grants==["send","receive","close"],"different publication clock")
            ts=m.get("rsi")
            require(stack_range[0]<=ts and ts+16<=STACK,"invalid clock buffer")
            m.put(ts,8,0);m.put(ts+8,8,1999 if early else 2000)
            grants.append("clock")
            value=0
        elif pc==FREE:
            ptr,n,align=[m.get(r) for r in ("rdi","rsi","rdx")]
            require(align==1 and (ptr,n) in allocations[:-1] and ptr not in frees,"unexpected caller free")
            if (ptr,n) in (allocations[0],allocations[1],allocations[-2]):
                require(all(m.fixed(m.mem(ptr+i))==0 for i in range(n)),"private scratch not cleared")
            rr.remove((ptr,ptr+n));ww.remove((ptr,ptr+n));frees.append(ptr)
            value=None
        else:
            continue
        pc=m.ret()
        for reg in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11","cf","of","zf","sf","af","pf",
                    *(f"zmm{i}" for i in range(32))):
            m.cpu.symbolizeRegister(getattr(m.r,reg))
        if value is not None:
            m.setreg("rax",value)
    require(grants==["send","receive","close","clock"] and frees==[a for a,_ in reversed(allocations[:-1])],
            "different buffer lifetimes")
    require(m.get("rax")==0 and m.fixed(m.mem(SLOT,4))==0 and [m.fixed(m.mem(SLOT+8+off,8)) for off in (0,8,16)]==
            [limit+10,body,limit+10],"different response ownership")
    m.require(m.mem(SLOT+40)==code,"different response status")
    m.require(m.mem(SLOT+32,8)==used,"different response length")
    m.equal(body,data,"changed delivered response")
    m.require(m.mem(SLOT+48)==ready,"different published readiness")
    if peer is not None:
        require(m.fixed(m.mem(SLOT+48))==int(peer.expected_ready and early),"different real service readiness")
    return rows,frees


def check(client,trace):
    image=Image(client)
    require(sha256(image.data).hexdigest()==PIN,"different inline-buffer client")
    for limit in (15,16,17):
        rows,frees=replay(image,limit)
        require(replay(image,limit,status=3)==(rows,frees),"different private response trace")
        caller=sum(START<=pc<START+image.sizes[START] or CONSTRUCT<=pc<CONSTRUCT+image.sizes[CONSTRUCT] for pc,_,_ in rows)
        require(caller=={15:6274,16:6271,17:6290}[limit],"different successful caller count")
        require(replay(image,limit,early=False)==(rows,frees),"different deadline trace")
        if limit==16:
            validate(rows)
        if limit==16 and trace:
            trace.write_text(json.dumps(rows,separators=(",",":"))+"\n")
        print(limit,caller,len(rows),len(frees),flush=True)
    altered=substitute(image,0xa7177c,bytes.fromhex("4883fb10"),bytes.fromhex("4883fb11"))
    try:
        replay(altered,16)
    except ValueError as error:
        require(str(error)=="response wire is not inline",f"unexpected mutation: {error}")
    else:
        raise ValueError("altered inline buffer threshold passed")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--trace",type=Path)
    args=parser.parse_args()
    check(args.client,args.trace)
