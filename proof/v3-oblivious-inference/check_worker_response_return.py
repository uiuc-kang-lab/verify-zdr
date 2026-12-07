"""Replay authenticated delivery return to the actual worker qualifier call."""
import argparse
from hashlib import sha256
from pathlib import Path

from triton import MemoryAccess
from check_child_start import native_row
from check_genuine_entry import DIRECT_CLIENT, Image, arbitrary, require
from check_recipient_slot_count import Machine, substitute

START,END=0xa72a5d,0xa73121
CONSTRUCT,FREE,CLOSE=0xd11f10,0xa84698,0xde8840
BODY=0x79300000
STACK=0x79006000
CAPTURE=0x79200000
# Separate normalized allocations; the plaintext body remains owned by Response.
BUFFERS={"receive_scratch":(BODY+0x1000,30),"response_wire":(BODY+0x2000,50),
         "request_wire":(BODY+0x3000,1085),"send_scratch":(BODY+0x4000,1065),
         "request_record":(BODY+0x5000,1061)}


def store(m,addr,expr):
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(expr),MemoryAccess(addr,expr.getBitvectorSize()//8))


def setup(m,stack,capture,body,buffers,fd,code=None,used=None):
    # Helper for the optional isolated ABI witness. run() itself changes no incoming state.
    arbitrary(m,stack-128,0x680)
    for reg in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    for addr,width in buffers.values():
        arbitrary(m,addr,width)
    arbitrary(m,body,26)
    a=m.a
    if code is None:
        code=m.arbitrary(stack+0x79)&a.bv(3,8)
        raw=m.arbitrary(stack+0x100)&a.bv(31,8)
        payload=a.ite(a.bvule(raw,a.bv(16,8)),raw,a.bv(16,8))
        used=a.zx(56,a.ite(code==a.bv(0,8),payload,a.bv(0,8)))+10
    else:
        code,used=a.bv(code,8),a.bv(used,64)
    m.assign(body+9,code)
    receive,rwire,swire,send,record=(buffers[n] for n in
        ("receive_scratch","response_wire","request_wire","send_scratch","request_record"))
    for reg,value in (("rsp",stack-32),("rbp",receive[1]),("r15",receive[0]),("r13",26),
                      ("rbx",body),("r12",send[0]),("r14",record[0])):
        m.setreg(reg,value)
    for off,value in ((8,rwire[0]),(0x10,record[1]),(0x18,capture),(0x28,rwire[1]),(0x48,swire[0]),
                      (0x50,swire[1]),(0x58,send[1]),(0x60,26),(0x68,body),(0x70,26),
                      (0x88,receive[1]),(0xc0,record[1]),(0xd8,send[1])):
        m.put(stack+off,8,value)
    m.put(stack+0x380,4,fd)
    m.put(stack+0x78,1,3)
    m.assign(stack+0x79,code)
    store(m,stack+0x80,used)


def run(m,image,stack,capture,body,buffers,fd,runtime=None):
    """Start after the callee RET; stop with register/memory state directly usable at END.

    With runtime unset the five deallocations and successful close have SysV boundary summaries.
    With a runtime handler all its user instruction rows are spliced in order.
    """
    require(m.get("rsp")==stack-32,"different read_and_deliver return frame")
    rr=[(stack-128,stack+0x600),(body,body+26),*((a,a+n) for a,n in buffers.values())]
    ww=list(rr)
    for slot,dest in ((0xeab918,CONSTRUCT),(0xeab878,FREE),(0xeab888,CLOSE)):
        require(image.relative[slot]==dest and m.fixed(m.mem(slot,8))==dest,"different linked callee")
        rr.append((slot,slot+8))
    code,used=m.mem(stack+0x79),m.mem(stack+0x80,8)
    data=[m.mem(body+i) for i in range(26)]
    padding=[m.mem(stack+0x129+i) for i in range(7)]
    rows=[]
    calls=[]
    wire_words={n:m.mem(buffers[n][0]+8,8) for n in ("response_wire","request_wire")}
    pc=START
    while pc!=END:
        require(len(rows)<10000 and (START<=pc<END or CONSTRUCT<=pc<CONSTRUCT+image.sizes[CONSTRUCT]),
                f"unexpected successful continuation {pc:x}")
        rows.append(native_row(m,image.load(pc,15,5),pc,rr,ww))
        pc=m.get("rip")
        if pc==FREE:
            name=list(BUFFERS)[len(calls)]
            addr,size=buffers[name]
            require((m.get("rdi"),m.get("rsi"),m.get("rdx"))==(addr,size,1),"different deallocation")
            if name in ("receive_scratch","send_scratch","request_record"):
                require(all(m.fixed(m.mem(addr+i))==0 for i in range(size)),"scratch reaches free uncleared")
            if name in wire_words:
                m.require(m.mem(addr+8,8)==wire_words[name],"wire comparison word changed before free")
            calls.append((pc,name,addr,size))
            if runtime:
                rows.extend(runtime(m,image,pc,name,fd))
                pc=m.get("rip")
            else:
                pc=m.ret()
            rr.remove((addr,addr+size))
            ww.remove((addr,addr+size))
        elif pc==CLOSE:
            require(len(calls)==5,"different descriptor close order")
            m.require(m.cpu.getRegisterAst(m.r.edi)==fd,"different descriptor close")
            calls.append((pc,"close",fd,0))
            if runtime:
                rows.extend(runtime(m,image,pc,"close",fd))
                pc=m.get("rip")
            else:
                pc=m.ret()
                m.setreg("rax",0)
    require(len(calls)==6 and m.get("rsp")==stack and m.get("r13")==capture,"different qualifier ABI")
    require([m.fixed(m.mem(stack+0x108+i,8)) for i in (0,8,16)]==[26,body,26],"different response backing")
    m.require(m.mem(stack+0x120,8)==used,"different authenticated response extent")
    m.require(m.mem(stack+0x128)==code,"different authenticated response status")
    m.equal(stack+0x129,padding,"response padding changed")
    m.equal(body,data,"authenticated response bytes changed")
    return rows,calls


def specimen(image,code=None,used=None):
    m=Machine(b"")
    for slot in (0xeab918,0xeab878,0xeab888):
        m.put(slot,8,image.relative[slot])
    setup(m,STACK,CAPTURE,BODY,BUFFERS,11,code,used)
    return run(m,image,STACK,CAPTURE,BODY,BUFFERS,11)


def check(client):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    rows,calls=specimen(image)
    require(specimen(image,0,26)==(rows,calls) and specimen(image,3,10)==(rows,calls),
            "different delivery success schedule")
    require(len(rows)==6153,"different caller and constructor instruction count")
    for pc,old,new,reason in ((0xd11f49,"885720","884720","different authenticated response status"),
                              (0xa730f1,"488b8424b0000000","488b8424a8000000",
                               "different authenticated response status")):
        changed=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            specimen(changed)
        except ValueError as error:
            require(str(error)==reason,f"unexpected mutation result: {error}")
        else:
            raise ValueError("altered response materialization passed")
    print(len(rows),calls,flush=True)
    return rows,calls


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    check(cli.parse_args().client)
