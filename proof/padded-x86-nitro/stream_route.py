"""Trace a successful accept4 result into the measured worker's socket syscalls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from entropy import HERE, Machine, RELOCS, STACK
from triton import MemoryAccess

SYSCALL = 0xa8253
BASE = STACK-8
SLOTS = {
    0x9b19b0:0x1d240, 0x9b18d0:0xa4c4e, 0x9b1a40:0xa8b2d,
    0x9b1638:0x208f0, 0x9b1be8:0x4ae40, 0x9b1ca8:0x1d470,
    0x9b1e78:0x1d4c0, 0x9b1598:0xa4d6e, 0x9b19d0:0xa4da7,
    0x9b1490:0xa807a, 0x9b1df8:0x653f0,
    0x9b1c40:0xa24e3, 0x9b1600:0x1d560, 0x9b1718:0x1d510,
    0x9b1c58:0x11890, 0x9b1af8:0xaf0f0, 0x9ac850:0x1d540,
    0x9b2b78:0x9b0918, 0x9b13c0:0x4cf20, 0x9b1f60:0x21f70,
}
BUFFER = 0x61000000
STOP = 0x6ffffff0


def reg(m, name):
    return m.cpu.getRegisterAst(getattr(m.r,name))


def set_expr(m, name, value):
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value),getattr(m.r,name))


def reach(m, pc, end, limit=600):
    for _ in range(limit):
        if pc==end:
            return pc
        pc=m.step(pc)
    raise ValueError("failed to reach "+hex(end))


def kernel_return(m, value):
    set_expr(m,"rax",value)
    for name in ("rcx","r11"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    return SYSCALL+2


def accepted(raw, first_error=None, fallback_refused=False):
    m=Machine(raw)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    tls=BUFFER+0x300000
    m.setreg("fs",tls)
    m.put(tls,8,tls)
    m.setreg("rsp",BASE)
    m.setreg("r15",BASE+0x10)
    m.cpu.symbolizeMemory(MemoryAccess(BUFFER,4))
    listener=m.a.zx(1,m.a.extract(30,0,m.mem(BUFFER,4)))
    for i in range(4):
        m.assign(BASE+0x394+i,m.a.extract(8*i+7,8*i,listener))
    reach(m,0x15b64,SYSCALL)
    m.require(reg(m,"rdi")==m.a.zx(32,listener),"wrong listener at accept4")
    if (m.get("rax"),m.get("r10"),m.fixed(m.mem(m.get("rdx"),4)),m.fixed(m.mem(m.get("rsi"),2)))!=(288,0x80000,16,40):
        raise ValueError("different accept4 arguments")
    # Linux supplies a newly allocated nonnegative descriptor, distinct from
    # every live descriptor in this process. Its numerical value is symbolic.
    m.cpu.symbolizeMemory(MemoryAccess(BUFFER+8,4))
    fd=m.a.zx(33,m.a.extract(30,0,m.mem(BUFFER+8,4)))
    pc=SYSCALL
    if first_error is not None:
        seed=m.a.zx(48,m.a.extract(15,0,fd))
        # Cover every error other than EINVAL and ENOSYS on the immediate
        # refusal path. The latter two enter musl's ordinary accept fallback.
        if first_error=="other":
            rank=m.a.bvurem(seed,m.a.bv(4093,64))
            error=rank+m.a.ite(m.a.bvult(rank,m.a.bv(21,64)),m.a.bv(1,64),
                               m.a.ite(m.a.bvult(rank,m.a.bv(36,64)),m.a.bv(2,64),m.a.bv(3,64)))
        else:
            error=m.a.bv(first_error,64)
        pc=kernel_return(m,-error)
        if first_error in (22,38):
            reach(m,pc,SYSCALL)
            if m.get("rax")!=43:
                raise ValueError("different accept fallback")
            m.require(reg(m,"rdi")==m.a.zx(32,listener),"different fallback listener")
            pc=SYSCALL
            if fallback_refused:
                error=m.a.bv(1,64)+m.a.bvurem(seed,m.a.bv(4095,64))
                pc=kernel_return(m,-error)
        if pc!=SYSCALL:
            reach(m,pc,0x15b96)
            if m.get("rsp")!=BASE or m.fixed(m.mem(BASE+0x390,4))!=1:
                raise ValueError("failed accept selected a stream")
            return
    peer=m.get("rsi")
    for i in range(16):
        m.arbitrary(peer+i)
    pc=kernel_return(m,fd)
    if first_error is not None:
        reach(m,pc,0xa4cdd)
        m.require(reg(m,"rdi")==fd,"fcntl used different accepted socket")
        if (m.get("rax"),m.get("rsi"),m.get("rdx"))!=(72,2,1) or raw[0xa4cdd:0xa4cdf]!=b"\x0f\x05":
            raise ValueError("different fallback descriptor flags")
        m.cpu.symbolizeRegister(m.r.rax)
        m.cpu.symbolizeRegister(m.r.rcx)
        m.cpu.symbolizeRegister(m.r.r11)
        pc=0xa4cdf
    reach(m,pc,0xa8b2d)
    m.require(reg(m,"edi")==listener,"worker closed a different listener")
    reach(m,0xa8b2d,SYSCALL)
    m.require(reg(m,"rdi")==m.a.zx(32,listener),"different listener close syscall")
    if m.get("rax")!=3:
        raise ValueError("missing listener close syscall")
    pc=kernel_return(m,m.a.bv(0,64))
    reach(m,pc,0x208f0)
    pc=m.ret()  # successful model verification
    m.put(BASE+0x390,8,1)
    reach(m,pc,0xa8023)
    for dst,src,n in ((BASE+0x268,BASE+0x3a8,0x90),(BASE+0x3a8,BASE+0x11478,0x11050)):
        if (m.get("rdi"),m.get("rsi"),m.get("rdx"))!=(dst,src,n):
            raise ValueError("changed model storage extent")
        m.cpu.setConcreteMemoryAreaValue(dst,m.cpu.getConcreteMemoryAreaValue(src,n))
        pc=m.ret()
        if n==0x90:
            reach(m,pc,0x4ae40)
            m.put(m.get("rdi"),8,1)
            pc=m.ret()
            reach(m,pc,0xa8023)
    reach(m,pc,0x1a570)
    pc=m.ret()
    m.setreg("eax",1)
    reach(m,pc,0x14710)
    owner=m.get("rdi")
    m.require(m.mem(owner,4)==m.a.extract(31,0,fd),"worker changed the accepted descriptor")
    reach(m,0x14710,0x4f3f0)
    dest=m.get("rdi")
    m.put(dest,8,1)
    pc=m.ret()
    reach(m,pc,0x14841)
    wrapper=m.get("rsi")
    if m.fixed(m.mem(wrapper,8))!=owner:
        raise ValueError("stream wrapper lost accepted socket")
    return m,fd,wrapper


def check_bytes(m,addr,data,reason):
    if m.cpu.getConcreteMemoryAreaValue(addr,len(data))!=data:
        raise ValueError(reason)
    offset=0
    while offset<len(data):
        size=1 << min(6,(len(data)-offset).bit_length()-1)
        word=m.mem(addr+offset,size)
        if word.isSymbolized():
            expected=int.from_bytes(data[offset:offset+size],"little")
            m.require(word==m.a.bv(expected,size*8),reason)
        offset+=size


def io(m,pc,fd,wire,write,finish,head=True):
    # Run through the real socket wrappers, musl and the actual retry loops.
    # Split both header and body to force nonzero cursors. Payload and syscall
    # return contracts are supplied at the kernel boundary.
    offset=0
    calls=[]
    for _ in range(1800):
        if pc==finish:
            if offset!=len(wire):
                raise ValueError("incomplete frame")
            return calls
        if pc==SYSCALL:
            m.require(reg(m,"rdi")==fd,"socket syscall used different descriptor")
            if (m.get("rax"),m.get("r10"),m.get("r8"),m.get("r9"))!=((44,0x4000,0,0) if write else (45,0,0,0)):
                raise ValueError("different socket operation")
            n=m.get("rdx")
            end=4 if head and offset<4 else len(wire)
            if n!=end-offset or n==0:
                raise ValueError("different frame remainder")
            step=1 if offset in (0,4) and n>1 else n
            addr=m.get("rsi")
            if write:
                check_bytes(m,addr,wire[offset:offset+step],"different sent bytes")
            else:
                m.cpu.setConcreteMemoryAreaValue(addr,wire[offset:offset+step])
            calls.append(step)
            offset+=step
            pc=kernel_return(m,m.a.bv(step,64))
        else:
            pc=m.step(pc)
    raise ValueError("frame path did not finish")


def frame(m,fd,wrapper,wire,write):
    stack=BASE-0x3000
    payload=wire[4:]
    size=len(payload)
    m.setreg("rsp",stack)
    m.put(stack,8,STOP)
    if write:
        m.cpu.setConcreteMemoryAreaValue(BUFFER,payload)
        args=dict(rdi=wrapper,rsi=BUFFER,rdx=size,rcx=size)
    else:
        args=dict(rdi=BUFFER-256,rsi=wrapper,rdx=BUFFER,rcx=size,r8=size)
    for name,v in args.items():
        m.setreg(name,v)
    calls=io(m,0x1b4e0 if write else 0x1b3c0,fd,wire,write,STOP)
    if write:
        if m.get("al")!=255:
            raise ValueError("frame write did not succeed")
    else:
        if m.fixed(m.mem(BUFFER-256))!=0 or m.fixed(m.mem(BUFFER-248,8))!=size:
            raise ValueError("frame read did not succeed")
        check_bytes(m,BUFFER,payload,"different received bytes")
    return calls


def application(m,fd,wrapper,frames):
    # The successful allocations and Ready value are the outputs checked by
    # native_launch.py. Materialize disjoint buffers at the measured capacities.
    frame_base=wrapper-0x50
    ready=frame_base+0x228
    buffers={}
    m.setreg("rsp",frame_base)
    m.setreg("r13",ready)
    m.setreg("r12",BASE+0x390)
    offer=BUFFER+0x200000
    m.setreg("rbx",offer)
    m.setreg("r15",len(frames["offer"])-4)
    m.put(frame_base+0x60,8,0)  # responder construction took ownership
    m.put(ready+0x128,4,0x4008)
    m.put(ready+0x12c,4,0xf000)
    for i,(slot,n) in enumerate(((0xa0,0x4029),(0xb8,0x4015),(0xf8,0x4011),
                                 (0x110,0xf00a),(0x128,0xf00e),(0x4a8,0xf022))):
        addr=BUFFER+i*0x20000
        buffers[addr]=n
        m.put(frame_base+slot,8,n)
        m.put(frame_base+slot+8,8,addr)
        m.put(frame_base+slot+16,8,n)
    pc=0x14cf8
    request,response,receipt=(frames[k] for k in ("request","response","receipt"))
    result={}
    for _ in range(800):
        if pc==0x19c5f:
            result["request"]=io(m,pc,fd,request,False,0x19c94,False)
            pc=0x19c94
        elif pc==0x1b4e0:
            if m.get("rdi")!=wrapper:
                raise ValueError("different response stream")
            result["response"]=io(m,pc,fd,response,True,0x19fa4)
            pc=0x19fa4
        elif pc==0x1b5e0:
            if m.get("rdi")!=wrapper:
                raise ValueError("different receipt stream")
            result["receipt"]=io(m,pc,fd,receipt,False,0x1b6da)
            pc=0x1b6da
        elif pc==0x21f70:
            src,n=m.get("rsi"),m.get("rdx")
            if n!=len(response)-4:
                raise ValueError("receipt digest used a different response")
            check_bytes(m,src,response[4:],"receipt hash read different bytes")
            m.cpu.setConcreteMemoryAreaValue(m.get("rdi"),hashlib.sha256(response[4:]).digest())
            pc=m.ret()
        elif pc==0x14d73:
            if m.get("al")!=3:
                raise ValueError("receipt did not confirm")
            pc=m.step(pc)
        elif pc in (0x12ac0,0x4cf20,0x121d0):
            pc=m.ret()
        elif pc==0x1d150:
            addr,n=m.get("rdi"),m.get("rsi")
            if m.get("rdx")!=1 or (buffers|{offer:len(frames["offer"])-4}).get(addr)!=n:
                raise ValueError("unexpected release allocation")
            pc=m.ret()
        elif pc==0x15e3c:
            if m.get("rax")!=0:
                raise ValueError("worker returned error after receipt")
            pc=m.step(pc)
        elif pc==SYSCALL:
            m.require(reg(m,"rdi")==fd,"closed different accepted socket")
            if m.get("rax")!=3 or set(result)!={"request","response","receipt"}:
                raise ValueError("unexpected worker syscall")
            return result
        elif pc==0xa807a:
            dst,n=m.get("rdi"),m.get("rdx")
            if m.get("esi")!=0 or not any(start<=dst and dst+n<=start+size for start,size in buffers.items()):
                raise ValueError("unexpected application wipe")
            m.cpu.setConcreteMemoryAreaValue(dst,bytes(n))
            pc=m.ret()
            m.setreg("rax",dst)
        elif pc==0xa8023:
            dst,src,n=m.get("rdi"),m.get("rsi"),m.get("rdx")
            if n not in (0x123,0x128,0x130) or abs(dst-src)<n or not frame_base-0x600<=dst<=frame_base-n:
                raise ValueError("unexpected application state move")
            m.cpu.setConcreteMemoryAreaValue(dst,m.cpu.getConcreteMemoryAreaValue(src,n))
            pc=m.ret()
            m.setreg("rax",dst)
        elif pc in (0x1a950,0x1bb90,0x653f0,0x1ab20,0x1a040):
            # Successful open, inference, envelope creation, seal, and drop.
            target=pc
            if pc==0x1ab20:
                dst=m.fixed(m.mem(m.get("rsp")+16,8))
                if buffers.get(dst)!=len(response):
                    raise ValueError("different response allocation")
                m.cpu.setConcreteMemoryAreaValue(dst,response)
            pc=m.ret()
            m.setreg("rax",{0x1a950:1,0x1bb90:1,0x653f0:10,0x1ab20:1,0x1a040:0}[target])
            m.setreg("rdx",10 if target==0x1a950 else 1)
        else:
            pc=m.step(pc)
    raise ValueError("application did not reach receipt")


def cursor(m,fd,wrapper,pc,write,owner_reg,index_reg,end_reg,base_slot,base_reg,displacement):
    # Verify the kernel operands at a single loop head for every 64-bit cursor.
    # Header loops have length four. Other loops load the extent from a register.
    sp=BASE-0x8000
    addr=BUFFER+0x200000 if base_slot is not None or base_reg else sp+displacement
    owner=m.fixed(m.mem(wrapper,8))
    m.setreg("rsp",sp)
    m.setreg(owner_reg,owner)
    callee="rbp" if pc in (0x1b410,0x1b47b) else "rbx" if pc==0x19c5f else "r12"
    m.setreg(callee,0x1d370 if write else 0x1d320)
    if base_slot is not None:
        m.put(sp+base_slot,8,addr)
    if base_reg:
        m.setreg(base_reg,addr)
    index=m.a.variable(m.cpu.symbolizeRegister(getattr(m.r,index_reg)))
    end=m.a.variable(m.cpu.symbolizeRegister(getattr(m.r,end_reg))) if end_reg else m.a.bv(4,64)
    reach(m,pc,SYSCALL)
    m.require(reg(m,"rdi")==fd,"partial operation changed socket")
    m.require(reg(m,"rsi")==m.a.bv(addr,64)+index,"different partial buffer cursor")
    m.require(reg(m,"rdx")==end-index,"different partial byte count")
    if (m.get("rax"),m.get("r10"))!=((44,0x4000) if write else (45,0)):
        raise ValueError("different partial operation")


def variable(m,name,concrete):
    var=m.cpu.symbolizeRegister(getattr(m.r,name))
    m.cpu.setConcreteVariableValue(var,concrete)
    return m.a.variable(var)


def successors(raw,loop,post,done,failed):
    head,_,owner_reg,index_reg,end_reg,base_slot,base_reg,_=loop
    for case in ("short","complete","zero","interrupt","error"):
        m=Machine(raw)
        index=variable(m,index_reg,1)
        extent=12 if end_reg else 4
        end=variable(m,end_reg,extent) if end_reg else m.a.bv(extent,64)
        n=variable(m,"rdx",{"short":1,"complete":extent-1}.get(case,0))
        owner=variable(m,owner_reg,BUFFER)
        base=variable(m,base_reg,BUFFER+512) if base_reg else None
        targets={name:variable(m,name,0x30000+i) for i,name in enumerate(
            ("rbp","r12") if head in (0x1b410,0x1b47b) else
            ("rbx","rbp") if head==0x19c5f else ("r12","r13"))}
        m.setreg("rsp",BASE)
        if base_slot is not None:
            m.cpu.symbolizeMemory(MemoryAccess(BASE+base_slot,8))
            base=m.mem(BASE+base_slot,8)
        m.setreg("rax",{"interrupt":1,"error":2}.get(case,0))
        zero=m.a.bv(0,64)
        good=m.a.bvult(index,end)
        if case=="short":
            good=m.a.land([good,m.a.bvugt(n,zero),m.a.bvult(n,end-index)])
        elif case=="complete":
            good=m.a.land([good,n==end-index])
        elif case=="zero":
            good=m.a.land([good,n==zero])
        pc=post
        for _ in range(15):
            if pc in (head,done,failed):
                break
            m.step(pc,False)
            next_pc=reg(m,"rip")
            pc=next_pc.evaluate()
            m.require(m.a.lor([m.a.lnot(good),next_pc==m.a.bv(pc,64)]),"different partial branch")
        expected={"short":head,"complete":done,"zero":failed,"interrupt":head,"error":failed}[case]
        if pc!=expected:
            raise ValueError("different partial successor")
        after=index+n if case in ("short","complete") else index
        m.require(m.a.lor([m.a.lnot(good),reg(m,index_reg)==after]),"different next cursor")
        if pc==head:
            keep=[reg(m,owner_reg)==owner,reg(m,"rsp")==m.a.bv(BASE,64)]
            keep.extend(reg(m,name)==value for name,value in targets.items())
            if end_reg:
                keep.append(reg(m,end_reg)==end)
            if base_reg:
                keep.append(reg(m,base_reg)==base)
            if base_slot is not None:
                keep.append(m.mem(BASE+base_slot,8)==base)
            m.require(m.a.lor([m.a.lnot(good),m.a.land(keep)]),"retry changed stream or buffer")


def error_classes(raw):
    m=Machine(raw)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    for addr,size in ((0xbb340,133),(0xbb3c5,122),(0x4a4bcc,16)):
        m.cpu.setConcreteMemoryAreaValue(addr,raw[addr:addr+size])
    tls=BUFFER+0x200000
    m.setreg("fs",tls)
    m.put(tls,8,tls)
    m.put(BUFFER,4,42)
    m.cpu.symbolizeMemory(MemoryAccess(BUFFER+8,2))
    tail=m.a.bv(134,64)+m.a.bvurem(m.a.zx(48,m.mem(BUFFER+8,2)),m.a.bv(4095-133,64))
    for write in (False,True):
        for errno in range(135):
            m.setreg("rsp",BASE-8)
            m.put(BASE-8,8,STOP)
            m.setreg("rdi",BUFFER)
            m.setreg("rsi",BUFFER+128)
            m.setreg("rdx",32)
            preserved={name:variable(m,name,42+i) for i,name in enumerate(("rbx","rbp","r12","r13","r14","r15"))}
            reach(m,0x1d370 if write else 0x1d320,SYSCALL)
            error=tail if errno==134 else m.a.bv(errno,64)
            # Zero denotes the successful-return family in this replay.
            amount=m.a.zx(1,m.a.extract(62,0,variable(m,"rax",1)))
            pc=kernel_return(m,-error if errno else amount)
            reach(m,pc,STOP)
            m.require(m.a.land([reg(m,name)==v for name,v in preserved.items()]),"socket wrapper clobbered loop state")
            if m.get("rsp")!=BASE:
                raise ValueError("different socket return frame")
            set_expr(m,"rdi",reg(m,"rax"))
            set_expr(m,"rsi",reg(m,"rdx"))
            m.setreg("rsp",BASE-8)
            reach(m,0x21910,STOP)
            m.require(m.a.land([reg(m,name)==v for name,v in preserved.items()]),"status clobbered loop state")
            if m.get("rsp")!=BASE:
                raise ValueError("different status return frame")
            if not errno:
                m.require(m.a.land([reg(m,"rax")==m.a.bv(0,64),reg(m,"rdx")==amount]),"changed socket transfer count")
                continue
            m.require(reg(m,"rax")==m.a.bv(1 if errno==4 else 2,64),"different socket error class")
            m.require(m.mem(tls+0x34,4)==m.a.extract(31,0,error),"lost socket errno")
    return {"errno_min":1,"errno_max":4095,"retry":[4],"terminal_count":4094}


def check(path):
    raw=path.read_bytes()
    sha=lambda data:hashlib.sha256(data).hexdigest()
    digest=sha(raw)
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in (RELOCS|SLOTS).items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different socket relocation")
    accepted(raw,"other")
    for error in (22,38):
        accepted(raw,error,True)
        accepted(raw,error)
    m,fd,wrapper=accepted(raw)
    handoff=json.loads((HERE/"native-launch-evidence.json").read_bytes())
    if handoff["service_sha256"]!=digest or handoff["checker_sha256"]!=sha((HERE/"native_launch.py").read_bytes()):
        raise ValueError("different handshake handoff evidence")
    archive=json.loads((HERE/"session-evidence.json").read_bytes())["archive_sha256"]
    journal=(HERE/"session/public-frames.bin").read_bytes()
    if sha(journal)!=archive["public-frames.bin"]:
        raise ValueError("different public frame capture")
    frames={}
    for key in ("challenge","offer","first","second","request","response","receipt"):
        n=int.from_bytes(journal[:4],"big")
        if n==0 or len(journal)<4+n:
            raise ValueError("short archived frame")
        frames[key],journal=journal[:4+n],journal[4+n:]
    if journal:
        raise ValueError("trailing archived frame")
    calls={key:frame(m,fd,wrapper,frames[key],key in ("offer","second"))
           for key in ("challenge","offer","first","second")}
    calls.update(application(m,fd,wrapper,frames))
    loops=[
        (0x1b410,False,"r15","r13",None,None,None,12),
        (0x1b47b,False,"r15","rbx","r13",None,"r14",0),
        (0x1b550,True,"r15","r14",None,None,None,12),
        (0x1b59b,True,"r15","r14","rbx",16,None,0),
        (0x19c5f,False,"r12","r15","r14",16,None,0),
        (0x1b63c,False,"r15","rbp",None,None,None,56),
        (0x1b6ab,False,"r15","rbx","r14",None,None,16),
    ]
    outcomes=[(0x1b42e,0x1b441,0x1b4b1),(0x1b493,0x1b4a5,0x1b4cc),
              (0x1b56f,0x1b582,0x1b5ce),(0x1b5b9,0x1b5cb,0x1b5ce),
              (0x19c7b,0x19c94,0x19d41),(0x1b65b,0x1b66e,0x1b67e),
              (0x1b6c8,0x1b6da,0x1b67e)]
    for loop,outcome in zip(loops,outcomes):
        cursor(m,fd,wrapper,*loop)
        successors(raw,loop,*outcome)
    classes=error_classes(raw)
    rejected=[]
    for name,at,before,after,trial,reason in (
        ("use_peer_field_as_descriptor",0x15bd5,0x94,0x98,lambda b:accepted(b),"worker changed the accepted descriptor"),
        ("add_cursor_to_remaining_read",0x1b47f,0x29,0x01,
         lambda b:cursor(*accepted(b),*loops[1]),"different partial byte count"),
        ("retry_hard_read_error",0x1b403,1,2,
         lambda b:successors(b,loops[0],*outcomes[0]),"different partial successor"),
    ):
        if raw[at]!=before:
            raise ValueError("different mutation origin")
        try:
            trial(raw[:at]+bytes([after])+raw[at+1:])
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError("accepted "+name)
        rejected.append(name)
    return {"rejected_changes":rejected,"socket_result_bits":63,"accepted_fd_bits":31,
            "worker_close":"0x15f16","confirmed_receipt":True,"syscall_instruction":hex(SYSCALL),
            "accept_fallback_errno":[22,38],"symbolic_loop_exits":5*len(loops),"errno_classes":classes,"service_sha256":digest,"partial_syscall_returns":calls,"cursor_sites":[hex(v[0]) for v in loops],
            "inputs_sha256":{str(p.relative_to(HERE)):sha(p.read_bytes()) for p in
                             (Path(__file__).resolve(),HERE/"entropy.py",HERE/"native-launch-evidence.json",HERE/"session/public-frames.bin",HERE/"session-evidence.json")}}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    print(json.dumps(check(cli.parse_args().service),indent=2,sort_keys=True))
