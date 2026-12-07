"""Replay the genuine caller after prepare, through the first release sleep and its returns."""
import argparse
from hashlib import sha256
import struct
from pathlib import Path
import re

from triton import EXCEPTION, Instruction
from check_genuine_entry import DIRECT_CLIENT,Image,arbitrary,require
from check_entry_environment import STACK,TLS
from check_recipient_slot_count import Machine,substitute

FRAME=STACK-8-6*8-0x968
START,LOOP,SYSCALL,RETURN=0xa794f7,0xa7ed80,0xdb4ec5,0xa79577


def check_storage(m,data,admission):
    for offset,n in ((0x138,1044),(0x30,136),(0xbc,65)):
        for i in range(0,n,8):
            m.require(m.mem(FRAME+offset+i,min(8,n-i))==0,"incomplete private erasure")
    m.equal(FRAME+0x54c,data,"prepared wire body changed")
    m.require(m.mem(FRAME+0xf)==admission,"different admission bit")


class CleanupCuts:
    """Check the next architectural state before each instruction in the three wipes."""
    ids=(0xa79500,0xa7950c,0xa79518,0xa79524,0xa79528,0xa7952f)
    template=(0xa79540,0xa79545,0xa7954a,0xa7954f,0xa79554,0xa79558,0xa7955e)
    ranges=((FRAME+0x138,1044),(FRAME+0x30,136),(FRAME+0xbc,65))

    def __init__(self):
        self.erased=[0,0,0]
        self.seen=set()

    def before(self,m,pc,count):
        if pc in self.ids or pc in self.template:
            ids=pc in self.ids
            phase=(self.ids if ids else self.template).index(pc)
            cursor=m.get("r13" if ids else "rax")
            stride=12 if ids else 4
            iteration,rem=divmod(cursor,stride)
            iteration-=int(phase>=(4 if ids else 5))
            require(rem==0 and 0<=iteration<(87 if ids else 34),"invalid native wipe cursor")
            offset=(2+6*iteration if ids else 526+7*iteration)+phase
            expected=([12*iteration+4*min(phase,3),0,0] if ids else
                      [1044,4*iteration+min(phase,4),0])
            key=(pc,cursor)
            require(key not in self.seen and offset==count,"ambiguous native wipe cut")
            self.seen.add(key)
        elif 0xa7e190<=pc<=0xa7e293:
            # First store uses a 3-byte encoding, the remaining 64 use 4 bytes.
            index=0 if pc==0xa7e190 else 1+(pc-0xa7e193)//4
            require(pc==0xa7e190 or pc==0xa7e193+4*(index-1),"unexpected input wipe PC")
            require(count==766+index,"different input wipe count")
            expected=[1044,136,index]
        else:
            return
        require(self.erased==expected,"different private erasure frontier")

    def store(self,m,address,width):
        for index,(base,size) in enumerate(self.ranges):
            if address<base+size and base<address+width:
                require(address==base+self.erased[index] and address+width<=base+size,
                        "out-of-order private erasure")
                m.require(m.mem(address,width)==0,"private wipe store retained data")
                self.erased[index]+=width


def replay(image,interruptions,*,cycle=False,cuts=None):
    m=Machine(b"")
    for addr,target in image.relative.items():
        m.put(addr,8,target)
    for reg in ("rax","rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13","r14","r15"):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    admission=m.cpu.getRegisterAst(m.r.al)
    m.setreg("rsp",FRAME)
    if not cycle:
        m.setreg("r13",0)  # Preserved across prepare after XOR R13D,R13D at 0xa794c3.
    require(image.load(0xa794c3,3,5)==bytes.fromhex("4531ed"),"different preparation cursor")
    m.setreg("fs",TLS)
    m.put(TLS+16,8,TLS)
    m.put(TLS+0x308,4,0)
    m.put(0xeb4a58,1,1)
    arbitrary(m,FRAME-512,0x1000)
    # The caller's release timestamp, computed before the private read.
    timestamp=[m.mem(FRAME+0x20+i) for i in range(16)]
    data=[m.mem(FRAME+0x54c+i) for i in range(1052)]
    trace=[]
    checkpoints=[]
    calls=[]
    pc=START
    if cycle:
        # Inductive state at the wait-loop head. All caller-saved registers
        # remain arbitrary. The iteration must restore these live values.
        pc=LOOP
        m.setreg("rsp",FRAME-32)
        m.setreg("rbx",FRAME+0x20)
        m.setreg("r14",0xde5b70)
        m.put(FRAME-8,8,RETURN)
    while pc!=RETURN:
        require(len(trace)<3000,"release cut not reached")
        if cuts is not None:
            cuts.before(m,pc,len(trace))
        code=image.load(pc,15,5)
        if cycle and pc==LOOP and trace:
            require(m.get("rsp")==FRAME-32 and m.get("rbx")==FRAME+0x20 and m.get("r14")==0xde5b70,
                    "interruption changed wait-loop state")
            return trace,calls,checkpoints
        if pc==LOOP:
            checkpoints.append(len(trace))
            require(m.get("rbx")==FRAME+0x20 and m.get("r14")==0xde5b70,"different wait-loop register state")
        if code.startswith(b"\x0f\x05"):
            require(pc==SYSCALL and [m.get(reg) for reg in ("rax","rdi","rsi","rdx","r10")]
                    ==[230,1,1,FRAME+0x20,0],"different release sleep syscall")
            m.equal(FRAME+0x20,timestamp,"different release timestamp")
            if not cycle and not calls:
                check_storage(m,data,admission)
            calls.append(len(trace))
            trace.append((pc,[],[]))
            m.setreg("rax",-4 & ((1<<64)-1) if len(calls)<=interruptions else 0)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
            continue
        m.setreg("rip",pc)
        ins=Instruction(pc,code)
        require(m.cpu.processing(ins)==EXCEPTION.NO_FAULT,f"unsupported release instruction {pc:x}")
        accesses=[]
        for cells,store in ((ins.getLoadAccess(),False),(ins.getStoreAccess(),True)):
            row=[]
            for cell,_ in cells:
                addr,n=cell.getAddress(),cell.getSize()
                if cell.getLeaAst() is not None:
                    require(m.fixed(cell.getLeaAst())==addr,"private release address")
                require(FRAME-512<=addr and addr+n<=FRAME+0x970 or
                        (not store and (addr in image.relative or addr in (TLS+16,TLS+0x308,0xeb4a58))),
                        f"unexpected memory access {addr:x} at {pc:x}")
                if store and cuts is not None:
                    cuts.store(m,addr,n)
                if store and cycle:
                    require(addr+n<=FRAME-32,"retry changed saved caller or timeout data")
                row.append((addr,n))
            accesses.append(sorted(row))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    require(len(calls)==len(checkpoints)==interruptions+1 and m.get("rsp")==FRAME and m.get("rax")==0,
            "different release return")
    if cycle:
        return trace,calls,checkpoints
    check_storage(m,data,admission)
    return trace,calls,checkpoints


def pc_spec(name,rows):
    pcs=[f"0x{pc:x}u64" for pc,_,_ in rows]
    body="+\n        ".join("seq!["+ ", ".join(pcs[i:i+8])+"]" for i in range(0,len(pcs),8))
    return f"pub closed spec fn {name}()->Seq<u64> {{\n    {body}\n}}"


def native_tables(prefix,retry,before,after):
    first=prefix[2:8]
    second=prefix[526:533]
    require([r[0] for r in prefix[2:524]]==[r[0] for r in first]*87 and
            [r[0] for r in prefix[526:764]]==[r[0] for r in second]*34,"different wipe loop trace")
    # Addresses repeat at each loop iteration, so compare their ordered PCs separately.
    return [pc_spec(n,v) for n,v in (("setup",prefix[:2]),("ids",first),("between",prefix[524:526]),
            ("template",second),("tail",prefix[764:]),("retry",retry),("wait",before),("success",after))]


def check_memory_table(trace):
    spec=Path(__file__).with_name("cleanup_grants.rs").read_text()
    body=spec.split("pub open spec fn row(n:int)->Seq<Access> {",1)[1].split("}",1)[0]
    descriptors=[]
    for line in body.strip().splitlines():
        match=re.fullmatch(r"\+?access\(n,((-?\d+,){7})(true|false)\)",line.strip())
        require(match is not None,"unexpected memory table expression")
        descriptors.append((*map(int,match[1][:-1].split(",")),match[3]=="true"))
    require(len(trace)==832,"incomplete cleanup memory trace")
    for i,(_,reads,writes) in enumerate(trace):
        expected=[]
        for begin,end,period,active,width,stride,base,write in descriptors:
            require(period>0 and 0<active<=period and width>0,"invalid memory descriptor")
            iteration,phase=divmod(i-begin,period)
            if begin<=i<end and phase<active:
                expected.append((write,base+iteration*stride+phase*width,width))
        actual=[(write,addr-FRAME,width) for write,cells in ((False,reads),(True,writes))
                for addr,width in cells]
        require(actual==expected,f"different cleanup memory trace at instruction {i}")


def check(client):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    cuts=CleanupCuts()
    traces=[replay(image,k,cuts=cuts if k==0 else None) for k in (0,1,2)]
    require(len(cuts.seen)==760 and cuts.erased==[1044,136,65],"incomplete native wipe coverage")
    zero,calls,_=traces[0]
    check_memory_table(zero[:832])
    one,_,visits=traces[1]
    retry=one[visits[0]:visits[1]]
    for k,(trace,stops,loops) in enumerate(traces):
        require(trace==zero[:loops[0]]+retry*k+zero[loops[0]:],"inconsistent release retry schedule")
        require(stops==[calls[0]+len(retry)*i for i in range(k+1)],"different release syscall cut")
    inductive,syscalls,back=replay(image,1,cycle=True)
    terminal,_,_=replay(image,0,cycle=True)
    require(terminal==zero[visits[0]:],"completion depends on transient wait state")
    require(inductive==retry and len(syscalls)==1 and back==[0],"retry depends on transient state")
    require((calls[0],len(zero),len(retry))==(864,879,32),"different release costs")
    tables=native_tables(zero[:visits[0]],retry,zero[visits[0]:calls[0]],zero[calls[0]:])
    exported=Path(__file__).with_name("prepare_release_cut.rs").read_text()
    require("\n\n".join(tables) in exported,"different release instruction table")
    print("Pre-syscall, successful return, EINTR cycle:",calls[0],len(zero),len(retry))
    print("Ordered PC digest:",sha256(b"".join(struct.pack("<Q",r[0]) for r in zero)).hexdigest())
    # Advance the second zero store by one byte instead of four. Total count
    # stays the same, while private bytes escape the wipe.
    altered=substitute(image,0xa79510,bytes.fromhex("3c"),bytes.fromhex("39"))
    try:
        replay(altered,0)
    except ValueError as err:
        require(str(err)=="incomplete private erasure",f"unexpected erasure rejection: {err}")
    else:
        raise ValueError("accepted incomplete scratch wipe")

    reordered=substitute(image,0xa79504,bytes.fromhex("38"),bytes.fromhex("3c"))
    reordered=substitute(reordered,0xa79510,bytes.fromhex("3c"),bytes.fromhex("38"))
    ordinary,_,_=replay(reordered,0)
    require([r[0] for r in ordinary]==[r[0] for r in zero],"reordered wipe changed PCs")
    try:
        check_memory_table(ordinary[:832])
    except ValueError as err:
        require(str(err)=="different cleanup memory trace at instruction 2","unexpected access rejection")
    else:
        raise ValueError("accepted reordered data addresses")
    try:
        replay(reordered,0,cuts=CleanupCuts())
    except ValueError as err:
        require(str(err)=="out-of-order private erasure",f"unexpected frontier rejection: {err}")
    else:
        raise ValueError("accepted reordered private wipe")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    check(cli.parse_args().client)
