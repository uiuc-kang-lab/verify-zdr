"""Follow the enrolled first checkpoint child from glibc into the Rust worker."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
from struct import pack

from triton import Instruction
from check_complete_auth_entry import execute,enrolled_elf,extract,process_instruction
from check_entry_environment import TLS
from check_genuine_entry import DIRECT_CLIENT,Image,require
from check_child_start_table import TABLE,render
from check_worker_evex_copy import short_strchrnul
from check_recipient_slot_count import substitute
from check_worker_clone import Worker,START_THREAD

RUST=0xd593c0
CALLBACK=0xa73de0


class Child(Worker):
    def __init__(self,vdso,admitted,rseq):
        super().__init__(vdso,admitted,True)
        self.rseq=rseq

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        m.put(0xeaaac0,8,(1<<64)-256)  # loader-initialized rseq area
        m.put(TLS-252,4,0 if self.rseq else 0xfffffffe)
        m.put(0xeaaab8,4,28)
        readable.append((TLS-252,TLS-248))
        writable.extend([(0xeb4a74,0xeb4a78),(0xeb9f20,0xeb9f40),(0xeb36e0,0xeb36e8),
                         (0xeb4108,0xeb4110),(0xebdfb0,0xebdfb8),(0xebdfbc,0xebdfc0),(0xebdfc8,0xebdfcc),
                         (0xeb4a30,0xeb4a38)])
        m.put(0xeacb90,8,0xdcfa60)  # scalar strchrnul used by stack-name formatting

    def extend(self,m,image,readable,writable):
        require(image.irelative[0xeacb90]==0xdc10d0,"different strchrnul resolver")
        prefix,_=super().extend(m,image,readable,writable)
        digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in prefix)).hexdigest()
        require(digest=="56f78e1a1ca98c376fe4c29de6eaa592091751087a4c8125afddbc5e43308353",
                "different clone and child trampoline PCs")
        require(m.fixed(m.mem(0xeb8c58))==0,"alternate signal stack enabled")
        tls=m.get("fs")
        worker=m.fixed(m.mem(tls+0x640,8))
        closure=m.fixed(m.mem(worker+8,8))
        wire=m.fixed(m.mem(closure+48,8))
        require(m.fixed(m.mem(closure+56,8))==1052,"different captured wire extent")
        prepared=[m.mem(wire+i) for i in range(1052)]
        session=[m.mem(closure+64+i) for i in range(304)]
        descriptor=m.mem(closure+368,4)
        trace,events=run_startup(m,image,readable,writable,self.rseq,31338,CALLBACK)
        require(m.get("rdi")==closure,"different genuine callback closure")
        require(m.fixed(m.mem(closure+48,8))==wire and m.fixed(m.mem(closure+56,8))==1052,
                "different callback payload span")
        m.equal(wire,prepared,"changed callback wire")
        m.equal(closure+64,session,"changed callback session")
        m.require(m.mem(closure+368,4)==descriptor,"changed service descriptor")
        require(m.fixed(m.mem(closure+376))==int(self.admitted),"changed worker admission")
        return trace,events


def native_row(m,code,pc,readable,writable):
    m.setreg("rip",pc)
    ins=Instruction(pc,code)
    process_instruction(m,ins,code,pc)
    accesses=[]
    for cells,ranges in ((ins.getLoadAccess(),readable),(ins.getStoreAccess(),writable)):
        row=[]
        for cell,_ in cells:
            addr,n=cell.getAddress(),cell.getSize()
            if cell.getLeaAst() is not None:
                require(m.fixed(cell.getLeaAst())==addr,"private child startup address")
            require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),
                    f"unqualified child access {addr:x}/{n} at {pc:x}")
            row.append((addr,n))
        accesses.append(sorted(row))
    return (pc,*accesses)


def run_startup(m,image,readable,writable,rseq,tid,callback,named=False,arena_hint=None):
    tls=m.get("fs")
    worker=m.fixed(m.mem(tls+0x640,8))
    pc=m.get("rip")
    require(pc==START_THREAD and m.get("rdi")==tls,"different child start")
    trace=[]
    events=[]
    while pc!=callback:
        require(len(trace)<30000,"worker callback not reached")
        if pc==0xdcf880:
            trace.extend(short_strchrnul(m,image,readable))
            pc=m.get("rip")
            continue
        if pc==RUST:
            require(m.get("rdi")==worker,"different Rust worker argument")
        if pc==0:
            raise ValueError(f"null child continuation after {[hex(r[0]) for r in trace[-6:]]}")
        code=image.load(pc,15,5)
        if code[:2]==b"\x0f\x05":
            nr=m.get("rax")
            result=0
            if nr==9:
                addr,size=(0,0x8000000) if arena_hint is None else (arena_hint,0x4000000)
                require([m.get(r) for r in ("rdi","rsi","rdx","r10","r8","r9")]==
                        [addr,size,0,0x22,0xffffffff,0],"different child arena mapping")
                result=0x70000000 if arena_hint is None else arena_hint
                require(all(result+size<=lo or hi<=result for lo,hi in readable+writable),
                        "child arena overlaps live memory")
            elif nr==11:
                require(arena_hint is None and (m.get("rdi"),m.get("rsi"))==(0x74000000,0x4000000),"different arena unmap")
            elif nr==10:
                base=m.get("rdi");size=m.get("rsi")
                require(base==(0x70000000 if arena_hint is None else arena_hint) and size%4096==0 and 0<size<=0x4000000 and m.get("rdx")==3,
                        "different child heap protection")
                readable.append((base,base+size));writable.append((base,base+size))
            elif nr==334:
                require(rseq and not events and
                        (m.get("rdi"),m.get("rsi"),m.get("rdx"),m.get("r10"))==
                        (tls-256,32,0,0x53053053),"different child rseq registration")
                require(m.fixed(m.mem(tls-252,4))==0xffffffff,"different initial rseq CPU")
                m.put(tls-256,8,0)  # successful registration, CPU zero
            elif nr==273:
                require((m.get("rdi"),m.get("rsi"))==(tls+0x2e0,24),"different robust list")
            elif nr==14:
                require((m.get("rdi"),m.get("rsi"),m.get("rdx"),m.get("r10"))==
                        (2,tls+0x8f0,0,8),"different child signal mask")
                require(m.fixed(m.mem(tls+0x8f0,8))==0,"nonempty restored mask")
            elif nr==186:
                require(events[-2:]==[273,14],"different gettid order")
                result=m.fixed(m.mem(tls+0x2d0,4))
                require(result==tid,"different newborn tid")
            elif nr==204 and pc==0xdb69ba:
                buf=m.get("rdx")
                require(m.get("rdi")==tid and m.get("rsi")==32 and
                        any(lo<=buf and buf+32<=hi for lo,hi in writable),
                        "different worker stack-attribute affinity query")
                m.put(buf,8,1)  # eight-byte kernel mask containing CPU zero
                result=8
            elif nr==157 and named:
                require(m.get("rdi")==15,"different thread naming operation")
                name=m.get("rsi")
                m.equal(name,[m.a.bv(v,8) for v in b"v3-notify\0"],"different notification thread name")
            else:
                raise ValueError(f"unqualified child syscall {nr} at {pc:x}, after {len(trace)}: {[hex(m.get(r)) for r in ('rdi','rsi','rdx','r10','r8','r9')]}")
            events.append(nr)
            trace.append((pc,[],[]))
            m.setreg("rax",result)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
            continue
        trace.append(native_row(m,code,pc,readable,writable))
        pc=m.get("rip")
    return trace,events


def check(client,kernel,output=None):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    schedules={}
    for rseq in (False,True):
        ref=None
        for admit in (False,True):
            _,_,out=execute(image,vdso,0,False,continuation=Child(vdso,admit,rseq))
            require(ref is None or out==ref,"different admission-dependent child startup")
            ref=out
        trace,events=ref
        require(events==([334] if rseq else [])+[273,14,186,9,11,10],"different startup syscall sequence")
        schedules["registered" if rseq else "disabled"]=trace
        print(rseq,len(trace),events,flush=True)
    require(render(schedules)==TABLE.read_text(),"different child-start proof table")
    for addr,old,new,rseq,error in (
        (0xdb3e3d,"53","54",True,"different child rseq registration"),
        (0xd59568,"4c89f7","4889df",False,"different genuine callback closure"),
    ):
        changed=substitute(image,addr,bytes.fromhex(old),bytes.fromhex(new))
        try:
            execute(changed,vdso,0,False,continuation=Child(vdso,True,rseq))
        except ValueError as err:
            require(str(err)==error,f"unexpected mutation failure {err}")
        else:
            raise ValueError(f"accepted child startup mutation at {addr:x}")
    if output:
        output.write_text(json.dumps(schedules,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
