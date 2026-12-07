"""Continue the enabled Rust worker through guard registration and alternate-stack installation."""
import argparse
import json
from pathlib import Path
from hashlib import sha256
from struct import pack

from check_worker_altstack_table import validate
from check_worker_stack_guard import Guard,GUARD
from check_child_start import CALLBACK,native_row,run_startup
from check_entry_environment import TLS
from check_worker_clone import BASE,CLONE,PAGE,Worker
from check_complete_auth_entry import execute,enrolled_elf,extract
from check_genuine_entry import DIRECT_CLIENT,Image,require
from check_recipient_slot_count import substitute

LEAF=0x62200000
AUX=0x62201000
ALT=0x79000000


class Installed(Guard):
    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        for addr,size,val in ((0xeb8c00,8,1),(0xeb8c30,8,LEAF),(0xeb8c38,8,0),(0xeb8c40,8,1),
                              (LEAF+8,8,TLS-56),(LEAF+0x21a,2,1),(0xeb8c60,8,PAGE),
                              (0xebe5c8,8,AUX),(AUX,8,33),(AUX+16,8,51),(AUX+24,8,3632)):
            m.put(addr,size,val)
        for i in range(40):
            m.arbitrary(LEAF+0x60+i)
        readable.extend([(LEAF,LEAF+0x220),(AUX,AUX+32)])
        writable.extend([(LEAF,LEAF+0x220),(0xeb8c30,0xeb8c58)])

    def extend(self,m,image,readable,writable):
        birth,_=Worker.extend(self,m,image,readable,writable)
        tls=m.get("fs")
        worker=m.fixed(m.mem(tls+0x640,8))
        closure=m.fixed(m.mem(worker+8,8))
        wire=m.fixed(m.mem(closure+48,8))
        require(m.fixed(m.mem(closure+56,8))==1052,"different captured wire length")
        payload=[m.mem(wire+i) for i in range(1052)]
        session=[m.mem(closure+64+i) for i in range(304)]
        descriptor=m.mem(closure+368,4)
        old_entry=[m.mem(LEAF+0x60+i) for i in range(40)]
        start,_=run_startup(m,image,readable,writable,self.rseq,31338,GUARD)
        require(m.get("rdi")==BASE and m.get("rsi")==BASE+2*PAGE,"different worker guard bounds")
        trace=install(m,image,readable,writable,tls,31338,ALT)
        require(m.fixed(m.mem(0xeb8c40,8))==2 and m.fixed(m.mem(LEAF+0x21a,2))==2
                and m.fixed(m.mem(LEAF+8,8))==TLS-56 and m.fixed(m.mem(LEAF+16,8))==tls-56,
                "different registered worker guard")
        require([m.fixed(m.mem(LEAF+0x88+off,8)) for off in (16,24,32)]==[BASE,BASE+2*PAGE,31338],
                "different registered guard record")
        m.equal(LEAF+0x60,old_entry,"main guard record changed")
        require(m.get("rdi")==closure and m.fixed(m.mem(closure+48,8))==wire
                and m.fixed(m.mem(closure+56,8))==len(payload),"different callback payload")
        m.equal(wire,payload,"changed alternate-stack callback wire")
        m.equal(closure+64,session,"changed alternate-stack callback session")
        m.require(m.mem(closure+368,4)==descriptor,"changed service descriptor")
        require(m.fixed(m.mem(closure+376))==int(self.admitted),"changed callback admission")
        return birth,start,trace


def install(m,image,readable,writable,tls,tid,alt,callback=CALLBACK):
    trace=[]
    events=[]
    pc=GUARD
    while pc!=callback:
        require(len(trace)<5000,"alternate stack continuation did not return")
        code=image.load(pc,15,5)
        if code[:2]==b"\x0f\x05":
            nr=m.get("rax")
            a,b,c=[m.get(r) for r in ("rdi","rsi","rdx")]
            result=0
            if nr==186 and not events:
                result=m.fixed(m.mem(tls+0x2d0,4))
                require(result==tid,"different guard worker TID")
            elif nr==131 and events==[186]:
                require(a==0 and any(lo<=b and b+24<=hi for lo,hi in writable),"different sigaltstack query")
                m.put(b,8,0)
                m.put(b+8,4,2)
                m.put(b+16,8,0)
            elif nr==9 and events==[186,131]:
                require((a,b,c,m.get("r10"),m.get("r8"),m.get("r9"))==
                        (0,3*PAGE,3,0x20022,0xffffffff,0),"different alternate stack mapping")
                require(all(alt+3*PAGE<=lo or hi<=alt for lo,hi in readable+writable),
                        "alternate stack overlaps live memory")
                result=alt
            elif nr==10 and events==[186,131,9]:
                require((a,b,c)==(alt,PAGE,0),"different alternate guard page protection")
            elif nr==131 and events==[186,131,9,10]:
                require(b==0 and any(lo<=a and a+24<=hi for lo,hi in readable)
                        and [m.fixed(m.mem(a+off,width)) for off,width in ((0,8),(8,4),(16,8))]
                        ==[alt+PAGE,0,2*PAGE],"different installed alternate stack")
            else:
                raise ValueError(f"unexpected alternate stack syscall {nr} at {pc:x} after {events}")
            events.append(nr)
            trace.append((pc,[],[]))
            m.setreg("rax",result)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
        else:
            trace.append(native_row(m,code,pc,readable,writable))
            pc=m.get("rip")
    require(events==[186,131,9,10,131],"incomplete alternate stack setup")
    return trace


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    traces={}
    for rseq in (False,True):
        ref=None
        for admit in (False,True):
            _,_,rows=execute(image,vdso,0,False,continuation=Installed(vdso,admit,rseq))
            require(ref is None or rows==ref,"different private alternate-stack trace")
            ref=rows
        birth,start,tail=ref
        rows=birth+start+tail
        digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in rows)).hexdigest()
        expected=("ef2f4ad6a489de37cf40e77abb56cee7965fc4657805577d842387b5f9b72797",
                  "0f2a50c1b5c4e6be18a39cd2104a12e7ed9c351231676d182c3b17b8a3df2991")
        require(digest==expected[int(rseq)] and len(birth)==1002 and birth[995][0]==CLONE
                and len(start)==3539+29*int(rseq) and len(tail)==240,"different enrolled worker schedule")
        traces["registered" if rseq else "disabled"]=rows
        print(rseq,len(birth),len(start),len(tail),flush=True)
    validate(traces)
    for pc,original,replacement,reason in (
            (0xd58094,"48894cc370","48894cc378","different registered guard record"),
            (0xd58ef2,"4901de","4901d6","different installed alternate stack")):
        changed=substitute(image,pc,bytes.fromhex(original),bytes.fromhex(replacement))
        try:
            execute(changed,vdso,0,False,continuation=Installed(vdso,True,False))
        except ValueError as err:
            require(str(err)==reason,f"unexpected alternate-stack mutation failure: {err}")
        else:
            raise ValueError(f"altered worker instruction at {pc:x} passed")
    if output:
        output.write_text(json.dumps(traces,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
