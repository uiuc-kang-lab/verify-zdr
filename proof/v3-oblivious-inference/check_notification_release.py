"""Replay the outstanding release timer through the dispatcher's atomic take and I/O."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_child_start import native_row
from check_complete_auth_entry import execute, enrolled_elf, extract, VDATA, VDSO
from check_checkpoint_spawn_entry import DEADLINE
from check_worker_clone import CLONE
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_notification_start import Notification
from check_notification_release_table import validate
from check_recipient_slot_count import substitute

TIMER_READ=0xdb8e8c
DISPATCH_RETURN=0xa73222
TAKE=0xa7eece


def grant(m,pc,result):
    m.setreg("rax",result)
    m.setreg("rcx",pc+2)
    m.cpu.symbolizeRegister(m.r.r11)
    m.setreg("rip",pc+2)


# Save architectural state for a thread switch; both contexts keep the one
# shared Triton memory and arena. The pinned code uses integer/flags/SIMD/TLS.
REGISTERS=("rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","rip","fs","gs",
           *(f"r{i}" for i in range(8,16)),*(f"zmm{i}" for i in range(32)),
           "cf","pf","af","zf","sf","tf","if","df","of")


def save(m):
    return {name:m.cpu.getRegisterAst(getattr(m.r,name)) for name in REGISTERS}


def restore(m,regs):
    for name,node in regs.items():
        reg=getattr(m.r,name)
        if node.isSymbolized():
            m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(node),reg)
        else:
            m.setreg(name,node.evaluate())


def coordinator(m,image,vdso,readable,writable,latch,dispatch,worker=None,expected=0):
    trace=[]
    events=[]
    pc=m.get("rip")
    require(pc==CLONE+2 and m.get("rax")==31339,"different second parent return")
    while pc!=0xa78abc:
        require(len(trace)<12000,"coordinator latch not reached")
        if worker and pc==0xa789f5:
            worker(m,image,vdso,readable,writable,m.get("r13"))
        if pc==0xa7f5b0:
            slot=m.get("rsi")
            populated=m.fixed(m.mem(slot+8,8))!=(1<<64)-1
            require(m.fixed(m.mem(slot,4))==0 and m.fixed(m.mem(slot+4))==0
                    and populated==(worker is not None),"different cutoff record state")
        if pc==0xa78aaa:
            require(m.get("r14")==dispatch and DEADLINE<=m.get("rax")<DEADLINE+100000000,
                    "sample outside latch interval")
        if pc==0xa78ab5:
            require(m.get("rcx")==latch and m.get("r15")&255==expected and m.get("rax")&255==2,
                    "different frozen readiness")
        if VDSO<=pc<VDSO+len(vdso):
            code=vdso[pc-VDSO:pc-VDSO+15]
        else:
            code=image.load(pc,15,5)
        if pc==VDSO+0xa0d:
            require(code[:2]==bytes.fromhex("0f31"),"different clock counter")
            m.setreg("rax",101)
            m.setreg("rdx",0)
            m.setreg("rip",pc+2)
            trace.append((pc,[],[]))
        elif code[:2]==b"\x0f\x05":
            nr=m.get("rax")
            if nr==14 and not events:
                require((m.get("rdi"),m.get("rdx"),m.get("r10"))==(2,0,8) and
                        m.fixed(m.mem(m.get("rsi"),8))==0,"different coordinator signal restore")
                result=0
            elif nr==0 and events==[14]:
                buf=m.get("rsi")
                require((m.get("rdi"),m.get("rdx"))==(8,8) and
                        any(lo<=buf and buf+8<=hi for lo,hi in writable),"different coordinator cutoff timer")
                m.put(buf,8,1)
                result=8
                # Public grant: cutoff has elapsed, release deadline is still
                # 100 ms away. Existing vDSO fast-clock state supplies one tick.
                secs,nanos=divmod(DEADLINE+1000,1000000000)
                m.put(VDATA+48,8,secs)
                m.put(VDATA+56,8,nanos)
            else:
                raise ValueError(f"unexpected coordinator syscall {nr} at {pc:x}")
            events.append(nr)
            trace.append((pc,[],[]))
            grant(m,pc,result)
        else:
            trace.append(native_row(m,code,pc,readable,writable))
        pc=m.get("rip")
    require(events==[14,0] and m.fixed(m.mem(latch))==expected and m.get("r14")==dispatch,
            "different coordinator latch result")
    return trace


class Release(Notification):
    worker=None

    def __init__(self,vdso,admit,rseq,slot,mutation=None):
        super().__init__(vdso,admit,rseq)
        self.slot=slot
        self.release_mutation=mutation

    def save_parent(self,m,tid):
        require(tid==31339 and m.get("rip")==CLONE,"different coordinator suspension")
        self.parent_regs=save(m)

    def extend(self,m,image,readable,writable):
        rows,events,_=super().extend(m,image,readable,writable)
        require(rows[-1][0]==TIMER_READ and events[-1]==0 and m.get("rip")==TIMER_READ,
                "different pending timer read")
        if self.release_mutation:
            pc,old,new=self.release_mutation
            image=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        dispatch,observer=self.dispatch_args
        require(m.fixed(m.mem(observer,4))==4 and m.fixed(m.mem(dispatch+8,8))==DEADLINE+100000000,
                "different public notification endpoint or release time")
        latch=m.fixed(m.mem(dispatch,8))
        require(m.fixed(m.mem(latch))==2,"latch already populated during startup")
        parent=[]
        if self.slot==0 or self.worker:
            child=save(m)
            restore(m,self.parent_regs)
            grant(m,CLONE,31339)
            parent=coordinator(m,image,self.vdso,readable,writable,latch,dispatch,self.worker,self.slot)
            restore(m,child)
        elif self.slot==1:
            # Conditional standalone tail: this substitutes the externally
            # supplied, successful pre-release publication. The parked worker
            # and alone-running dispatcher do not establish that publication.
            m.put(latch,1,1)
        return self.finish_timer(m,image,readable,writable,latch,parent)

    def finish_timer(self,m,image,readable,writable,latch,parent):
        require((m.get("rax"),m.get("rdi"),m.get("rdx"))==(0,6,8),"different timer read ABI")
        buf=m.get("rsi")
        m.put(buf,8,1)
        grant(m,TIMER_READ,8)
        trace=[]
        events=[]
        pc=m.get("rip")
        while pc!=DISPATCH_RETURN:
            require(len(trace)<8192,"dispatcher did not return")
            if pc==TAKE:
                require(m.get("rcx")==latch and m.get("rax")&255==3 and m.fixed(m.mem(latch))==self.slot,
                        "different atomic release take")
            if pc==0xa7ef42:
                require(self.slot==2 and m.get("rdx")==19 and
                        bytes(m.fixed(m.mem(m.get("rsi")+i)) for i in range(19))==b"empty release latch",
                        "different dispatcher error")
            code=image.load(pc,15,5)
            if code[:2]==b"\x0f\x05":
                nr=m.get("rax")
                if nr==44:
                    a,b,c,d,e,f=[m.get(r) for r in ("rdi","rsi","rdx","r10","r8","r9")]
                    require(self.slot in (0,1) and (a,c,d,e,f)==(4,1,0x4040,0,0)
                            and any(lo<=b<hi for lo,hi in readable)
                            and m.fixed(m.mem(b))==self.slot,"different observer datagram")
                    send=getattr(self,"notice_send",None)
                    result=1 if send is None else send(a,bytes([m.fixed(m.mem(b))]),d)
                elif nr==3:
                    require(m.get("rdi")==6,"different timer close")
                    result=0
                else:
                    raise ValueError(f"unexpected release syscall {nr} at {pc:x}")
                events.append(nr)
                trace.append((pc,[],[]))
                grant(m,pc,result)
            else:
                trace.append(native_row(m,code,pc,readable,writable))
            pc=m.get("rip")
        require(events==([3] if self.slot==2 else [44,3]) and
                m.fixed(m.mem(latch))==3 and (m.get("rax")!=0)==(self.slot==2),"different dispatch outcome")
        return trace,events,parent


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    result={}
    for slot in (2,0,1):
        ref=None
        for rseq in (False,True):
            for admit in (False,True):
                _,_,out=execute(image,vdso,0,False,continuation=Release(vdso,admit,rseq,slot))
                require(ref is None or ref==out,"different private or rseq release path")
                ref=out
        rows,events,parent=ref
        print(slot,len(rows),events,len(parent),flush=True)
        result[str(slot)]=rows
        if parent:
            result["coordinator"]=parent
    require(result["0"]==result["1"],"different released-bit PC or data addresses")
    for slot,pc,old,new,expected in (
            (0,0xa78ab3,"b002","b000","different frozen readiness"),
            (2,0xa7eecc,"b003","b002","different atomic release take"),
            (1,0xa7eee5,"b940400000","b900400000","different observer datagram")):
        try:
            execute(image,vdso,0,False,continuation=Release(vdso,True,False,slot,(pc,old,new)))
        except ValueError as err:
            require(str(err)==expected,f"unexpected release mutation result: {err}")
        else:
            raise ValueError("altered release accepted")
    validate(result)
    if output:
        output.write_text(json.dumps(result,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
