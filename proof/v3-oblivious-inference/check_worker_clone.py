"""Replay the enrolled client's first pthread_create up to the new task boundary."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from triton import Instruction
import check_worker_evex_copy as evex
from check_clone_interleaving import render, TABLE
from check_checkpoint_spawn_entry import AfterRelease, PTHREAD
from check_complete_auth_entry import enrolled_elf, execute, extract, process_instruction
from check_entry_environment import TLS
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_recipient_slot_count import substitute

BASE=0x68000000
PAGE=4096
STACK_SIZE=2*1024*1024
MAIN_MAP=0xeb4c40
SLOTS=0xeb9160
CLONE=0xdeb867
START_THREAD=0xdb3aa0


class Worker(AfterRelease):
    def __init__(self,vdso,admitted,child):
        super().__init__(vdso,admitted,False)
        self.child=child
        self.projections=None

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        prepare_pthread(m,readable,writable)

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        return run_pthread(m,image,readable,writable,self.child,self,
                           on_clone=getattr(self,"worker_parent",None))


def prepare_pthread(m,readable,writable):
    # One main arena, one static ELF TLS module, no previous pthread and empty
    # glibc stack cache. Loader state is an entry premise for this replay.
    for addr,val in {
        0xeb4b48:6,0xeb4b58:PAGE,0xeb8d18:64,0xeb8d28:0x10c0,
        0xeb8d38:SLOTS,0xeb8d48:1,0xeb8d30:1,SLOTS:64,SLOTS+40:MAIN_MAP,
        MAIN_MAP+0x460:0xe39760,MAIN_MAP+0x468:0x78,MAIN_MAP+0x470:0xcc,
        MAIN_MAP+0x478:8,MAIN_MAP+0x488:0xd0,MAIN_MAP+0x490:1,0xeacb80:0xdc6200,
        TLS-24:0xeb41c0,TLS+0x2d0:31337,TLS+0x2c0:0xebe570,TLS+0x2c8:0xebe570,
        0xebe570:TLS+0x2c0,0xebe578:TLS+0x2c0,
    }.items():
        m.put(addr,8,val)
    for head in (0xebe560,0xebe580):
        m.put(head,8,head)
        m.put(head+8,8,head)
    model=[(TLS-0xd0,TLS+0x940),(0xeb4aa0,0xeb4ac8),(0xebe540,0xebe5a0),
           (0xeb4a58,0xeb4a59),(0xeb40c0,0xeb40c4),(0xeb9e6c,0xeb9e70)]
    model.extend((base+0x74,base+0x78) for base in (0xeb3b20,0xeb3d00,0xeb3ee0))
    readable.extend(model)
    writable.extend(model)


def run_pthread(m,image,readable,writable,child,collector=None,second_stack=None,kernel_rows=None,on_clone=None):
    """With a collector, a parent run also executes the child on its shared memory."""
    require(m.get("rip")==PTHREAD,"different thread creation boundary")
    attr=m.get("rsi")
    require(tuple(m.fixed(m.mem(attr+i,8)) for i in (16,24,32,40))==(PAGE,0,STACK_SIZE,0),
            "different Rust pthread attributes")
    first=second_stack is None
    base=BASE if first else second_stack
    nr_prior=1 if first else 2
    tid=31338 if first else 31339
    expected=[13,14,9,10,14,435] if first else [9,10,14,435]
    if not first:
        require(all(base+STACK_SIZE+PAGE<=lo or hi<=base for lo,hi in readable+writable),
                "second stack overlaps a prior mapping")
        require(m.fixed(m.mem(0xeb40c0,4))==2 and m.fixed(m.mem(0xeb4a58))==0 and
                m.fixed(m.mem(0xebe560,8))==0xebe560,"different second thread creation state")
    worker=m.get("rcx")
    trace=[]
    events=[]
    pc=PTHREAD
    child_tls=None
    parent_trace=None
    grant_index=None
    while len(trace)<8192:
        if child_tls and pc==(START_THREAD if child else 0xdb4461):
            if child:
                require(m.get("rdi")==child_tls and m.get("fs")==child_tls,"different child TLS/argument")
            else:
                require(m.get("rax")==0,"different pthread create result")
            if collector is not None and not child:
                # Execute the child against the very same address space after the
                # parent projection. Clear all inherited integer state except the
                # registers proven live in this child suffix and supplied at birth.
                parent_trace=trace
                trace=[]
                pc=CLONE+2
                child=True
                for name in ("rax","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12",
                             "r13","r14","r15","rbp","cf","of","sf","zf","af","pf"):
                    m.cpu.symbolizeRegister(getattr(m.r,name))
                m.setreg("rax",0)
                m.setreg("fs",child_tls)
                m.setreg("rsp",child_sp)
                m.setreg("rdx",child_start)
                m.setreg("r8",child_arg)
                continue
            if parent_trace is not None:
                collector.projections={"parent":parent_trace[grant_index+1:],"child":trace}
                return parent_trace,events
            return trace,events
        code=image.load(pc,15,5)
        if code[:2]==bytes.fromhex("0f05"):
            nr=m.get("rax")
            a,b,c=[m.get(reg) for reg in ("rdi","rsi","rdx")]
            require(len(events)<len(expected) and nr==expected[len(events)],"different pthread kernel sequence")
            kreads=[]
            kwrites=[]
            if nr==13:
                require((a,c,m.get("r10"))==(33,0,8),"different internal signal installation")
                require(tuple(m.fixed(m.mem(b+i,8)) for i in (0,8,16,24))==
                        (0xdb5cb0,0x1c000004,0xd6c790,0),"different installed signal action")
                kreads=[(b,32)]
                value=0
            elif nr==14:
                require(m.get("r10")==8 and a==(1 if first and len(events)==1 else 0),"different signal mask")
                require(m.fixed(m.mem(b,8))==(0x180000000 if a==1 else (1<<64)-1),
                        "different inherited signal mask")
                require((c==0 if a==1 else any(lo<=c and c+8<=hi for lo,hi in writable)),
                        "different saved signal mask location")
                kreads=[(b,8)]
                if c:
                    kwrites=[(c,8)]
                    m.put(c,8,0)
                value=0
            elif nr==9:
                require((a,b,c,m.get("r10"),m.get("r8")&0xffffffff,m.get("r9"))==
                        (0,STACK_SIZE+PAGE,0,0x20022,0xffffffff,0),"different fresh worker mapping")
                value=base
            elif nr==10:
                require((a,b,c)==(base+PAGE,STACK_SIZE,3),"different worker guard")
                region=(a,a+b)
                readable.append(region)
                writable.append(region)
                value=0
            elif nr==435:
                require(pc==CLONE and b==88 and c==START_THREAD,"different clone3 trampoline")
                fields=tuple(m.fixed(m.mem(a+i,8)) for i in range(0,88,8))
                flags,pidfd,ctid,ptid,signal,stack,size,tcb,*reserved=fields
                require(flags==0x3d0f00 and pidfd==ctid==ptid==tcb+0x2d0 and
                        signal==0 and reserved==[0,0,0],"different clone3 sharing/TID fields")
                require((stack,size,tcb)==(base,STACK_SIZE+PAGE-0x10c0,base+STACK_SIZE+PAGE-0x940),"different clone3 stack/TLS layout")
                require(m.get("r8")==tcb and m.fixed(m.mem(tcb+0x638,8))==0xd593c0
                        and m.fixed(m.mem(tcb+0x640,8))==worker,"different Rust worker binding")
                dtv=m.fixed(m.mem(tcb+8,8))
                require(m.fixed(m.mem(dtv+16,8))==tcb-0xd0,"different DTV module address")
                for i in range(0xcc):
                    original=m.mem(0xe39760+i) if i<0x78 else m.a.bv(0,8)
                    m.require(m.mem(tcb-0xd0+i)==original,"different initialized static TLS")
                require(m.fixed(m.mem(0xebe580,8))==tcb+0x2c0 and
                        m.fixed(m.mem(0xeb40c0,4))==nr_prior+1,"different new thread registration")
                if not first:
                    first_tcb=BASE+PAGE+STACK_SIZE-0x940
                    require(m.fixed(m.mem(tcb+0x2c0,8))==first_tcb+0x2c0 and
                            m.fixed(m.mem(first_tcb+0x2c8,8))==tcb+0x2c0 and
                            m.fixed(m.mem(first_tcb+0x2d0,4))==31338,"different surviving first worker")
                grant_index=len(trace)
                child_tls=tcb
                child_sp,child_start,child_arg=stack+size,c,m.get("r8")
                kreads=[(a,88)]
                kwrites=[(ptid,4)]
                m.put(ptid,4,tid)
                if on_clone is not None:
                    on_clone(m,tid)
                if child:
                    m.setreg("fs",tcb)
                    m.setreg("rsp",stack+size)
                value=0 if child else tid
            else:
                raise ValueError(f"unexpected kernel request {nr} at {pc:x}, events {events}")
            trace.append((pc,(),()))
            if kernel_rows is not None:
                kernel_rows.append((len(trace)-1,pc,kreads,kwrites))
            events.append(nr)
            m.setreg("rax",value)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
            continue
        if pc in evex.MOVES:
            trace.append(evex.move(m,code,pc,readable,writable))
            pc=m.get("rip")
            continue
        m.setreg("rip",pc)
        ins=Instruction(pc,code)
        process_instruction(m,ins,code,pc)
        accesses=[]
        for cells,ranges in ((ins.getLoadAccess(),readable),(ins.getStoreAccess(),writable)):
            row=[]
            for cell,_ in cells:
                addr,n=cell.getAddress(),cell.getSize()
                if cell.getLeaAst() is not None:
                    require(m.fixed(cell.getLeaAst())==addr,"private pthread address")
                require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),
                        f"unqualified access {addr:x}/{n} at {pc:x}")
                row.append((addr,n))
            accesses.append(tuple(sorted(row)))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    raise ValueError("clone scope not reached")


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    require(any((kind,base,filesz,memsz,align)==(7,0xe39760,0x78,0xcc,8)
                for kind,_,_,base,_,filesz,memsz,align in image.loads),"different executable PT_TLS")
    sequences={}
    traces={}
    paired=None
    for child in (True,False):
        ref=None
        for admitted in (False,True):
            worker=Worker(vdso,admitted,child)
            _,_,(trace,events)=execute(image,vdso,0,False,continuation=worker)
            if worker.projections is not None:
                require(paired is None or worker.projections==paired,"different shared-space sibling projections")
                paired=worker.projections
            require(ref is None or trace==ref,"different private worker trace")
            ref=trace
        name="child" if child else "parent"
        traces[name]=ref
        sequences[name]=[pc for pc,_,_ in ref]
        require(sequences[name].index(CLONE)==1001 and len(ref)==(1008 if child else 1036),
                "different parent or child instruction schedule")
        print(name,len(ref),events,flush=True)
    require(sequences["child"][:1002]==sequences["parent"][:1002],"different pre-birth schedule")
    require(paired=={role:rows[1002:] for role,rows in traces.items()},"different shared-space execution")
    require(render(sequences,paired)==TABLE.read_text(),"different worker interleaving table")
    # Move the child's stack write into the parent's byte while keeping every PC.
    altered=dict(paired)
    altered["child"]=[*paired["child"][:-1],(paired["child"][-1][0],[],[(0x51005d37,8)])]
    try:
        render(sequences,altered)
    except ValueError as err:
        require("outside thread partition" in str(err),"unexpected sibling overlap rejection")
    else:
        raise ValueError("accepted conflicting sibling access")
    for pc,old,new,expected in (
            (0xdb38af,"48c7442410000f3d00","48c7442410000e3d00","different clone3 sharing/TID"),
            (0xdb38c7,"48894c2438","4c89442438","different clone3 stack/TLS"),
            (0xdeb873,"4c89c7","4c89cf","different child TLS/argument")):
        altered=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            execute(altered,vdso,0,False,continuation=Worker(vdso,True,True))
        except ValueError as err:
            require(expected in str(err),f"unexpected mutation rejection: {err}")
        else:
            raise ValueError("altered clone accepted")
    if output:
        output.write_text(json.dumps(sequences,separators=(",",":"))+"\n")
        output.with_suffix(".access.json").write_text(json.dumps(paired,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--pcs",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.pcs)
