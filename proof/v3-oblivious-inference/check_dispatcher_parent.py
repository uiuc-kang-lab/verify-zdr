"""Extend the parent of the checkpoint worker to dispatcher creation."""
from check_dispatcher_parent_table import TABLE, render
import argparse
import json
from hashlib import sha256
from pathlib import Path

from triton import Instruction
from check_checkpoint_spawn_entry import AfterRelease, DEADLINE, PTHREAD
from check_complete_auth_entry import execute, enrolled_elf, extract, process_instruction
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_entry_environment import STACK
from check_worker_clone import BASE, PAGE, STACK_SIZE, prepare_pthread, run_pthread
from check_recipient_slot_count import substitute

PARENT=0xdb4461
DISPATCHER=0xa7ef80


class Parent(AfterRelease):
    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        prepare_pthread(m,readable,writable)

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        _,events=run_pthread(m,image,readable,writable,False)
        require(events==[13,14,9,10,14,435],"different initial creation")
        return dispatcher(m,image,readable,writable)


def dispatcher(m,image,readable,writable):
    pc=m.get("rip")
    require(pc==PARENT,"different parent entry")
    for ranges in (readable,writable):
        require((STACK-4096,STACK+1024) in ranges and (STACK-0x10000,STACK-4096) in ranges,
                "different parent stack extent")
        ranges.append((STACK-0x10000,STACK+1024))
    trace=[]
    calls=[]
    kernel=[]
    while len(trace)<8192:
        if pc==DISPATCHER:
            dispatch=m.get("rdx")
            observer=m.get("r8")
            latch=m.fixed(m.mem(dispatch,8))
            require(m.get("rcx")==6 and m.fixed(m.mem(observer,4))==4 and m.fixed(m.mem(latch))==2 and
                    m.fixed(m.mem(dispatch+8,8))==DEADLINE+100000000,"different dispatcher timer or observer")
            calls.append(pc)
        if pc==PTHREAD:
            arg=m.get("rcx")
            cap=m.fixed(m.mem(arg+8,8))
            attr=m.get("rsi")
            require(calls==[0xdb4479,DISPATCHER,0xde7134] and len(trace)==2438,"different dispatcher schedule")
            require(m.get("rdx")==0xd593c0 and m.fixed(m.mem(arg+16,8))==0xe39870 and
                    m.fixed(m.mem(0xe39888,8))==0xa73f00,"different notification callback")
            require(tuple(m.fixed(m.mem(attr+i,8)) for i in (16,24,32,40))==(PAGE,0,STACK_SIZE,0),
                    "different notification thread attributes")
            require(tuple(m.fixed(m.mem(cap+i,8)) for i in (32,40,48))==(dispatch,observer,1)
                    and m.fixed(m.mem(cap+56,4))==6,"different captured dispatcher arguments")
            return trace,kernel
        code=image.load(pc,15,5)
        if code[:2]==bytes.fromhex("0f05"):
            regs=tuple(m.get(k) for k in ("rax","rdi","rsi","rdx","r10"))
            if pc==0xdb4479:
                nr,how,mask,old,width=regs
                require((nr,how,old,width)==(14,2,0,8) and m.fixed(m.mem(mask,8))==0,
                        "different parent signal restoration")
                kernel.append((pc,[(mask,8)],[]))
                result=0
            elif pc==0xde7134:
                nr,pid,size,buf,_=regs
                require((nr,pid,size)==(204,0,128) and any(lo<=buf and buf+size<=hi for lo,hi in writable),
                        "different dispatcher affinity request")
                m.put(buf,8,1)
                kernel.append((pc,[],[(buf,8)]))
                result=8
            else:
                raise ValueError(f"unexpected syscall {regs} at {pc:x} following {calls}")
            calls.append(pc)
            trace.append((pc,[],[]))
            m.setreg("rax",result)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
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
                    require(m.fixed(cell.getLeaAst())==addr,"private parent address")
                require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),
                        f"unqualified access {addr:x}/{n} at {pc:x}")
                row.append((addr,n))
            accesses.append(sorted(row))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    raise ValueError("dispatcher scope not reached")


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    ref=None
    kernel_ref=None
    for admitted in (False,True):
        _,_,(trace,kernel_rows)=execute(image,vdso,0,False,continuation=Parent(vdso,admitted,False))
        require(ref is None or ref==trace,"private dispatcher parent trace")
        require(kernel_ref is None or kernel_rows==kernel_ref,"private dispatcher syscall footprint")
        ref=trace
        kernel_ref=kernel_rows
    require(render(ref)==TABLE.read_text(),"different dispatcher proof table")
    require(ref[79][0]==DISPATCHER and ref[931][0]==0xde7134,"different dispatcher boundaries")
    for _,reads,writes in ref+kernel_ref:
        for addr,width in reads+writes:
            require(addr+width<=BASE or addr>=BASE+STACK_SIZE+PAGE,"parent touches worker stack")
    for pc,old,new,expected in (
            (0xa789b3,"4489f9","4489f1","different dispatcher timer or observer"),
            (0xa73b5e,"488d0d0b5d3c00","488d0deb5c3c00","different notification callback"),
            (0xa7f038,"4c896c2438","4c89642438","different captured dispatcher arguments")):
        altered=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            execute(altered,vdso,0,False,continuation=Parent(vdso,True,False))
        except ValueError as err:
            require(expected in str(err),f"unexpected mutation rejection: {err}")
        else:
            raise ValueError("altered dispatcher accepted")
    print(f"{len(ref)} parent instructions, dispatcher entry at 79, affinity query at 931")
    if output:
        output.write_text(json.dumps(ref,separators=(",",":"))+"\n")
        output.with_suffix(".kernel.json").write_text(json.dumps(kernel_ref,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
