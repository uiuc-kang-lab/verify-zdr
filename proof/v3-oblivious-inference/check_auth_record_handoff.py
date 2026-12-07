"""Continue the enrolled client through a full private read to the real prepare call."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

from triton import Instruction
import check_auth_first_read as first
from check_complete_auth_entry import DIRECT_CLIENT, STACK, Image, execute, extract, enrolled_elf, process_instruction, require
from check_genuine_request_count import CALLS, ENTRY
from check_recipient_slot_count import substitute


class RecordHandoff:
    input_record=None
    def __init__(self,warm):
        self.warm=warm

    def prepare(self,m,readable,writable):
        first.prepare(m,readable,writable,warm=self.warm)

    def extend(self,m,image,readable,writable):
        before,events=first.extend(m,image,readable,writable)
        return deliver_record(m,image,readable,writable,before,events,input_record=self.input_record)


def deliver_record(m,image,readable,writable,before,events,instruction_model=None,input_record=None):
    require(events[-1]==(0,1,2) and m.get("rip")==first.PENDING,"different suspended input read")
    dest=m.get("rsi")
    if input_record is None:
        record=[m.arbitrary(dest+i) for i in range(65)]
    else:
        require(len(input_record)==65,"different sealed input length")
        m.cpu.setConcreteMemoryAreaValue(dest,input_record)
        record=[m.mem(dest+i) for i in range(65)]
    # The kernel returns exactly the 65 arbitrary bytes placed in the
    # requested buffer. Count the SYSCALL instruction once, at retirement.
    trace=[(first.PENDING,[],[])]
    pc=first.PENDING+2
    m.setreg("rax",65)
    m.setreg("rcx",pc)
    m.cpu.symbolizeRegister(m.r.r11)
    closed=False
    target=CALLS[0x281][1]
    while pc!=target:
        require(len(trace)<4096,"record delivery did not reach prepare")
        code=image.load(pc,15,5)
        if code.startswith(b"\x0f\x05"):
            require(not closed and (m.get("rax"),m.get("rdi"))==(3,4),"unexpected syscall after read")
            # Successful close of the owned stdin alias.
            m.setreg("rax",0)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
            trace.append((pc,[],[]))
            pc+=2
            closed=True
            continue
        ins=Instruction(pc,code)
        m.setreg("rip",pc)
        process_instruction(m,ins,code,pc,instruction_model)
        accesses=[]
        for cells,ranges in ((ins.getLoadAccess(),readable),(ins.getStoreAccess(),writable)):
            row=[]
            for cell,_ in cells:
                addr,n=cell.getAddress(),cell.getSize()
                if cell.getLeaAst() is not None:
                    require(m.fixed(cell.getLeaAst())==addr,"input selected a memory address")
                require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),
                        f"unqualified access at {pc:x}: {addr:x}/{n}")
                row.append((addr,n))
            accesses.append(sorted(row))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    require(closed and trace[-1][0]==ENTRY+0x281,"different prepare edge")
    frame=m.get("rsp")+8
    require(frame==STACK-8-6*8-0x968 and m.fixed(m.mem(frame-8,8))==0xa794f7,"different prepare frame")
    for register,offset in (("rdi",0xbc),("rsi",0x54c),("rdx",0x30),("rcx",0x138)):
        require(m.get(register)==frame+offset,"different prepare arguments")
    m.equal(frame+0xbc,record,"different private bytes passed into prepare")
    # Validate every byte of the three scratch regions consumed by prepare.
    for offset,width in ((0x54c,1052),(0x30,136),(0x138,1044)):
        for i in range(0,width,8):
            require(m.fixed(m.mem(frame+offset+i,min(8,width-i)))==0,"prepare scratch is not zero")
    return before,trace


def table(pcs):
    positions=defaultdict(list)
    for i,pc in enumerate(pcs,start=1):
        positions[pc].append(i)
    rows=["//! Native successful read through the prepare CALL, inclusive.",
          "use vstd::prelude::*;","verus! {",
          "pub closed spec fn positions(pc:u64)->Seq<int> {","    match pc {"]
    for pc,indices in sorted(positions.items()):
        rows.append(f"        {pc:#x}=>seq!["+ ", ".join(map(str,indices))+"],")
    return "\n".join(rows+["        _=>Seq::empty(),","    }","}",
        "pub proof fn landmarks()",
        "    ensures positions(0xdb4ec5)==seq![1int,103int], positions(0xa794f1)==seq![269int],",
        "{}","pub proof fn syscall_only(pc:u64)",
        "    requires positions(pc).contains(1int) || positions(pc).contains(103int),",
        "    ensures pc==0xdb4ec5u64,","{}","}",""])


def check(client,kernel,write=False):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    require(first.memset_target(image)==0xdc83c0,"different native memset resolution")
    previous=None
    for warm,matching in ((False,False),(True,False),(False,True),(True,True)):
        base,_,(pre,read)=execute(image,vdso,0,matching,continuation=RecordHandoff(warm))
        require(len(base)==(1864 if matching else 1831) and len(pre)==1656-int(warm),
                "different pre-read prefix")
        if previous is not None:
            require(read==previous,"different private handoff schedule across public classes")
        previous=read
        print(json.dumps(dict(warm=warm,key_match=matching,pre_read=len(base)+len(pre),
                              handoff=len(read),total=len(base)+len(pre)+len(read),
                              handoff_digest=sha256(json.dumps(read,separators=(",",":")).encode()).hexdigest())))

    digest=sha256(json.dumps(previous,separators=(",",":")).encode()).hexdigest()
    require(len(previous)==269 and digest=="c706585b4415125063586a4ef3a3caff0f480d4a4ceb3416fe971e404bc9cacb",
            "different read-to-prepare retirement or address schedule")
    bad=substitute(image,0xa793e8,b"\x39",b"\x3a")
    try:
        execute(bad,vdso,0,False,continuation=RecordHandoff(True))
    except ValueError as error:
        require(str(error)=="different private bytes passed into prepare",f"unexpected rejection: {error}")
    else:
        raise ValueError("accepted shifted private record")
    path=Path(__file__).with_name("auth_record_table.rs")
    text=table([row[0] for row in previous])
    if write:
        path.write_text(text)
    else:
        require(path.read_text()==text,"different Verus handoff PCs")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--write-table",action="store_true")
    args=cli.parse_args()
    check(args.client,args.kernel,args.write_table)
