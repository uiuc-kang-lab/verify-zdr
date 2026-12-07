"""Fill all 800 libc interiors in the enrolled canonical prepare instruction count."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
from triton import Instruction

from check_admitted_ordering import check as check_nonlibc, symbols, specialized
from check_auth_first_read import memset_target
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_entry_environment import STACK
from check_complete_auth_entry import execute, extract, enrolled_elf, process_instruction
from check_genuine_entry_copies import TUNING, dispatch
from check_genuine_request_count import arbitrary, require
from check_recipient_slot_count import END, Image, Machine, substitute
from check_tokenizer_libc_schedule import check as schedule, frame, output_displacements
from check_wipe import block
from compare_response_decoder import Image as LinkedImage
from check_genuine_frame import DIRECT_CLIENT

PREPARE, READ_SP = 0xa8a1b0, STACK-0x9f8
MEMCPY, MEMSET = 0xdc6210, 0xdc83c0
TUNING_WORDS = {**dict.fromkeys(TUNING,4096),0xeb3700:2048,0xeb8cd8:0}
# Interiors use RSP only at RET; this representative slot is below all buffers.
RETURN_SLOT = READ_SP-0x10000


def layout(path):
    image=LinkedImage(path,DIRECT_CLIENT)
    code=symbols(image)
    kernel=lambda name: specialized(image,code,name)
    prepare=kernel("16canonical_record7prepare")
    require(min(prepare)==PREPARE,"different canonical prepare entry")
    genuine=instructions(path,"19nitro_framed_client15genuine_request","t")
    require(indirect_target(image,genuine[0xa794f1])==PREPARE,"different genuine call target")
    block(genuine,min(genuine),"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x968,%rsp")
    base=STACK-8-48-0x968-8-frame(prepare,0x18)-8
    require(base==READ_SP,"different prepare_read stack")
    offsets=output_displacements(image,prepare)
    bases={"read stack":base,"read output":base+offsets["genuine"]}
    rows=schedule(image,kernel,kernel("9v3_prompt12prepare_read"),kernel("15encode_selected"))
    return [(op,bases[dst.region]+dst.offset,n,bases[src.region]+src.offset if src else None)
            for op,dst,n,src in rows]


def replay(raw,row,*,memcpy=MEMCPY,memset=MEMSET,tuning=TUNING_WORDS,instruction_model=None,return_pcs=False):
    operation,dst,n,src=row
    m=Machine(raw)
    entry=memcpy if operation=="memcpy" else memset
    require(operation in ("memcpy","memset"),"unreviewed libc operation")
    m.setreg("rsp",RETURN_SLOT)
    m.put(RETURN_SLOT,8,END)
    m.setreg("rdi",dst)
    m.setreg("rsi",src or 0)
    m.setreg("rdx",n)
    m.setreg("df",0)
    for addr,value in tuning.items():
        m.put(addr,8,value)
    for reg in ("rax","rbx","rcx","rbp","r8","r9","r10","r11","r12","r13","r14","r15",*(f"ymm{i}" for i in range(16))):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    saved={name:m.cpu.getRegisterAst(getattr(m.r,name)) for name in ("rbx","rbp","r12","r13","r14","r15")}
    if src:
        require(src+n<=dst or dst+n<=src,"overlapping memcpy")
        arbitrary(m,src,n)
    covered=set()
    pcs=[]
    pc=entry
    while pc!=END:
        require(len(pcs)<3000 and 0xdc3ad0<=pc<0xdc8900,"left selected libc body")
        pcs.append(pc)
        m.setreg("rip",pc)
        ins=Instruction(pc,raw[pc:pc+15])
        process_instruction(m,ins,raw[pc:pc+15],pc,instruction_model)
        if ins.getDisassembly()!="ret":
            regs=ins.getReadRegisters()+ins.getWrittenRegisters()
            require(all(m.cpu.getParentRegister(r).getName()!="rsp" for r,_ in regs),
                    "libc body observes the caller stack pointer")
        for cells,store in ((ins.getLoadAccess(),False),(ins.getStoreAccess(),True)):
            for access,_ in cells:
                addr,width=access.getAddress(),access.getSize()
                if access.getLeaAst() is not None:
                    require(m.fixed(access.getLeaAst())==addr,"private effective address")
                if store:
                    require(dst<=addr and addr+width<=dst+n,"libc writes beyond output")
                    covered.update(range(addr,addr+width))
                elif addr==RETURN_SLOT:
                    require(ins.getDisassembly()=="ret" and width==8,"unexpected access to caller stack")
                else:
                    require((src is not None and src<=addr and addr+width<=src+n) or
                            (addr in tuning and width==8),f"unqualified read {addr:x}/{width} at {pc:x} {row}")
        pc=m.get("rip")
    require(len(covered)==n and m.get("rax")==dst and m.get("rsp")==RETURN_SLOT+8,
            "partial output or invalid libc return")
    require(m.get("df")==0,"libc changed direction flag")
    for name,original in saved.items():
        m.require(m.cpu.getRegisterAst(getattr(m.r,name))==original,"libc changed a callee-saved register")
    for offset in range(0,n,32):
        expected=[m.mem(src+i) if src is not None else m.a.bv(0,8)
                  for i in range(offset,min(n,offset+32))]
        m.equal(dst+offset,expected,"wrong libc result byte")
    return pcs if return_pcs else len(pcs)


def witness(image,kernel):
    from check_auth_record_handoff import RecordHandoff

    class PreparationEntry(RecordHandoff):
        def extend(self,m,image,readable,writable):
            trace=super().extend(m,image,readable,writable)
            require(m.get("rip")==PREPARE and m.get("rsp")-72-8==READ_SP,"different live prepare frame")
            require(m.get("rcx")==READ_SP+0x190,"different live output base")
            for addr,value in {**TUNING_WORDS,0xeacaf8:MEMCPY,0xeacb00:MEMSET}.items():
                require(m.fixed(m.mem(addr,8))==value,"different live libc tuning or dispatch")
            return trace

    vdso=extract(enrolled_elf(kernel))
    for warm in (False,True):
        for matching in (False,True):
            execute(image,vdso,0,matching,continuation=PreparationEntry(warm))


def bind_costs(fees,module="prepare_scalar_cost.rs"):
    before=fees[:9]
    block=fees[9:12]
    after=fees[792:]
    require(len(fees)==800 and fees[9:792]==block*261,"different recognition memory schedule")
    def seq(values):
        return "seq!["+str(values[0])+"nat,"+",".join(map(str,values[1:]))+"]"
    function=f"""pub open spec fn cost(i:nat)->nat {{
    if i<9 {{
        {seq(before)}[i as int]
    }} else if i<792 {{
        {seq(block)}[(i-9)%3]
    }} else if i<800 {{
        {seq(after)}[i-792]
    }} else {{0}}
}}"""
    require(function in Path(__file__).with_name(module).read_text(),"different ordered Verus libc fees")


def check(path,kernel,pc_table=None,verify_table=False):
    image=Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different framed client")
    check_nonlibc(path,direct_framed=True)
    witness(image,kernel)
    rows=layout(path)
    start,end=0xdc04c0,0xdc8900
    raw=bytes(start)+image.load(start,end-start,5)+bytes(15)
    require(memset_target(image)==MEMSET and dispatch(raw,(0,0,0))==MEMCPY,"different fallback IFUNC implementations")
    sequences={row:replay(raw,row,return_pcs=True) for row in dict.fromkeys(rows)}
    costs={row:len(pcs) for row,pcs in sequences.items()}
    by_fee={str(len(pcs)):pcs for pcs in sequences.values()}
    require(all(by_fee[str(len(pcs))]==pcs for pcs in sequences.values()),"ambiguous cost-to-PC sequence")
    fees=[costs[row] for row in rows]
    bind_costs(fees)
    require(sum(fees)==48_336,"different enrolled libc subtotal")
    swapped=fees.copy()
    swapped[1],swapped[2]=swapped[2],swapped[1]
    try:
        bind_costs(swapped)
    except ValueError as error:
        require(str(error)=="different ordered Verus libc fees","wrong call-order rejection")
    else:
        raise ValueError("accepted reordered equal-total fees")
    changed=substitute(image,0xdc84fa,bytes.fromhex("0f114230"),bytes.fromhex("0f114220"))
    large=next(row for row in rows if row[2]==3192)
    try:
        replay(bytes(start)+changed.load(start,end-start,5)+bytes(15),large)
    except ValueError as error:
        require(str(error)=="partial output or invalid libc return","wrong store mutation rejection")
    else:
        raise ValueError("accepted truncated libc write")
    if verify_table:
        from check_prepare_scalar_pcs import TABLE, render
        require(render(by_fee)==TABLE.read_text(),"different formal scalar libc PCs")
    if pc_table:
        pc_table.write_text(json.dumps(by_fee,separators=(",",":"))+"\n")
    print(f"{len(costs)} public buffer tuples, {len(fees)} bodies, {sum(fees):,} libc instructions; "
          f"{12_430_470_217+sum(fees):,} through prepare RET.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--libc-pcs",type=Path)
    cli.add_argument("--check-libc-table",action="store_true")
    args=cli.parse_args()
    check(args.client,args.kernel,args.libc_pcs,args.check_libc_table)
