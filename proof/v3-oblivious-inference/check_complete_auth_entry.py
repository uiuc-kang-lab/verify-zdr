"""Execute authenticated entry and every transitive userspace callee in one machine state."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from triton import EXCEPTION, Instruction
from check_entry_environment import ARRAY, CACHE, HEAP, KEYS, STACK, STRINGS, TLS, setup
from check_genuine_entry import DIRECT_CLIENT, GENUINE, START, Image, arbitrary, require
from check_genuine_entry_copies import TUNING
from check_guest_vdso_clock import extract, enrolled_elf
from check_recipient_slot_count import Machine, substitute

VDSO=0x58000000
VDATA=VDSO-0x3f80
# Each outer CALL is charged to its caller. The verified interval ends at the
# handler's entry before executing any of its instructions.
CALLEES={0xa79ed6:"first_copy",0xa7ecd9:"clock",0xa7eb0b:"deadline",
         0xa7ec4e:"free",0xa79fb1:"role",0xa7a011:"second_copy"}


def process_instruction(m, ins, code, pc, instruction_model=None):
    if instruction_model is not None and instruction_model(m, ins):
        # Only these reviewed register-only, fall-through encodings may be modeled.
        # The normal trace and PC count still include the decoded instruction.
        require(code[:ins.getSize()] in (bytes.fromhex("c5f877"), bytes.fromhex("c4e268f5c1"))
                and m.get("rip")==pc+ins.getSize(),"incorrect register-only instruction model")
    else:
        require(m.cpu.processing(ins)==EXCEPTION.NO_FAULT,f"unsupported {pc:x}: {ins}")


def execute(image,vdso,tag,matching,continuation=None,instruction_model=None,session_fields=()):
    _,_,relocs=setup(image)
    raw=image.data
    m=Machine(b"")
    mapped=[]
    for kind,mode,off,base,_,size,memsize,_ in image.loads:
        if kind!=1:
            continue
        mapped.append((base,base+memsize,mode,off,size))
        if size:
            m.cpu.setConcreteMemoryAreaValue(base,raw[off:off+size])
    for addr,target in relocs.items():
        m.put(addr,8,target)
    # Concrete public environment. All values and the TLS/arena layout are
    # shared between related executions; the private session remains symbolic.
    deadline=b"210234567890"
    pos=STRINGS
    for i,(name,value) in enumerate(zip(KEYS,(deadline,b"/v3-checkpoint-42/notice",b"1",b"7",b"genuine"))):
        m.put(ARRAY+8*i,8,pos)
        item=name+b"="+value+b"\0"
        m.cpu.setConcreteMemoryAreaValue(pos,item)
        pos+=len(item)
    m.setreg("fs",TLS)
    key=int.from_bytes(deadline[8:16].ljust(8,b"\0"),"little") ^ int(not matching)
    for addr,size,value in [(ARRAY+40,8,0),(0xebe038,8,ARRAY),(0xebe028,8,0),(0xeb8c10,4,0),
            (0xeb8c18,1,0),(0xebdfb8,1,1),(TLS-40,8,CACHE),(0xeb4188,8,64),(0xeb4198,8,7),
            (CACHE,2,1),(CACHE+128,8,HEAP),(HEAP-8,8,33),(HEAP,8,HEAP>>12),(HEAP+8,8,key),
            (0xebdfa8,8,key),(0xeb4a58,1,1),(0xeaab28,8,VDSO+0xd10),
            (VDATA,4,2),(VDATA+4,4,1),(VDATA+8,8,100),(VDATA+24,4,1),(VDATA+28,4,0),
            (VDATA+48,8,1),(VDATA+56,8,234567889)]:
        m.put(addr,size,value)
    for addr in TUNING:
        m.put(addr,8,4096)
    for reg in ("rax","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15","rbp"):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    arbitrary(m,STACK-4096,4096+1024)
    m.setreg("rsp",STACK)
    m.put(STACK+0x1b3,1,tag)
    for offset,width,value in session_fields:
        require(width in (1,2,4,8) and 0<=offset and offset+width<=304 and not (offset<=0x123<offset+width),
                "invalid authenticated session field")
        m.put(STACK+0x90+offset,width,value)
    session=[m.mem(STACK+0x90+i) for i in range(304)]
    descriptor=m.mem(STACK+0x1c,4)
    writable=[(STACK-4096,STACK+1024),(HEAP,HEAP+24),(CACHE,CACHE+2),(CACHE+128,CACHE+136),
              (TLS-56,TLS-52),(0xeb8c10,0xeb8c14)]
    readable=writable+[(base,end) for base,end,mode,_,_ in mapped if mode&4]+[
        (HEAP-16,HEAP),(ARRAY,ARRAY+48),(STRINGS-64,pos+64),(TLS-40,TLS-32),(VDATA,VDATA+64)]
    if continuation:
        continuation.prepare(m,readable,writable)
    pc=START
    trace=[]
    counts=Counter()
    active=None
    clock_out=None
    while pc!=GENUINE:
        require(len(trace)<8192,"authenticated path did not reach dispatch")
        if active and pc==active[1]:
            if active[0]=="clock":
                require(clock_out is not None and m.fixed(m.mem(clock_out,8))==1
                        and m.fixed(m.mem(clock_out+8,8))==234567890,"incorrect sampled clock")
            active=None
        if pc==VDSO+0xd10:
            require(m.get("rdi")==1 and active is not None and active[0]=="clock","unexpected vDSO entry")
            clock_out=m.get("rsi")
        counts[active[0] if active else "entry"]+=1
        if pc in CALLEES:
            require(active is None,"unexpected nested outer call")
            active=CALLEES[pc],pc+6
        if VDSO<=pc<VDSO+len(vdso):
            code=vdso[pc-VDSO:pc-VDSO+15]
        else:
            region=next(((lo,off) for lo,_,mode,off,size in mapped if mode&1 and lo<=pc<lo+size),None)
            require(region is not None,f"control left executable code at {pc:x}")
            i=region[1]+pc-region[0]
            code=raw[i:i+15]
        if pc==VDSO+0xa0d:
            require(code[:5]==bytes.fromhex("0f31909090"),"unexpected mapped TSC alternative")
            m.setreg("rax",101)
            m.setreg("rdx",0)
            trace.append((pc,[],[]))
            pc+=2
            continue
        m.setreg("rip",pc)
        ins=Instruction(pc,code)
        process_instruction(m, ins, code, pc, instruction_model)
        accesses=[]
        for cells,ranges in ((ins.getLoadAccess(),readable),(ins.getStoreAccess(),writable)):
            row=[]
            for cell,_ in cells:
                addr,n=cell.getAddress(),cell.getSize()
                if cell.getLeaAst() is not None:
                    require(m.fixed(cell.getLeaAst())==addr,"private address")
                require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),f"unqualified access {addr:x}/{n} at {pc:x}")
                row.append((addr,n))
            accesses.append(sorted(row))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    require(active is None and trace[-1][0]==0xa7a02d and m.get("rsp")==STACK-8,"different final dispatch")
    require(m.get("rdx")==STACK+0x90 and m.get("rdi")==STACK+0x1c0
            and m.get("rcx")==2 and m.get("r8")==234567890,"different dispatch ABI")
    m.require(m.cpu.getRegisterAst(m.r.esi)==descriptor,"changed stream descriptor")
    m.equal(STACK+0x90,session,"changed authenticated session")
    if continuation:
        return trace,dict(counts),continuation.extend(m,image,readable,writable)
    require(m.fixed(m.mem(CACHE,2))==0 and m.fixed(m.mem(CACHE+128,8))==0,"different final allocator state")
    return trace,dict(counts)


def check(client,bzimage,output=None):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different client")
    vdso=extract(enrolled_elf(bzimage))
    expected={False:(1831,"3a31f278dd3cc5237bf56b732a5dfd390ed65fa7ecd772e377f937079fe916dd"),
              True:(1845,"7e7bbdeaaa051c100886faf26d88e6db292eaff778694bfdcb2dd00c64b127cc")}
    schedules={}
    for match in (False,True):
        trace,parts=execute(image,vdso,0,match)
        other,fees=execute(image,vdso,1,match)
        require(trace==other and parts==fees,"different session-tag schedule")
        digest=sha256(json.dumps(trace,separators=(",",":")).encode()).hexdigest()
        require((len(trace),digest)==expected[match],"different continuous instruction or access schedule")
        require(parts==dict(entry=273,first_copy=85,clock=68,deadline=575,free=80 if match else 66,
                            role=679,second_copy=85),"different component accounting")
        schedules["match" if match else "miss"]=[row[0] for row in trace]
        print(json.dumps(dict(key_match=match,total=len(trace),components=parts,schedule=digest)))
    # Bypass only the content pins. The first mutation consults a symbolic
    # session byte as the tag. The second writes nanoseconds to the seconds slot.
    changed=substitute(image,0xa79e98,b"\xb3",b"\xb2")
    require(vdso[0xa7a:0xa7d]==bytes.fromhex("4c8906"),"different vDSO time store")
    bad_clock=vdso[:0xa7a]+bytes.fromhex("488906")+vdso[0xa7d:]
    for candidate,clock,reason in ((changed,vdso,"data-dependent address or control flow"),
                                   (image,bad_clock,"incorrect sampled clock")):
        try:
            execute(candidate,clock,0,False)
        except ValueError as error:
            require(str(error)==reason,f"unexpected control rejection: {error}")
        else:
            raise ValueError("accepted mutated authenticated entry")
    from check_auth_interval_table import TABLE, render
    require(render(schedules)==TABLE.read_text(),"different Verus authenticated-entry table")
    if output is not None:
        output.write_text(json.dumps(schedules,separators=(",",":"))+"\n")
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("bzimage",type=Path)
    parser.add_argument("--pcs-out",type=Path)
    args=parser.parse_args()
    check(args.client,args.bzimage,args.pcs_out)
