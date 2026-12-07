"""From a successful release sleep to the enrolled checkpoint thread scope."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from triton import Instruction
from check_auth_record_handoff import RecordHandoff
from check_complete_auth_entry import VDATA, VDSO, execute, enrolled_elf, extract, process_instruction
from check_entry_environment import STACK, TLS, CACHE, HEAP
from check_genuine_entry import DIRECT_CLIENT, Image, arbitrary, require
from check_prepare_release_cut import FRAME, RETURN, START
from check_recipient_slot_count import substitute

PTHREAD, DLSYM = 0xdb3f30,0xdb32f0
DEADLINE=210234567890
PATH=b"/v3-checkpoint-42/notice"
# One ordinary witness has authenticated socket 5, frame writer 7, duplicate 3,
# closed input alias 4. The public kernel allocates the lowest available fd.


class AfterRelease(RecordHandoff):
    fixed_prepare=None
    def __init__(self,vdso,admitted,lookup):
        super().__init__(warm=True)
        self.vdso=vdso
        self.admitted=admitted
        self.lookup=lookup

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        # Public initialized Rust main-thread handle and one surviving owner.
        current=HEAP+0x1000
        m.put(TLS,8,TLS)
        if not self.lookup:
            m.put(0xeb36d8,8,0)  # cached missing optional stack-minimum symbol
        m.put(TLS-72,8,current+16)
        m.put(TLS-64,8,1)
        m.put(0xeb8c68,8,1)  # Main thread already owns a Rust thread ID.
        m.put(current,8,1)
        m.put(current+8,8,1)
        readable.extend([(TLS,TLS+8),(TLS-72,TLS-64)])
        regions=[(TLS-0xc0,TLS-0xb0),(0xeb8bc8,0xeb8bd0),(0xeb8c68,0xeb8c70),(current,current+64),(CACHE,CACHE+640),(STACK-0x10000,STACK-4096)]
        readable.extend(regions)
        writable.extend(regions)

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        # Canonical prepare is summarized by its checked RET/ABI. The cleanup and
        # release sleep execute natively here on that same stack and allocator.
        require(m.get("rbx")==FRAME+0x54c and m.get("r14")==STACK+0x90,"different prepare live registers")
        m.setreg("rsp",FRAME)
        for name in ("rcx","rdx","rsi","rdi","r8","r9","r10","r11","cf","of","sf","zf","af","pf",
                     *(f"ymm{i}" for i in range(16))):
            m.cpu.symbolizeRegister(getattr(m.r,name))
        m.setreg("rax",int(self.admitted))
        if self.fixed_prepare is None:
            arbitrary(m,FRAME+0x30,136)
            arbitrary(m,FRAME+0x138,1044)
            arbitrary(m,FRAME+0x54c,1052)
        else:
            record=bytes(m.fixed(m.mem(FRAME+0xbc+i)) for i in range(65))
            accepted,body,template,ids=self.fixed_prepare(record)
            require(accepted==self.admitted and (len(body),len(template),len(ids))==(1052,136,1044),
                    "different enrolled preparation result")
            for address,data in ((FRAME+0x54c,body),(FRAME+0x30,template),(FRAME+0x138,ids)):
                m.cpu.setConcreteMemoryAreaValue(address,data)
        wire=[m.mem(FRAME+0x54c+i) for i in range(1052)]
        session=[m.mem(STACK+0x90+i) for i in range(304)]
        m.put(VDATA+48,8,3)
        m.put(VDATA+56,8,0)
        return run(m,image,self.vdso,readable,writable,self.admitted,wire,session,self.lookup,
                   getattr(self,"notice_socket",None))


def run(m,image,vdso,readable,writable,admitted,wire,session,lookup,notice_socket=None):
    trace=[]
    events=[]
    pc=START
    slept=False
    while len(trace)<12000:
        if pc==RETURN:
            require(slept and len(trace)==879 and m.get("rax")==0 and m.get("rsp")==FRAME,
                    "different successful release")
            trace.clear()  # preceding interval ends at this same machine state
        if pc==(DLSYM if lookup else PTHREAD):
            require([nr for nr,_ in events]==[41,42,283,286,283,286],"different kernel setup")
            if lookup:
                require(m.get("rdi")==0,"different dlsym handle")
                m.equal(m.get("rsi"),[m.a.bv(v,8) for v in b"__pthread_get_minstack\0"],"different dlsym name")
            else:
                require(m.fixed(m.mem(m.get("rsi")+32,8))==2*1024*1024,"different worker stack size")
                arg=m.get("rcx")
                cap=m.fixed(m.mem(arg+8,8))
                require(m.fixed(m.mem(arg+16,8))==0xe39850 and m.fixed(m.mem(0xe39868,8))==0xa73de0,
                        "different genuine worker vtable")
                require(m.fixed(m.mem(cap+48,8))==FRAME+0x54c and m.fixed(m.mem(cap+56,8))==1052,
                        "incorrect worker capture span")
                m.equal(cap+64,session,"different captured Noise session")
                require(m.fixed(m.mem(cap+376))==int(admitted),"different captured admission")
                m.require(m.mem(cap+368,4)==m.mem(FRAME+0x18,4),"different captured service descriptor")
                require(m.get("rdx")==0xd593c0 and m.fixed(m.mem(m.get("rsp"),8))==0xd44228,
                        "different worker entry")
            return trace,events
        if pc==0xa79603:
            expected=wire if admitted else [m.a.bv(0,8)]*len(wire)
            for offset in range(0,len(wire),32):
                m.equal(FRAME+0x54c+offset,expected[offset:offset+32],"incorrect masked wire")
        if pc==0xa7f9c0:
            require(m.get("rcx")==int(admitted) and m.get("rdx")==FRAME+0x138,"different checkpoint closure")
            require(m.fixed(m.mem(FRAME+0x138,8))==FRAME+0x54c and m.fixed(m.mem(FRAME+0x140,8))==1052,
                    "different private wire extent")
            m.equal(FRAME+0x148,session,"incorrect authenticated session copy")
        if VDSO<=pc<VDSO+len(vdso):
            code=vdso[pc-VDSO:pc-VDSO+15]
        else:
            code=image.load(pc,15,5)
        if pc==VDSO+0xa0d:
            require(code[:5]==bytes.fromhex("0f31909090"),"different vDSO clock class")
            m.setreg("rax",101)
            m.setreg("rdx",0)
            trace.append((pc,[],[]))
            pc+=2
            continue
        if code[:2]==b"\x0f\x05":
            nr=m.get("rax")
            a,b,c=[m.get(k) for k in ("rdi","rsi","rdx")]
            index=len(events)
            if nr==230 and not slept:
                require((pc,a,b,c,m.get("r10"))==(0xdb4ec5,1,1,FRAME+0x20,0),"different release sleep")
                require((m.fixed(m.mem(c,8)),m.fixed(m.mem(c+8,8)))==(2,234567890),"different release timestamp")
                slept=True
                result=0
            elif nr==41 and index==0:
                require((a,b,c)==(1,0x80002,0),"different Unix socket")
                result=4 if notice_socket is None else notice_socket(nr,(a,b,c))
            elif nr==42 and index==1:
                require(a==4 and c==len(PATH)+3 and m.fixed(m.mem(b,2))==1,"different observer endpoint")
                m.equal(b+2,[m.a.bv(v,8) for v in PATH+b"\0"],"different observer path")
                result=0 if notice_socket is None else notice_socket(nr,(a,PATH))
            elif nr==283 and index in (2,4):
                require((a,b)==(1,0x80000),"different timer type")
                result=6 if index==2 else 8
            elif nr==286 and index in (3,5):
                target=DEADLINE+(100000000 if index==3 else 0)
                require((a,b,m.get("r10"))==(6 if index==3 else 8,1,0),"different timer control")
                require(tuple(m.fixed(m.mem(c+i,8)) for i in (0,8,16,24))==(0,0,*divmod(target,1000000000)),
                        f"different timer deadline {tuple(m.fixed(m.mem(c+i,8)) for i in (0,8,16,24))} vs {target}")
                result=0
            else:
                raise ValueError(f"unexpected syscall {nr} at {pc:x} after {events}")
            if nr!=230:
                events.append((nr,pc))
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
                    require(m.fixed(cell.getLeaAst())==addr,"private checkpoint address")
                require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),f"unqualified access {addr:x}/{n} at {pc:x}")
                row.append((addr,n))
            accesses.append(sorted(row))
        trace.append((pc,*accesses))
        pc=m.get("rip")
    raise ValueError("checkpoint scope not reached")


def check(path,kernel,output=None):
    image=Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    sequences={}
    for lookup in (False,True):
        for match in (False,True):
            ref=None
            for admitted in (False,True):
                _,_,(trace,events)=execute(image,vdso,0,match,continuation=AfterRelease(vdso,admitted,lookup))
                require(ref is None or trace==ref,"different admitted/refused schedule")
                require(len(trace)==4062+14*int(match)-14*int(lookup),"different checkpoint instruction count")
                ref=trace
            name=("lookup_" if lookup else "cached_")+("match" if match else "miss")
            sequences[name]=[pc for pc,_,_ in ref]
            print(name,len(ref),[nr for nr,_ in events],flush=True)
    for pc,before,after,why in (
        (0xa795fb,"4489e6","31f690","incorrect masked wire"),
        (0xa7f767,"4c8dbe00e1f505","4c8dbe01e1f505","different timer deadline"),
        (0xa737d0,"488d0d79603c00","488d0d81603c00","different genuine worker vtable")):
        altered=substitute(image,pc,bytes.fromhex(before),bytes.fromhex(after))
        try:
            execute(altered,vdso,0,False,continuation=AfterRelease(vdso,True,False))
        except ValueError as err:
            require(why in str(err),f"unexpected control rejection: {err}")
        else:
            raise ValueError("altered checkpoint worker accepted")
    if output:
        output.write_text(json.dumps(sequences,separators=(",",":"))+"\n")



if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--pcs",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.pcs)
