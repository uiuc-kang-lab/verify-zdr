"""Continue the authenticated userspace witness to the pending first stdin syscall."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from types import SimpleNamespace
from functools import partial

from triton import EXCEPTION, Instruction
if __name__=="__main__":
    from check_startup_descriptor import read_rows
from check_complete_auth_entry import execute, process_instruction
from check_recipient_slot_count import machine, step, substitute
from check_entry_environment import CACHE, HEAP, STACK, TLS
from check_genuine_entry import DIRECT_CLIENT, GENUINE, Image, require
from check_guest_vdso_clock import enrolled_elf, extract

SECOND = HEAP+0x100
ARENA, TOP = 0xeb41c0, HEAP+0x10000
PENDING = 0xdb4ec5
CHAIN = ((8,0xdb4eed),(40,0xde96b6),(72,0xd5c58f),(104,0xa82a05),
         (184,0xa77b66),(280,0xa7938d))


def memset_target(image):
    resolver=0xdc0e60
    require(image.irelative.get(0xeacb00)==resolver,"different memset slot")
    m=machine(image,resolver,resolver+image.sizes[resolver])
    m.setreg("rsp",STACK)
    m.put(STACK,8,0x60000000)
    pc=resolver
    for _ in range(32):
        if pc==0x60000000:
            require(m.get("rax")==0xdc83c0,"different memset fallback")
            return m.get("rax")
        pc=step(m,pc,())
    raise ValueError("memset resolver did not return")


def prepare(m, readable, writable, *, warm=False, resolved_memset=None):
    key=m.fixed(m.mem(0xebdfa8,8))
    m.put(CACHE,2,2)
    m.put(HEAP,8,(HEAP>>12)^SECOND)
    m.put(SECOND-8,8,33)
    m.put(SECOND,8,SECOND>>12)
    m.put(SECOND+8,8,key)
    # The main arena's 127 doubly-linked empty bins and top are public.
    for i in range(127):
        sentinel=ARENA+96+16*i
        m.put(sentinel+16,8,sentinel)
        m.put(sentinel+24,8,sentinel)
    m.put(ARENA+96,8,TOP)
    m.put(ARENA+0x888,8,0x80000)
    m.put(TOP+8,8,0x40001)
    regions=[(SECOND-16,SECOND+24),(ARENA,ARENA+0x898),(TOP,TOP+0x40000),
             (0xeb36a0,0xeb36d8)]
    readable.extend(regions)
    m.put(TLS+40,8,0x1234567800)
    readable.append((TLS+40,TLS+48))
    m.put(TLS+16,8,TLS)
    m.put(TLS+0x308,4,0)
    readable.extend([(TLS+16,TLS+24),(TLS+0x308,TLS+0x30c)])
    writable.append((0xeb8ca0,0xeb8ca1))
    writable.extend(regions)
    m.put(0xeb8ca0,1,int(warm))
    # The IFUNC was resolved before authentication under these loader words.
    if resolved_memset is None:
        for addr in (0xebe754,0xebe648):
            require(m.fixed(m.mem(addr,4))==0,"different fallback CPU features")
        m.put(0xeacb00,8,0xdc83c0)
    else:
        require(m.fixed(m.mem(0xeacb00,8))==resolved_memset,"different resolved memset")


def extend(m,image,readable,writable,*,instruction_model=None):
    require(m.fixed(m.mem(CACHE,2))==1 and m.fixed(m.mem(CACHE+128,8))==SECOND,"different remaining tcache node")
    mapped=[(base,base+size,off) for kind,mode,off,base,_,size,_,_ in image.loads if kind==1 and mode&1]
    events=[]
    trace=[]
    pc=GENUINE
    while len(trace)<9000:
        loc=next(((lo,off) for lo,hi,off in mapped if lo<=pc<hi),None)
        require(loc is not None,f"non-executable handler transfer {pc:x}, preceding {trace[-4:]}")
        lo,off=loc
        code=image.data[off+pc-lo:off+pc-lo+15]
        if code[:2]==b"\x0f\x05":
            nr=m.get("rax")
            fd=m.get("rdi")
            if nr==0:
                require(len(events)==4 and pc==PENDING and fd==4 and m.get("rdx")==65,"different pending read")
                rsp=m.get("rsp")
                require(m.get("rsi")==rsp+192 and all(m.fixed(m.mem(rsp+i,8))==v for i,v in CHAIN),"different pending call stack")
                require(m.fixed(m.mem(CACHE,2))==1 and m.fixed(m.mem(CACHE+128,8))==SECOND,
                        "frame lookup failed to restore its tcache node")
                require(m.fixed(m.mem(0xeb36d0,4))==0 and m.fixed(m.mem(ARENA+96,8))>TOP,
                        "cold stdin initialization did not allocate from top")
                return trace,events+[(0,1,2)]
            require(len(events)<4,f"extra syscall {nr}")
            row=(nr,fd)
            wanted=((72,7),(72,3),(332,3),(72,0))[len(events)]
            require(row==wanted,f"unexpected syscall {row}, expected {wanted}")
            if nr==72:
                require(pc==0xde982e,"different fcntl syscall site")
                command=m.get("rsi")
                if len(events)==1:
                    require(command==3,"different frame flag query")
                    result=1
                else:
                    require(command==1030 and m.get("rdx")==3,"different descriptor duplication")
                    result=3 if fd==7 else 4
            else:
                require(pc==0xdeaa37 and m.get("r10")==0xfff,"different statx site or mask")
                require(m.fixed(m.mem(m.get("rsi")))==0 and m.get("rdx") in (0x1000,0x1800),
                        "different statx path or flags")
                stat=m.get("r8")
                require(STACK-4096<=stat<=STACK-256,"statx destination outside stack")
                m.cpu.setConcreteMemoryAreaValue(stat,bytes(256))
                m.put(stat,4,0x7ff)
                m.put(stat+4,4,4096)
                m.put(stat+16,4,1)
                m.put(stat+28,2,0o10600)
                m.put(stat+32,8,42)
                m.put(stat+140,4,15)
                result=0
            events.append((nr,1 if fd==0 else 3,1))
            trace.append((pc,[],[]))
            m.setreg("rax",result)
            m.setreg("rcx",pc+2)
            m.cpu.symbolizeRegister(m.r.r11)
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
    raise ValueError("first input read not reached")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("kernel",type=Path)
    parser.add_argument("--pc-sequences",type=Path)
    parser.add_argument("--check-verus-table",action="store_true")
    parser.add_argument("--statx-state",choices=("cold","warm"),default="cold")
    args=parser.parse_args()
    image=Image(args.client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(args.kernel))
    require(memset_target(image)==0xdc83c0,"different memset dispatch")
    here=Path(__file__).resolve().parent/"startup-census-fixture"
    signed_rows=[]
    for arm in ("admitted","refused"):
        record=json.loads((here/arm/"replay.json").read_bytes())
        rows=read_rows(here/arm/"reply.bin",record["report_sha256"])
        require(record["report_sha256"]=="8eaab429f58c5d3caba4b5cfe08c7b293881cdc02489d71a9de9bc85b2db8f2d",
                "different enrolled startup report")
        require(len(rows)==73,"different signed census length")
        signed_rows.append(rows[-5:])
    warm=args.statx_state=="warm"
    continuation=SimpleNamespace(prepare=partial(prepare,warm=warm),extend=extend)
    sequences={}
    for match in (False,True):
        baseline=None
        for tag in (0,1):
            prefix,parts,(suffix,events)=execute(image,vdso,tag,match,continuation=continuation)
            require(len(prefix)==(1864 if match else 1831) and len(suffix)==1656-int(warm),"different completed instruction count")
            require(all(rows==events for rows in signed_rows),"different signed syscall projection")
            combined=prefix+suffix
            if baseline is not None:
                require(combined==baseline,"different native session-tag schedule")
            baseline=combined
            sequences["match" if match else "miss"]=[r[0] for r in combined]
            print("prefix",len(prefix),"suffix",len(suffix),"events",events,flush=True)
    for pc,before,after,reason in (
            (0xa7c504,"ba03000000","ba02000000","different descriptor duplication"),
            (0xa79373,"8b442434","8b442430","different pending read"),
            (0xd56a4f,"41b8ff0f0000","41b8fe0f0000","different statx site or mask")):
        bad=substitute(image,pc,bytes.fromhex(before),bytes.fromhex(after))
        try:
            execute(bad,vdso,0,False,continuation=continuation)
        except ValueError as error:
            require(reason in str(error),f"unexpected mutation failure: {error}")
        else:
            raise ValueError(f"altered syscall contract accepted at {pc:x}")
    if args.check_verus_table:
        from check_auth_interval_table import FIRST_TABLE, render_first
        require(render_first(sequences,warm=warm)==FIRST_TABLE.read_text(),"different Verus native schedule")
    if args.pc_sequences:
        args.pc_sequences.write_text(json.dumps(sequences,separators=(",",":"))+"\n")
