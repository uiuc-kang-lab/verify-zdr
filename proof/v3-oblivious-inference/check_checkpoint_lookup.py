"""Continue native execution along the fresh stack-minimum lookup through the negative cache store to pthread_create."""
import argparse
import json
import struct
from pathlib import Path
from hashlib import sha256

from triton import Instruction
from check_checkpoint_spawn_entry import AfterRelease, DLSYM
from check_complete_auth_entry import execute, extract, enrolled_elf, process_instruction
from check_genuine_entry import Image, DIRECT_CLIENT, arbitrary, require
from check_entry_environment import TLS
from checkpoint_loader_state import VDSO_MAP, VDSO, FIELDS
from check_recipient_slot_count import machine, step, substitute

ARGV, ARG0 = 0x5a000000, 0x5a001000
PROGRAM = b"/opt/v3/nitro-framed-client\0"
ALLOC = 0xdbe010


class Lookup(AfterRelease):
    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        fields = json.loads(FIELDS.read_text())
        for addr,size,value in fields:
            if addr == VDSO_MAP+0x398:
                # The ELF segment in the enrolled guest vDSO supplies its own end.
                phoff, = struct.unpack_from("<Q",self.vdso,32)
                entsize,num = struct.unpack_from("<HH",self.vdso,54)
                headers = [struct.unpack_from("<II6Q",self.vdso,phoff+i*entsize) for i in range(num)]
                value = VDSO+max(vaddr+mem for kind,_,_,vaddr,_,_,mem,_ in headers if kind==1)
            m.put(addr,size,value)
            readable.append((addr,addr+size))
        for addr,size,val in [(0xeaaaf0,8,ARGV),(ARGV,8,ARG0),(TLS-48,8,0),(TLS+0x2d0,4,31337),
                              (TLS+0x8f8,8,0),(TLS+0x18,4,0)]:
            m.put(addr,size,val)
            readable.append((addr,addr+size))
        m.cpu.setConcreteMemoryAreaValue(ARG0,PROGRAM)
        readable.extend([(ARG0-32,ARG0+64),(TLS+0x28,TLS+0x38),(0xeb4b20,0xeb4b48)])
        writable.extend([(0xeb4b20,0xeb4b48),(TLS+0x8f8,TLS+0x900),(TLS-48,TLS-40),(0xeb36d8,0xeb36e0)])
        arbitrary(m,TLS+0x30,8)
        m.put(0xeacb80,8,0xdc6200)

    def extend(self,m,image,readable,writable):
        prefix,_=super().extend(m,image,readable,writable)
        require(m.get("rip")==DLSYM and m.fixed(m.mem(0xeb36d8,8))==1,"fresh lookup not reached")
        require([m.fixed(m.mem(a,n)) for a,n in ((0xebe754,4),(0xebe648,4),(0xebe62d,1))]==[0,0,0],
                "different scalar resolver words")
        res=image.irelative[0xeacb80]
        require(res==0xdc0d60,"different mempcpy resolver")
        rm=machine(image,res,res+image.sizes[res])
        rm.setreg("rsp",0x60010000)
        rm.put(0x60010000,8,0x60000000)
        rpc=res
        for _ in range(40):
            if rpc==0x60000000:
                break
            rpc=step(rm,rpc,())
        require(rpc==0x60000000 and rm.get("rax")==0xdc6200,"different fallback mempcpy")
        require(m.fixed(m.mem(0xeacb80,8))==rm.get("rax"),"different resolved mempcpy")
        allocs=[]
        trace=[]
        while len(trace)<10000:
            pc=m.get("rip")
            if pc == 0xdb3f30:
                require(m.fixed(m.mem(0xeb36d8,8))==0,"missing negative cache store")
                require(allocs==[(861,69),(1554,24)] and len(trace)==1830,"different loader allocation or schedule")
                require(m.fixed(m.mem(m.get("rsi")+32,8))==2097152 and m.get("rdx")==0xd593c0
                        and m.fixed(m.mem(m.get("rsp"),8))==0xd44228,"different pthread_create call")
                return prefix,trace
            if pc == ALLOC:
                allocs.append((len(trace),m.get("rdi")))
            if pc==0xd442a5:
                require(m.get("rax")==0,"dlsym returned non-NULL")
            if pc==0xe1854a:
                raise ValueError("lookup entered hash table despite zero main-map buckets")
            m.setreg("rip",pc)
            if pc<0x10000:
                raise ValueError(f"unresolved target after {trace[-1][0]:x} at {len(trace)}")
            code=image.load(pc,15,5)
            ins=Instruction(pc,code)
            process_instruction(m,ins,code,pc)
            accesses=[]
            for cells,ranges in ((ins.getLoadAccess(),readable),(ins.getStoreAccess(),writable)):
                row=[]
                for cell,_ in cells:
                    addr,n=cell.getAddress(),cell.getSize()
                    if cell.getLeaAst() is not None:
                        require(m.fixed(cell.getLeaAst())==addr,"private loader address")
                    require(any(lo<=addr and addr+n<=hi for lo,hi in ranges),
                            f"unqualified loader access {addr:x}/{n} at {pc:x}")
                    row.append((addr,n))
                accesses.append(sorted(row))
            trace.append((pc,*accesses))
        raise ValueError("pthread_create not reached")


def pinned_image(client):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT, "different client")
    # The only dynamic symbol is the undefined sentinel. In particular the
    # ordinary local text symbol cannot supply a definition via RTLD_DEFAULT.
    shoff,=struct.unpack_from("<Q",image.data,40)
    size,count=struct.unpack_from("<HH",image.data,58)
    sections=[struct.unpack_from("<II4QII2Q",image.data,shoff+i*size) for i in range(count)]
    dyn,=[section for section in sections if section[1]==11]
    require(dyn[5]==dyn[-1]==24 and image.data[dyn[4]:dyn[4]+24]==bytes(24),"different dynamic symbols")
    return image


def check(client,kernel,output):
    image=pinned_image(client)
    vdso=extract(enrolled_elf(kernel))
    ref=None
    sequences={}
    for match in (False,True):
        for admit in (False,True):
            _,_,(prefix,trace)=execute(image,vdso,0,match,continuation=Lookup(vdso,admit,True))
            require(ref is None or ref==trace,"different fresh lookup trace")
            ref=trace
            name="match" if match else "miss"
            pcs=[pc for pc,_,_ in prefix+trace]
            require(len(pcs)==5878+14*int(match),"different fresh post-release total")
            require(name not in sequences or sequences[name]==pcs,"different fresh post-release PCs")
            sequences[name]=pcs
    for pc,old,new,why in ((0xe18548,"747a","757a","entered hash table"),
                           (0xd442a5,"4889052cf41600","90909090909090","missing negative cache store")):
        altered=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            execute(altered,vdso,0,False,continuation=Lookup(vdso,False,True))
        except ValueError as err:
            require(why in str(err),f"unexpected mutation rejection {err}")
        else:
            raise ValueError("mutated loader code accepted")
    if output:
        output.write_text(json.dumps(sequences,separators=(",",":"))+"\n")
    print("fresh lookup 1,830 instructions, post-release totals 5,878 and 5,892, two mutations rejected")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--pcs",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.pcs)
