"""Follow alternate-stack-enabled worker startup to Rust's stack guard registration."""
import argparse
import ctypes
import subprocess
import tempfile
from struct import pack
from hashlib import sha256
from pathlib import Path

from check_child_start import Child,run_startup
from check_worker_clone import Worker,BASE,PAGE,CLONE
from check_recipient_slot_count import Machine,substitute
import check_worker_evex_copy as evex
from check_complete_auth_entry import execute,enrolled_elf,extract
from check_genuine_entry import DIRECT_CLIENT,Image,require

GUARD=0xd57c60


class Guard(Child):
    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        m.put(0xeb8c58,1,1)
        m.put(0xeacb80,8,0xdc5a10)
        m.put(0xeacb90,8,0xdcf880)

    def extend(self,m,image,readable,writable):
        birth,_=Worker.extend(self,m,image,readable,writable)
        trace,events=run_startup(m,image,readable,writable,self.rseq,31338,GUARD)
        require(m.get("rdi")==BASE and m.get("rsi")==BASE+2*PAGE,"different requested stack guard bounds")
        return birth,trace,events


def hardware(image):
    # Use aligned public operands for the page-contained strchrnul route.
    source=[".text",".globl copy120","copy120:","mov $120,%edx"]
    order=(0xdc5a49,0xdc5b16,0xdc5ad1,0xdc5ad9,0xdc5ae1,0xdc5ae7,0xdc5aee,0xdc5af6)
    def original(pc,n):
        return ".byte "+",".join(str(b) for b in image.load(pc,n,5))
    for pc in order:
        source.append(original(pc,len(evex.MOVES[pc][0])//2))
    source.extend(["ret",".globl scan","scan:",original(0xdcf880,0xdcf8b0-0xdcf880)])
    for idx in range(3):
        source.append(f"vmovdqu64 %zmm{16+idx},{64*idx}(%rdx)")
    source.extend(["ret",'.section .note.GNU-stack,"",@progbits'])
    with tempfile.TemporaryDirectory() as tmp:
        library=Path(tmp)/"transfer.so"
        subprocess.run(["cc","-x","assembler","-shared","-nostdlib","-o",str(library),"-"],
                       input=("\n".join(source)+"\n").encode(),check=True)
        native=ctypes.CDLL(str(library))
        native.copy120.argtypes=[ctypes.c_void_p,ctypes.c_void_p]
        native.scan.argtypes=[ctypes.c_void_p,ctypes.c_uint,ctypes.c_void_p]
        native.scan.restype=ctypes.c_uint
        payload=bytes((i*17+13)%256 for i in range(120))
        out=ctypes.create_string_buffer(120)
        native.copy120(out,payload)
        m=Machine(b"")
        m.setreg("rsi",0x5000);m.setreg("rdi",0x6000);m.setreg("rdx",120)
        m.cpu.setConcreteMemoryAreaValue(0x5000,payload)
        for pc in order:
            evex.move(m,image.load(pc,15,5),pc,[(0x5000,0x5078)],[(0x6000,0x6078)])
        require(m.cpu.getConcreteMemoryAreaValue(0x6000,120)==out.raw==payload,"different native TLS copy")
        buf=ctypes.create_string_buffer(128)
        address=(ctypes.addressof(buf)+31)&~31
        for needle,data in ((0,bytes(range(32))), (0xf1,bytes([9,0xf1]*16)),
                            (0xab,bytes([0xcc]*30+[0,0xab]))):
            ctypes.memmove(address,data,32)
            vec=ctypes.create_string_buffer(192)
            mask=native.scan(address,needle,vec)
            m.cpu.setConcreteMemoryAreaValue(0x5000,data)
            m.setreg("rdi",0x5000);m.setreg("rsi",needle)
            evex.short_strchrnul(m,image,[(0x5000,0x5020)])
            require(m.get("rax")==mask and b"".join(m.get(f"zmm{i}").to_bytes(64,"little")
                    for i in (16,17,18))==vec.raw,"different native format scan")


def check(client,kernel):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    hardware(image)
    vdso=extract(enrolled_elf(kernel))
    for rseq in (False,True):
        ref=None
        for admit in (False,True):
            _,_,out=execute(image,vdso,0,False,continuation=Guard(vdso,admit,rseq))
            require(ref is None or out==ref,"different private worker guard trace")
            ref=out
        birth,trace,events=ref
        pcs=[row[0] for row in birth]
        require(len(birth)==1002 and pcs.index(CLONE)==995 and len(trace)==3537+29*int(rseq),
                "different worker guard instruction counts")
        require(events==([334] if rseq else [])+[273,14,186,9,11,10,204],"different worker guard syscalls")
        digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in birth+trace)).hexdigest()
        expected=("95fa3d451434a9abf44874bde47bff3b0bde587663dab7b758d7e12d849a60f9",
                  "7237f6c0baca3069c39f59d50c894411a2d886767b1c6e4c3065d16a589c1839")
        require(digest==expected[int(rseq)],"different vector TLS and stack guard PCs")
        print(rseq,len(birth),len(trace),digest,flush=True)
    changed=substitute(image,0xd58e5c,bytes.fromhex("498d341e"),bytes.fromhex("498d341f"))
    try:
        execute(changed,vdso,0,False,continuation=Guard(vdso,True,False))
    except ValueError as err:
        require(str(err)=="different requested stack guard bounds",f"unexpected control failure {err}")
    else:
        raise ValueError("altered stack guard accepted")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel)
