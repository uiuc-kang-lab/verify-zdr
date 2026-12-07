"""Replay the first genuine worker from callback entry to its service request."""
import argparse
import json
from struct import pack
from pathlib import Path
from hashlib import sha256

from triton import Instruction
from check_auth_avx2 import register_instruction
from check_child_start import CALLBACK,native_row
from check_complete_auth_entry import execute,enrolled_elf,extract
from check_genuine_entry import DIRECT_CLIENT,Image,require
from check_worker_altstack import Installed
from check_recipient_slot_count import substitute

CIPHER=0x62202000
VTABLE=0xea4078
FIELDS=((0xb0,8,CIPHER),(0xb8,8,VTABLE),(0x128,4,1052),(0x12c,4,16),(0x120,1,0),(0x121,1,0),(0x122,1,0))


# These unmasked integer AVX2 instructions write only their vector destination.
# A fresh symbolic destination includes the real result for every secret value.
# Effective addresses and all later control decisions must still be fixed.
VECTOR_DATA=set("""vbroadcasti128 vinserti128 vperm2i128 vpshufb vpshufd
    vpshufhw vpshuflw vpslld vpsrld vpxor vpaddd vpor vpaddq vpand vpandn
    vpblendd vpbroadcastd vpbroadcastq vpcmpeqd vpermd vpermpd vpermps vpermq
    vpinsrd vpmovzxdq vpmuludq vpsllq vpsllvd vpsrlq vpsrlvd vpsrlvq
    vpunpckhqdq vpunpckldq vpunpcklqdq vandps vblendps vbroadcastf128
    vbroadcastss vshufps""".split())


def vector_row(m,code,pc,readable):
    ins=Instruction(pc,code)
    m.cpu.disassembly(ins)
    op=ins.getDisassembly().split()[0]
    if op=="vzeroupper":
        require(register_instruction(m,ins),"unexpected VZEROUPPER")
        return pc,[],[]
    if op not in VECTOR_DATA:
        return None
    dst,*args=ins.getOperands()
    require(code[0] in (0xc4,0xc5) and dst.getName().startswith(("ymm","xmm")),
            "unexpected vector instruction")
    loads=[]
    for arg in args:
        if hasattr(arg,"getBaseRegister"):
            base=arg.getBaseRegister().getName()
            require(base!="unknown" and
                    arg.getSegmentRegister().getName()=="unknown","unsupported AVX address")
            index=arg.getIndexRegister().getName()
            offset=0 if index=="unknown" else m.get(index)*arg.getScale().getValue()
            addr=(offset+(pc+ins.getSize() if base=="rip" else m.get(base))+arg.getDisplacement().getValue())%(1<<64)
            width=arg.getSize()
            require(any(lo<=addr and addr+width<=hi for lo,hi in readable),"AVX load outside live memory")
            loads.append((addr,width))
    m.cpu.symbolizeRegister(m.cpu.getParentRegister(dst))
    m.setreg("rip",pc+ins.getSize())
    return (pc,loads,[])


def retired_row(m,image,pc,readable,writable):
    code=image.load(pc,15,5)
    row=vector_row(m,code,pc,readable) if 0xd13000<=pc<0xd1ac00 and code[0] in (0xc4,0xc5) else None
    row=row if row is not None else native_row(m,code,pc,readable,writable)
    nxt=m.get("rip")
    if nxt==pc:
        require(code[:3] in (bytes.fromhex("f348ab"),bytes.fromhex("f348a5")) or
                code[:2] in (bytes.fromhex("f3a4"),bytes.fromhex("f3aa")),
                f"unreviewed repeated PC {pc:x}")
        repeated=0
        while nxt==pc and repeated<2048:
            another=native_row(m,code,pc,readable,writable)
            row=(pc,row[1]+another[1],row[2]+another[2])
            nxt=m.get("rip")
            repeated+=1
        require(nxt!=pc,"repeated instruction exceeds public buffer")
    return row,nxt


class RequestWrite(Installed):
    fixture=None

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        m.put(0xeb2c84,1,1)
        m.put(0xeb2c85,1,1)
        readable.append((CIPHER,CIPHER+32))
        writable.append((CIPHER,CIPHER+32))
        for i in range(32):
            m.arbitrary(CIPHER+i)

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        closure=m.get("rdi")
        wire=m.fixed(m.mem(closure+48,8))
        payload=[m.mem(wire+i) for i in range(1052)]
        descriptor=m.mem(closure+368,4)
        self.stream_descriptor=descriptor
        send_key=[m.mem(closure+64+i) for i in range(32)]
        self.receive_key=[m.mem(closure+96+i) for i in range(32)]
        provider_output=None
        accepted_record=None
        pc=CALLBACK
        rows=[]
        while len(rows)<150000:
            code=image.load(pc,15,5)
            if pc==0xa7e600:
                require(accepted_record is None and m.get("rdx")==1052 and m.get("r8")==1061,
                        "different padded request operand")
                accepted_record=m.get("rcx")
                require(m.fixed(m.mem(accepted_record))==1,"different request record type")
                self.request_id=[m.mem(accepted_record+1+i) for i in range(8)]
                m.equal(accepted_record+9,payload,"wrong prepared payload at request seal")
            if pc==0xd134d0:
                require(accepted_record is not None and provider_output is None and
                        (m.get("rdi"),m.get("rsi"),m.get("rcx"),m.get("r9"))==(CIPHER,0,0,1065),
                        "different request cipher arguments")
                m.equal(CIPHER,send_key,"different authenticated directional key")
                m.equal(m.get("r8")+4,[m.mem(accepted_record+i) for i in range(1061)],
                        "different padded provider input")
                sp=m.get("rsp")
                provider_output=m.fixed(m.mem(sp+8,8))
                require(m.fixed(m.mem(sp+16,8))==1081,"different provider ciphertext extent")
                if self.fixture is not None:
                    key=bytes(m.fixed(m.mem(CIPHER+i)) for i in range(32))
                    data=bytes(m.fixed(m.mem(m.get("r8")+i)) for i in range(1065))
                    self.request_cipher=self.fixture.encrypt(key,data)
            if pc==0xd12418 and self.fixture is not None:
                require(provider_output is not None and len(self.request_cipher)==m.get("rax")==1081,
                        "different native request cipher return")
                m.cpu.setConcreteMemoryAreaValue(provider_output,self.request_cipher)
            if code[:2]==b"\x0f\x05":
                require(pc==0xdb8e8c and m.get("rax")==44 and provider_output is not None,
                        "different first request syscall")
                m.require(m.cpu.getRegisterAst(m.r.edi)==descriptor,"wrong service descriptor")
                args=tuple(m.get(r) for r in ("rsi","rdx","r10","r8","r9"))
                require(args==(provider_output-4,1085,0x4000,0,0),f"different service send arguments {args}")
                frame=provider_output-4
                require(any(lo<=frame and frame+1085<=hi for lo,hi in readable),"inaccessible request frame")
                m.equal(frame,[m.a.bv(x,8) for x in (1081).to_bytes(4,"big")],"different service length prefix")
                m.equal(CIPHER,[m.a.bv(0,8)]*32,"uncleared cipher key")
                if self.fixture is not None:
                    self.request_wire=bytes(m.fixed(m.mem(frame+i)) for i in range(1085))
                rows.append((pc,[],[]))
                return rows
            try:
                row,pc=retired_row(m,image,pc,readable,writable)
                rows.append(row)
            except ValueError as err:
                raise ValueError(f"{err} at {pc:x} after {len(rows)} instructions") from err
        raise ValueError("missing worker request write")


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    require([image.relative[VTABLE+off] for off in (32,40,48)]==[0xd13160,0xd134d0,0xd13180]
            and image.load(0xd1483c,7,5)==bytes.fromhex("488d1535f81800"),"different resolved cipher table")
    reference=None
    for rseq in (False,True):
        for admit in (False,True):
            _,_,rows=execute(image,vdso,0,False,continuation=RequestWrite(vdso,admit,rseq),session_fields=FIELDS)
            require(reference is None or reference==rows,"different private request write trace")
            reference=rows
    digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in reference)).hexdigest()
    require(len(reference)==17463 and digest=="a5c304d7eaba2cbcb3e1bc0165abf892c1e7b1c815d19d6b8a4e7830ef097a99",
            "different client request send schedule")
    for pc,original,replacement,reason in (
            (0xa7e712,"31d2","b201","different request cipher arguments"),
            (0xa80a0f,"4c89ea","4c89f2","different service send arguments")):
        changed=substitute(image,pc,bytes.fromhex(original),bytes.fromhex(replacement))
        try:
            execute(changed,vdso,0,False,continuation=RequestWrite(vdso,False,False),session_fields=FIELDS)
        except ValueError as err:
            require(str(err).startswith(reason),f"unexpected request mutation failure {err}")
        else:
            raise ValueError(f"altered request instruction at {pc:x} passed")
    encoded=json.dumps(reference,separators=(",",":"))+"\n"
    require(sha256(encoded.encode()).hexdigest()=="106e66d9e83aa8d35c0ce934aeb2b94702ce87941abf9e0fc762a455684407ed",
            "different qualified request memory addresses")
    if output:
        output.write_text(encoded)
    print(len(reference),digest)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
