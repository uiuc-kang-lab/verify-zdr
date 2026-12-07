"""Replay the worker's authenticated response from its provider call to read_and_deliver return."""
import argparse
import json
from struct import pack
from pathlib import Path
from triton import Instruction
from hashlib import sha256

from check_worker_response_read import (ResponseRead,FIELDS,DIRECT_CLIENT,Image,execute,enrolled_elf,extract,
                                       retired_row,require)
from check_worker_response_return import START
from check_worker_provider_fixture import Provider
from check_public_fixture_input import fixture as record_for
from check_service_response_wire import transcript,vector
from check_recipient_slot_count import substitute
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from check_worker_request_write import CIPHER
DH=0x62204000
HASH=0x62205000
OBJECTS=((0x80,1,0xea3fa8,0),(0x90,DH,0xea3f48,64),
         (0xa0,HASH,0xea3fc8,112),(0xb0,CIPHER,0xea4078,32))
OPEN_FIELDS=FIELDS+tuple((where,8,v) for off,addr,table,n in OBJECTS[:3]
                         for where,v in ((off,addr),(off+8,table)))

def receipt_row(m,image,pc,readable,writable):
    if 0xd23640<=pc<0xd23a00:
        ins=Instruction(pc,image.load(pc,15,5))
        m.cpu.disassembly(ins)
        if ins.getDisassembly().split()[0] in ("pblendw","palignr","pshufb","sha256rnds2","sha256msg1","sha256msg2"):
            args=ins.getOperands()
            require(args[0].getName().startswith("xmm") and all(not hasattr(x,"getBaseRegister") for x in args),
                    "unreviewed SHA digest operand")
            m.cpu.symbolizeRegister(m.cpu.getParentRegister(args[0]))
            m.setreg("rip",pc+ins.getSize())
            return (pc,[],[]),pc+ins.getSize()
    return retired_row(m,image,pc,readable,writable)


class Peer:
    def __init__(self,provider,service,admit,corrupt,select=None):
        self.provider=provider
        self.select=select
        self.service=service
        self.admit=admit
        self.corrupt=corrupt
        self.send_key,self.receive_key=transcript()[-2:]

    def encrypt(self,key,data):
        require(key==self.send_key and len(data)==1065,"wrong session request key or plaintext")
        cipher=self.provider.encrypt(key,data)
        require(cipher==ChaCha20Poly1305(key).encrypt(bytes(12),data,b""),"wrong native request encryption")
        return cipher

    def respond(self,request):
        key,self.record,frame=vector(self.service,self.admit,bytes(8),request_wire=request,select=self.select)
        require(key==self.receive_key,"different service and client directional keys")
        expected=(26).to_bytes(4,"big")+self.record
        cipher=frame[4:]
        require(self.provider.encrypt(key,expected)==cipher,"real client and service ciphertext differ")
        self.tag=cipher[30:]
        self.pad=self.provider.encrypt(key,bytes(30))[:30]
        if self.corrupt:
            cipher=cipher[:-1]+bytes([cipher[-1]^1])
        self.opened=self.provider.decrypt(key,cipher)
        require(self.opened==(None if self.corrupt else expected),"wrong native client authentication")
        self.wire=frame[:4]+cipher
        return self.wire


class Open(ResponseRead):
    def __init__(self,vdso,admitted,rseq,*,peer=None,valid=True,mutation=None):
        super().__init__(vdso,admitted,rseq)
        self.mutation=mutation
        self.valid=valid
        self.fixture=peer
        if peer is not None:
            self.fixed_prepare=peer.provider.prepare
            self.input_record=record_for(0 if admitted else 1)

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        for off,addr,table,n in OBJECTS:
            if n:
                chunk=(n+23)&~15
                m.put(addr-8,8,chunk|1)
                readable.append((addr-16,addr+chunk-8))
                writable.append((addr-16,addr+chunk-8))
                for i in range(n):
                    m.arbitrary(addr+i)
        m.put(0xeb2c87,1,1)  # warm SHA-NI dispatch after the authenticated handshake

    def extend(self,m,image,readable,writable):
        self.before,self.receive=super().extend(m,image,readable,writable)
        if self.mutation is not None:
            site,old,new=self.mutation
            image=substitute(image,site,bytes.fromhex(old),bytes.fromhex(new))
        pc=m.get("rip")
        require(pc==0xd13180,"different decrypt entry")
        pos=m.get("rsp")
        dest=m.fixed(m.mem(pos+16,8))
        cipher=m.get("r9")
        rows=[]
        matches=None
        pad_ready=False
        plain=None
        receipt=None
        issued=False
        compared=False
        freed=[]
        while pc!=START and len(rows)<20000:
            if image.load(pc,2,5)==bytes.fromhex("0f05"):
                require(pc==0xdb8e8c and m.get("rax")==44 and
                        tuple(m.get(r) for r in ("rdx","r10","r8","r9"))==(36,0x4000,0,0),
                        "different receipt syscall")
                m.require(m.cpu.getRegisterAst(m.r.edi)==self.stream_descriptor,"wrong receipt stream")
                require(receipt is not None and not issued,"receipt send out of order")
                issued=True
                buf=m.get("rsi")
                m.equal(buf+4,receipt,"receipt differs from computed hash")
                m.equal(buf,[m.a.bv(b,8) for b in (32).to_bytes(4,"big")],"wrong receipt frame")
                rows.append((pc,[],[]))
                m.setreg("rax",36)
                m.setreg("rcx",pc+2)
                m.cpu.symbolizeRegister(m.r.r11)
                pc+=2
                continue
            if pc==0xd16931:
                stack=m.get("rsp")
                tag=m.fixed(m.mem(stack+0x38,8))
                m.equal(tag,[m.mem(cipher+30+i) for i in range(16)],"wrong received authentication tag")
                if self.fixture is not None:
                    m.equal(cipher,[m.a.bv(b,8) for b in self.fixture.wire[4:]],"wrong peer ciphertext")
                    # Instantiate the vector accumulator with the enrolled provider's MAC.
                    m.cpu.setConcreteMemoryAreaValue(stack,self.fixture.tag)
                matches=m.mem(tag,16)==m.mem(stack,16)
            if pc==0xd16af3:
                require(matches is not None,"missing MAC comparison")
                m.require(m.cpu.getRegisterAst(m.r.al)==m.a.ite(matches,m.a.bv(1,8),m.a.bv(0,8)),
                          "compiled authenticator differs from tag equality")
                compared=True
                if self.fixture is None:
                    # Restrict the proved equality predicate to this public authentication outcome.
                    m.setreg("al",int(self.valid))
                else:
                    require(m.get("al")==int(self.valid),"native tag disagrees with hardware provider")
            if pc==0xd17a30 and matches is not None:
                require(self.valid and not pad_ready and m.get("r14")==dest and m.get("rcx")==0,
                        "wrong authenticated ChaCha destination")
                pad=m.get("r12")
                m.equal(dest,[m.mem(cipher+i) for i in range(30)],"wrong input to ChaCha XOR")
                require(any(lo<=pad and pad+30<=hi for lo,hi in writable),"unqualified key stream buffer")
                # The service's authenticated plaintext supplies only the selected record.
                # Relate its encrypted bytes to the same ChaCha stream before any XOR executes.
                if self.fixture is None:
                    plain=[m.a.bv(b,8) for b in (26).to_bytes(4,"big")+bytes([2])]
                    plain.extend(self.request_id)
                    plain.append(m.a.bv(0,8))
                    plain.extend(m.a.variable(m.cpu.newSymbolicVariable(8,f"selected_data_{i}"))
                                 for i in range(16))
                    for i,byte in enumerate(plain):
                        m.assign(pad+i,m.mem(cipher+i)^byte)
                else:
                    plain=[m.a.bv(b,8) for b in self.fixture.opened]
                    m.cpu.setConcreteMemoryAreaValue(pad,self.fixture.pad)
                pad_ready=True
            if pc==0xd16b13:
                require(pad_ready,"missing authenticated ChaCha stream")
                m.equal(dest,plain,"decrypt differs from selected response")
            if pc==0xa803a1:
                require(m.get("rsi")==cipher and m.get("rdx")==46,"receipt hash differs from response ciphertext")
                digest_dest=m.get("rdi")
            if pc==0xa803a7:
                if self.fixture is not None:
                    digest=self.fixture.provider.receipt(self.fixture.wire[4:])
                    m.cpu.setConcreteMemoryAreaValue(digest_dest,digest)
                receipt=[m.mem(digest_dest+i) for i in range(32)]
            if pc==0xa84698:
                freed.append((m.get("rdi"),m.get("rsi")))
            try:
                row,nxt=receipt_row(m,image,pc,readable,writable)
            except ValueError as err:
                raise ValueError(f"{err} at {pc:x}, previous {[hex(row[0]) for row in rows[-12:]]}") from err
            rows.append(row)
            pc=nxt
        require(pc==START,"missing successful response delivery")
        require(compared and issued==self.valid and pad_ready==self.valid,"incomplete response path")
        require(freed==[(DH,64),(HASH,112),(CIPHER,32)],f"different provider cleanup {freed}")
        self.response_stack=m.get("rsp")+32
        if self.valid:
            stack=m.get("rsp")+32
            body=m.fixed(m.mem(stack+0x68,8))
            require(m.fixed(m.mem(stack+0x78))==3 and m.fixed(m.mem(stack+0x79))==0
                    and m.fixed(m.mem(stack+0x80,8))==26,"different authenticated return")
            m.equal(body,plain[4:],"wrong returned 26-byte body")
        else:
            require(m.fixed(m.mem(self.response_stack+0x78))!=3,"rejected frame delivered a response")
        return rows


def replay(image,vdso,service,admit,rseq,valid,concrete,mutation=None):
    fields=OPEN_FIELDS
    peer=None
    if concrete:
        peer=Peer(Provider(image),service,admit,not valid)
        material=peer.send_key+peer.receive_key
        fields+=tuple((i,8,int.from_bytes(material[i:i+8],"little")) for i in range(0,64,8))
    machine=Open(vdso,admit,rseq,peer=peer,valid=valid,mutation=mutation)
    _,_,rows=execute(image,vdso,0,False,continuation=machine,session_fields=fields)
    return rows


def check(client,kernel,service,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"wrong enrolled client")
    vdso=extract(enrolled_elf(kernel))
    paths={}
    for valid in (True,False):
        cases=((True,False,True),(False,True,True),(False,False,False),(True,True,False))
        for admit,rseq,concrete in cases:
            rows=replay(image,vdso,service,admit,rseq,valid,concrete)
            ref=paths.setdefault("authentic" if valid else "rejected",rows)
            require(rows==ref,"different private ciphertext delivery trace")
        expected=(8169,"333192223a1ebd703115590b8e56471978ee366d63f143e1c4f8cf831f0aa53b") if valid else (
            6431,"edf53cd1444e751996199575b750c33e679753dd517aa0d7da4110f637ebbfea")
        digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in ref)).hexdigest()
        require((len(ref),digest)==expected,"different client decrypt-to-delivery schedule")
        print(valid,len(ref),digest,flush=True)
    from check_worker_open_table import validate
    validate(paths)
    if output:
        output.write_text(json.dumps(paths,separators=(",",":"))+"\n")
    for mutation,reason in (
            ((0xd16ad3,"413a460f","413a460e"),"compiled authenticator differs from tag equality"),
            ((0xd17a95,"41300c06","4130c990"),"decrypt differs from selected response"),
            ((0xa8367b,"c744240400000020","c74424040000001f"),"wrong receipt frame")):
        try:
            replay(image,vdso,service,True,False,True,False,mutation)
        except ValueError as err:
            require(str(err)==reason,f"unexpected response control failure {err}")
        else:
            raise ValueError("altered native response accepted")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.service,args.trace)
