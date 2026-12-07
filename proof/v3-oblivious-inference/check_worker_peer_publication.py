"""Follow a genuine peer response directly into the enrolled worker's original slot."""
import argparse
from pathlib import Path
from struct import pack
from hashlib import sha256

from check_worker_transport_open import (Open,Peer,Provider,OPEN_FIELDS,DIRECT_CLIENT,Image,require,
                                         execute,extract,enrolled_elf)
from check_checkpoint_spawn_entry import DEADLINE
from check_child_start import native_row
from check_complete_auth_entry import VDSO
from check_worker_response_return import run as materialize
from check_worker_response_publish import expected_fields
from check_recipient_slot_count import substitute


class PeerPublication(Open):
    alter_publication = False

    def extend(self,m,image,readable,writable):
        opened=super().extend(m,image,readable,writable)
        stack=self.response_stack
        body=m.fixed(m.mem(stack+0x68,8))
        capture=m.fixed(m.mem(stack+0x18,8))
        buffers={"receive_scratch":(m.get("r15"),30),"response_wire":(m.fixed(m.mem(stack+8,8)),50),
                 "request_wire":(m.fixed(m.mem(stack+0x48,8)),1085),"send_scratch":(m.get("r12"),1065),
                 "request_record":(m.get("r14"),1061)}
        require(m.fixed(m.mem(capture,8))==DEADLINE and m.fixed(m.mem(capture+0x158))==int(self.admitted),
                "different original response capture")
        slot=m.fixed(m.mem(capture+8,8))
        require(m.fixed(m.mem(slot,4))==0 and m.fixed(m.mem(slot+4))==0 and
                m.fixed(m.mem(slot+8,8))==(1<<64)-1,"different pre-publication record")
        ready=expected_fields(m,body,m.mem(stack+0x79),m.mem(stack+0x80,8),m.mem(capture+0x158),True)
        def release(m,image,pc,name,fd):
            end=m.fixed(m.mem(m.get("rsp"),8))
            rows=[]
            while pc!=end:
                require(len(rows)<2000,"worker cleanup failed to return")
                code=image.load(pc,15,5)
                if code[:2]==b"\x0f\x05":
                    require(name=="close" and m.get("rax")==3,"unexpected cleanup syscall")
                    m.require(m.cpu.getRegisterAst(m.r.edi)==fd,"different closed service descriptor")
                    m.setreg("rax",0);m.setreg("rcx",pc+2);m.cpu.symbolizeRegister(m.r.r11)
                    m.setreg("rip",pc+2)
                    rows.append((pc,[],[]))
                else:
                    rows.append(native_row(m,code,pc,readable,writable))
                pc=m.get("rip")
            return rows
        rows,calls=materialize(m,image,stack,capture,body,buffers,self.stream_descriptor,release)
        if self.alter_publication:
            image=substitute(image,0xa71bc4,bytes.fromhex("4420e5"),bytes.fromhex("4408e5"))
        saved=[m.mem(stack+0x108+i) for i in range(40)]
        pc=m.get("rip")
        tail=[]
        while pc!=0xa7317e:
            require(len(tail)<1000,"worker did not complete publication")
            code=self.vdso[pc-VDSO:pc-VDSO+15] if VDSO<=pc<VDSO+len(self.vdso) else image.load(pc,15,5)
            if pc==VDSO+0xa0d:
                require(code[:2]==bytes.fromhex("0f31"),"different clock source")
                m.setreg("rax",101);m.setreg("rdx",0);m.setreg("rip",pc+2)
                tail.append((pc,[],[]))
            else:
                tail.append(native_row(m,code,pc,readable,writable))
            if pc==0xa71bbd:
                require(m.get("rax")<DEADLINE,"worker missed cutoff")
            pc=m.get("rip")
        m.equal(slot+8,saved,"different published peer response")
        m.require(m.mem(slot+48)==ready,"different peer publication result")
        require(m.get("rax")==0 and m.fixed(m.mem(slot,4))==0,"publication did not release lock")
        return opened,rows,tail,m.fixed(m.mem(slot+48))


def check(client,kernel,service):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    reference=None
    for admit,alter in ((True,False),(False,False),(False,True)):
        peer=Peer(Provider(image),service,admit,False)
        material=peer.send_key+peer.receive_key
        fields=OPEN_FIELDS+tuple((i,8,int.from_bytes(material[i:i+8],"little")) for i in range(0,64,8))
        worker=PeerPublication(vdso,admit,False,peer=peer)
        worker.alter_publication=alter
        try:
            _,_,(opened,rows,tail,bit)=execute(image,vdso,0,False,continuation=worker,session_fields=fields)
        except ValueError as err:
            if alter and str(err)=="different peer publication result":
                continue
            raise
        require(not alter,"altered publication accepted")
        require(bit==int(admit),"different peer fixture decision")
        for stage,trace,size,digest in (
            ("response cleanup",rows,6935,"2a34df36cc29c3d84016b0227e1904f41ee044a890c6e1fce34ad68e9b7afb7f"),
            ("publication",tail,253,"e1a691ab28812422252d22bae5a9661630bd9b2800452dae6dc07429f68cc403"),
        ):
            actual=sha256(b"".join(pack("<Q",pc) for pc,_,_ in trace)).hexdigest()
            require((len(trace),actual)==(size,digest),f"different {stage} trace {actual}")
        if reference is None:
            reference=(opened,rows,tail)
        require((opened,rows,tail)==reference,"different fixture instruction or data addresses")
        print(admit,len(opened),len(rows),len(tail),bit,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("client","kernel","service"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    check(args.client,args.kernel,args.service)
