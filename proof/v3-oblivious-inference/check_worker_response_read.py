"""Follow a full service send through request cleanup, receipt and authenticated open entry."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_worker_transport_table import validate
from check_worker_request_write import (RequestWrite,FIELDS,DIRECT_CLIENT,Image,execute,enrolled_elf,extract,
                                        retired_row,require,CIPHER,substitute)

class ResponseRead(RequestWrite):
    def extend(self,m,image,readable,writable):
        before=super().extend(m,image,readable,writable)
        pc=m.get("rip")
        require(pc==0xdb8e8c and m.get("rax")==44,"missing first service send")
        descriptor=m.cpu.getRegisterAst(m.r.edi)
        m.setreg("rax",1085)
        m.setreg("rcx",pc+2)
        m.cpu.symbolizeRegister(m.r.r11)
        pc+=2
        rows=[]
        received=None
        while len(rows)<12000:
            code=image.load(pc,15,5)
            if pc==0xd13180:
                require(received is not None and (m.get("rsi"),m.get("rdx"),m.get("r8"),m.get("r9"))==
                        (CIPHER,0,0,received+4),"wrong incoming cipher arguments")
                sp=m.get("rsp")
                require((m.fixed(m.mem(sp+8,8)),m.fixed(m.mem(sp+24,8)))==(46,30),
                        "wrong receive ciphertext or plaintext extent")
                m.equal(CIPHER,self.receive_key,"wrong session receive key")
                return before,rows
            if code[:2]==b"\x0f\x05":
                require(received is None and m.get("rax")==45 and pc==0xdb8e8c,
                        "different response syscall")
                m.require(m.cpu.getRegisterAst(m.r.edi)==descriptor,"wrong response stream")
                require(tuple(m.get(r) for r in ("rdx","r10","r8","r9"))==(50,0,0,0),
                        "wrong response receive arguments")
                received=m.get("rsi")
                require(any(lo<=received and received+50<=hi for lo,hi in writable),
                        "inaccessible response receive buffer")
                if self.fixture is None:
                    m.cpu.setConcreteMemoryAreaValue(received,(46).to_bytes(4,"big"))
                    for i in range(4,50):
                        m.arbitrary(received+i)
                else:
                    frame=self.fixture.respond(self.request_wire)
                    require(len(frame)==50,"different service response extent")
                    m.cpu.setConcreteMemoryAreaValue(received,frame)
                rows.append((pc,[],[]))
                m.setreg("rax",50)
                m.setreg("rcx",pc+2)
                m.cpu.symbolizeRegister(m.r.r11)
                pc+=2
            else:
                row,pc=retired_row(m,image,pc,readable,writable)
                rows.append(row)
        raise ValueError("response provider not reached")


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"wrong enrolled client")
    vdso=extract(enrolled_elf(kernel))
    reference=None
    for rseq in (False,True):
        for admit in (False,True):
            _,_,(before,rows)=execute(image,vdso,0,False,continuation=ResponseRead(vdso,admit,rseq),
                                      session_fields=FIELDS)
            require(reference is None or rows==reference,"different private response receive trace")
            reference=rows
    digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in rows)).hexdigest()
    require(len(rows)==1278 and digest=="a196c59f84fae04007249515a1dd5a60c7fedec99b1d281e35c7e5bcff40b610"
            and [i for i,row in enumerate(rows,1) if row[0]==0xdb8e8c]==[989],
            "different response receive schedule")
    validate(before,reference)
    encoded=json.dumps(reference,separators=(",",":"))+"\n"
    require(sha256(encoded.encode()).hexdigest()=="86d1a24c411c4caa6146ea8a028307584033bf11439b0d48552ac7dd904924c8","different response receive memory schedule")
    changed=substitute(image,0xa7e54e,bytes.fromhex("31d2"),bytes.fromhex("b201"))
    try:
        execute(changed,vdso,0,False,continuation=ResponseRead(vdso,True,False),session_fields=FIELDS)
    except ValueError as err:
        require(str(err)=="wrong incoming cipher arguments",f"unexpected response nonce mutation failure {err}")
    else:
        raise ValueError("changed response nonce passed")
    if output:
        output.write_text(encoded)
    print(len(rows),digest)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
