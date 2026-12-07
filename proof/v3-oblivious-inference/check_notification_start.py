"""Dispatcher-first startup on the second successful clone through affinity and timer wait."""
import argparse
import ctypes
import subprocess
import tempfile
from hashlib import sha256
import json
from pathlib import Path

from check_child_start import native_row, run_startup
from check_complete_auth_entry import execute, enrolled_elf, extract
from check_dispatcher_birth import Birth
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_recipient_slot_count import Machine, substitute
from check_notification_start_table import validate

CALLBACK=0xa73f00
AFFINITY=0xa83f40
DISPATCH=0xa7eea0
WAIT=0xa838b0


# The pinned affinity mask population-count implementation uses legacy SSE2
# PSADBW on register operands. This Triton build does not implement it.
SAD={0xa84133:3,0xa8416f:5,0xa841b7:4,0xa841f7:3,
     0xa84243:6,0xa8427f:5,0xa842d5:8,0xa8431b:0}


def sad_row(m,code,pc):
    dst=SAD[pc]
    expected=bytes((0x66,0x45 if dst>=8 else 0x41,0x0f,0xf6,0xc2+8*(dst%8)))
    require(code[:5]==expected,"different PSADBW register operands")
    left=m.get(f"xmm{dst}").to_bytes(16,"little")
    right=m.get("xmm10").to_bytes(16,"little")
    lanes=[sum(abs(left[i]-right[i]) for i in range(j,j+8)) for j in (0,8)]
    reg=m.cpu.getParentRegister(getattr(m.r,f"xmm{dst}"))
    high=m.a.extract(reg.getBitSize()-1,128,m.cpu.getRegisterAst(reg))
    low=m.a.bv(lanes[0]+(lanes[1]<<64),128)
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(m.a.concat([high,low])),reg)
    m.setreg("rip",pc+5)
    return (pc,[],[])


def check_sad(image):
    # Compare every modeled instruction encoding with real SSE2 on fixed
    # public operands, including both nonzero lanes and maximal differences.
    assembly=[".text"]
    for pc,dst in SAD.items():
        assembly.extend([f".globl op_{pc:x}",f"op_{pc:x}:",f"movdqu (%rdi),%xmm{dst}",
                         "movdqu (%rsi),%xmm10",".byte "+",".join(str(x) for x in image.load(pc,5,5)),
                         f"movdqu %xmm{dst},(%rdx)","ret"])
    assembly.append('.section .note.GNU-stack,"",@progbits')
    with tempfile.TemporaryDirectory() as tmp:
        library=Path(tmp)/"sad.so"
        subprocess.run(["cc","-x","assembler","-nostdlib","-shared","-o",str(library),"-"],
                       input=("\n".join(assembly)+"\n").encode(),check=True)
        native=ctypes.CDLL(str(library))
        m=Machine(b"")
        pairs=[(bytes(16),bytes([255]*8+[1]*8)),
               (bytes(255-i*13 for i in range(16)),bytes(i*9 for i in range(16)))]
        for pc,dst in SAD.items():
            execute_sad=getattr(native,f"op_{pc:x}")
            execute_sad.argtypes=[ctypes.c_void_p]*3
            execute_sad.restype=None
            parent=m.cpu.getParentRegister(getattr(m.r,f"xmm{dst}"))
            for left,right in pairs:
                expected=ctypes.create_string_buffer(16)
                execute_sad(left,right,expected)
                upper=0x123456789abcdef << 128
                m.setreg(parent.getName(),upper+int.from_bytes(left,"little"))
                m.setreg("xmm10",int.from_bytes(right,"little"))
                sad_row(m,image.load(pc,5,5),pc)
                require(m.get(parent.getName())==upper+int.from_bytes(expected.raw,"little"),
                        "PSADBW differs from native SSE2")


class Notification(Birth):
    def __init__(self,vdso,admit,rseq,returned_mask=2,altered=None):
        super().__init__(vdso,admit,rseq,True)
        self.returned_mask=returned_mask
        self.altered=altered

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        if self.altered:
            pc,old,new=self.altered
            image=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        tls=m.get("fs")
        worker=m.fixed(m.mem(tls+0x640,8))
        capture=m.fixed(m.mem(worker+8,8))
        dispatch=m.fixed(m.mem(capture+32,8))
        observer=m.fixed(m.mem(capture+40,8))
        self.dispatch_args=(dispatch,observer)
        require(m.fixed(m.mem(0xeb8c58))==0 and m.fixed(m.mem(0xeb40c0,4))==3,
                "different notification startup state")
        rows,events=run_startup(m,image,readable,writable,self.rseq,31339,CALLBACK,True)
        return self.await_timer(m,image,readable,writable,rows,events,tls,capture,dispatch,observer)

    def await_timer(self,m,image,readable,writable,rows,events,tls,capture,dispatch,observer):
        require(m.get("rdi")==capture,"different notification capture")
        boundaries={"callback":len(rows)}
        pc=CALLBACK
        while len(rows)<10000:
            if pc==AFFINITY:
                require(m.get("rdi")==1,"different selected notification CPU")
                boundaries["affinity"]=len(rows)
            if pc==DISPATCH:
                require((m.get("rdi"),m.get("rsi"),m.get("rdx"))==(dispatch,6,observer),
                        "different public dispatch arguments")
                boundaries["dispatch"]=len(rows)
            if pc==0xa84352:
                raise ValueError("readback has multiple CPUs" if rows[-1][0]==0xa8433d
                                 else "notification CPU absent from readback")
            if pc==WAIT:
                require(m.fixed(m.mem(m.get("rdi"),4))==6,"different armed timer")
                boundaries["timerwait"]=len(rows)
            code=image.load(pc,15,5)
            if code[:2]==b"\x0f\x05":
                nr=m.get("rax")
                a,b,c=[m.get(reg) for reg in ("rdi","rsi","rdx")]
                if nr==203:
                    require((a,b)==(0,128) and any(lo<=c and c+b<=hi for lo,hi in readable)
                            and m.fixed(m.mem(c,8))==2,"different notification CPU set")
                    for i in range(8,128,8):
                        require(m.fixed(m.mem(c+i,8))==0,"different notification CPU set")
                    if self.rseq:
                        m.put(tls-256,4,1)
                        m.put(tls-252,4,1)
                    result=0
                elif nr==204:
                    require((a,b)==(0,128) and events[-1]==203 and any(lo<=c and c+b<=hi for lo,hi in writable),
                            "different affinity readback")
                    m.put(c,8,self.returned_mask)
                    result=8
                elif nr==0:
                    require((a,c)==(6,8) and events[-1]==204 and "timerwait" in boundaries and
                            any(lo<=b and b+c<=hi for lo,hi in writable),
                            "different armed notification timer read")
                    rows.append((pc,[],[]))
                    return rows,events+[nr],boundaries
                else:
                    raise ValueError(f"unexpected dispatcher syscall {nr} at {pc:x}")
                events.append(nr)
                rows.append((pc,[],[]))
                m.setreg("rax",result)
                m.setreg("rcx",pc+2)
                m.cpu.symbolizeRegister(m.r.r11)
                pc+=2
                continue
            rows.append(sad_row(m,code,pc) if pc in SAD else native_row(m,code,pc,readable,writable))
            pc=m.get("rip")
        raise ValueError("notification timer not reached")


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    check_sad(image)
    vdso=extract(enrolled_elf(kernel))
    result={}
    for rseq in (False,True):
        ref=None
        for admit in (False,True):
            _,_,out=execute(image,vdso,0,False,continuation=Notification(vdso,admit,rseq))
            require(ref is None or out==ref,"private notification startup trace")
            ref=out
        rows,events,bounds=ref
        require(events==([334] if rseq else [])+[273,14,186,157,9,11,10,203,204,0],
                "different dispatcher syscalls")
        require(len(rows)==3262+29*int(rseq) and bounds=={
            k:n+29*int(rseq) for k,n in (("callback",2429),("affinity",2919),("dispatch",3180),("timerwait",3189))},
            "different dispatcher instruction boundaries")
        result["registered" if rseq else "disabled"]=rows
        print(rseq,len(rows),events,bounds,flush=True)
    for mask,altered,expected in (
            (3,None,"readback has multiple CPUs"),
            (1,None,"notification CPU absent from readback"),
            (2,(0xdb8c63,"bf0f000000","bf0e000000"),"different thread naming operation"),
            (2,(0xa83f97,"41be01000000","41be02000000"),"different notification CPU set")):
        try:
            execute(image,vdso,0,False,continuation=Notification(vdso,True,True,mask,altered))
        except ValueError as err:
            require(str(err)==expected,f"unexpected dispatcher control result: {err}")
        else:
            raise ValueError("altered notification startup accepted")
    validate(result)
    if output:
        output.write_text(json.dumps(result,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
