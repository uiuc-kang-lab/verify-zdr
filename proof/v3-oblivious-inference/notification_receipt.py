"""Replay the enrolled origin's credentialed receiver with actual Linux datagram returns."""
import argparse
import ctypes as C
from dataclasses import dataclass, replace
from hashlib import sha256
import os
from pathlib import Path
import socket
import struct
from tempfile import TemporaryDirectory

from check_dispatcher_parent_table import render_schedule
from check_child_start import native_row
from check_recipient_completion_order import SERVICE_BOUND, Routine, check_body, output, require
from check_recipient_slot_count import Image, Machine, substitute

ACQUIRE, RECEIVE, CALL, FIRST_WAIT = 0x1a3460, 0x1a2fc0, 0x1a312b, 0x1a457b
STACK = 0x52010000
CLOCK, TIMEOUT, RECV, UID = 0x60000000, 0x48d330, 0x60000100, 0x60000200
RELEASE = 210_100_000_000
GOT = {0x538670:(CLOCK,"clock_gettime"),0x538690:(RECV,"recvmsg"),0x538698:(UID,"geteuid")}


class IOV(C.Structure):
    _fields_=[("base",C.c_void_p),("length",C.c_size_t)]


class Header(C.Structure):
    _fields_=[("name",C.c_void_p),("namelen",C.c_uint),("iov",C.POINTER(IOV)),("count",C.c_size_t),
              ("control",C.c_void_p),("space",C.c_size_t),("flags",C.c_int)]


@dataclass(frozen=True)
class Grant:
    fd:int
    pid:int
    count:int
    data:int
    control:bytes
    flags:int


def linux_grant(bit):
    """Only one child has the sending socket; parent performs one non-peeking read."""
    with TemporaryDirectory() as directory, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as rx:
        path=str(Path(directory)/"notice")
        rx.bind(path)
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_RCVTIMEO,struct.pack("ll",2,0))
        pid=os.fork()
        if pid==0:
            try:
                rx.close()
                with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as tx:
                    tx.connect(path)
                    n=tx.send(bytes([bit]),socket.MSG_DONTWAIT|socket.MSG_NOSIGNAL)
                os._exit(0 if n==1 else 1)
            except BaseException:
                os._exit(2)
        try:
            byte=C.c_ubyte(255)
            control=(C.c_ubyte*64)()
            iov=IOV(C.addressof(byte),1)
            msg=Header(None,0,C.pointer(iov),1,C.addressof(control),64,0)
            require(C.sizeof(msg)==56 and C.sizeof(iov)==16,"different native recvmsg ABI")
            n=C.CDLL(None,use_errno=True).recvmsg(rx.fileno(),C.byref(msg),0)
        finally:
            _,status=os.waitpid(pid,0)
        require(os.waitstatus_to_exitcode(status)==0 and n==1 and msg.space==32 and msg.flags==0,
                "kernel did not deliver a full credentialed datagram")
        grant=Grant(rx.fileno(),pid,n,byte.value,bytes(control[:msg.space]),msg.flags)
        require(struct.unpack_from("<QIIiII",grant.control)==(28,1,2,pid,os.geteuid(),os.getegid())
                and grant.data==bit,"different kernel credential or byte")
        return grant


def replay(image,g,selector,stamp=RELEASE):
    m=Machine(b"")
    for addr,(target,_) in GOT.items():
        m.put(addr,8,target)
    m.put(0x538688,8,TIMEOUT)
    m.setreg("rsp",STACK)
    m.setreg("r13",g.pid)
    m.setreg("r12",255_000_000_000)
    m.setreg("r15",selector)
    m.put(STACK+0x34,4,g.fd)
    m.put(STACK+0x20,8,0)
    writable=[(STACK-1024,STACK+1024)]
    readable=writable+[(0x538670,0x5386a0)]
    def get(addr,n):
        return m.fixed(m.mem(addr,n))
    trace=[]
    pc=0x1a4511
    while pc not in (FIRST_WAIT,0x1a3226,0x1a45a7):
        require(len(trace)<220,"different receiver exit")
        if pc in (CLOCK,TIMEOUT,RECV,UID,0x1a3280):
            time_result=None
            if pc==CLOCK:
                require(m.get("rdi")==1,"wrong timeout clock")
                m.put(m.get("rsi"),8,200)
                m.put(m.get("rsi")+8,8,0)
                result=0
            elif pc==TIMEOUT:
                require((get(m.get("rdi"),4),m.get("rsi"),m.get("rdx"))==(g.fd,55,0),
                        "incorrect relative receive timeout")
                result=0
            elif pc==RECV:
                msg=m.get("rsi")
                vec=get(msg+16,8)
                buf=get(vec,8)
                ctl=get(msg+32,8)
                require((m.get("rdi"),m.get("rdx"),get(msg,8),get(msg+8,4),get(msg+24,8),
                         get(vec+8,8),get(msg+40,8),get(msg+48,4))==(g.fd,0,0,0,1,1,64,0)
                        and get(buf,1)==255 and all(get(ctl+i,8)==0 for i in range(0,64,8)),
                        "different enrolled receive request")
                require(len(g.control)<=64,"control exceeds supplied buffer")
                m.put(buf,1,g.data)
                m.cpu.setConcreteMemoryAreaValue(ctl,g.control)
                m.put(msg+40,8,len(g.control))
                m.put(msg+48,4,g.flags)
                result=g.count
            elif pc==UID:
                result=os.geteuid()
            else:
                time_result=stamp
                result=0
            sp=m.get("rsp")
            pc=get(sp,8)
            m.setreg("rsp",sp+8)
            # SysV callers can rely on the result and callee-saved state. The
            # observed helper returns leave the other volatile registers open.
            for name in ("rcx","rdx","rsi","rdi","r8","r9","r10","r11",
                         "cf","pf","af","zf","sf","of",*(f"zmm{i}" for i in range(32))):
                m.cpu.symbolizeRegister(getattr(m.r,name))
            m.setreg("rax",result)
            if time_result is not None:
                m.setreg("rdx",time_result)
            continue
        trace.append(native_row(m,image.load(pc,15,5),pc,readable,writable))
        pc=m.get("rip")
    if pc==FIRST_WAIT:
        require(get(STACK+0x2d0,1)==0 and get(STACK+0x2d1,1)==g.data and m.get("rbp")==g.data
                and m.get("r13")==stamp and m.get("rsp")==STACK,"different qualified origin result")
    return pc,trace


def check(path,export=None):
    image=Image(path)
    require(sha256(image.data).hexdigest()==SERVICE_BOUND,"different enrolled service-bound origin")
    check_body(path,SERVICE_BOUND)
    reloc=output("readelf","-Wr",path)
    for slot,(_,symbol) in GOT.items():
        require(any(row.startswith(f"{slot:016x} ") and "R_X86_64_GLOB_DAT" in row and
                    f" {symbol}@GLIBC_" in row for row in reloc.splitlines()),"different origin external")
    require(image.relative.get(0x538688)==TIMEOUT,"different timeout relocation")
    caller=Routine(path,ACQUIRE,image.sizes[ACQUIRE])
    # Relay::finish is the last mandatory success operation of acquire.
    finish=[pc for pc,(op,args) in caller.code.items() if op=="call" and "Relay" in args and "finish" in args]
    require(len(finish)==1 and caller.reaches(ACQUIRE,finish[0]) and
            all(not caller.reaches(ACQUIRE,finish[0],gate) for gate in (0x1a4524,FIRST_WAIT)),
            "acquisition success bypasses the checked notification")
    reference=None
    for bit in (0,1):
        g=linux_grant(bit)
        end,trace=replay(image,g,1-bit)
        require(end==FIRST_WAIT and (reference is None or reference==trace),"unequal success trace")
        reference=trace
        for bad in (replace(g,count=0),replace(g,data=2),replace(g,flags=8),replace(g,flags=32),
                    replace(g,pid=g.pid+1),replace(g,control=g.control[:8]),
                    replace(g,control=g.control+bytes(16)),replace(g,control=bytes(8)+g.control[8:]),
                    replace(g,control=g.control[:20]+struct.pack("<I",os.geteuid()^1)+g.control[24:])):
            require(replay(image,bad,1-bit)[0]==0x1a3226,"unqualified packet accepted")
        require(replay(image,g,bit)[0]==0x1a45a7 and replay(image,g,1-bit,RELEASE-1)[0]==0x1a45a7,
                "acquisition accepted the wrong selector or early sample")
        altered=substitute(image,0x1a31a8,bytes.fromhex("f644245028"),bytes.fromhex("f644245020"))
        require(replay(altered,replace(g,flags=8),1-bit)[0]==FIRST_WAIT,"truncation mutation control failed")
    pcs=[pc for pc,_,_ in reference]
    landmarks={pc:pcs.index(pc)+1 for pc in (CALL,0x1a3131,0x1a304a,0x1a4548,0x1a4579)}
    table=render_schedule(pcs,"notification_receipt.py").splitlines()[:-1]
    table+=["pub proof fn landmarks()", "    ensures "+", ".join(f"pcs()[{n-1}]==0x{pc:x}" for pc,n in landmarks.items())+",", "{ length(); }","}"]
    text="\n".join(table)+"\n"
    if export:
        export.write_text(text)
    require(text==Path(__file__).with_name("notification_receipt_table.rs").read_text(),"different enrolled notice-receive table")
    print(landmarks)
    print(f"{len(pcs)} enrolled caller instructions; recvmsg call {pcs.index(CALL)+1}; "
          f"next caller instruction {pcs.index(CALL)+2}; two kernel deliveries and rejection controls passed")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin",type=Path)
    cli.add_argument("--export-table",type=Path)
    args=cli.parse_args()
    check(args.origin,args.export_table)
