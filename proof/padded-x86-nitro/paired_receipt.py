"""Run two measured receipt readers on addressed native Linux VSOCK streams."""
import argparse
from contextlib import ExitStack
import ctypes
import hashlib
import json
from pathlib import Path
import platform
import select
import socket
import subprocess
import sys
import time

from pending_response import HERE, SYSCALL, VSOCK_LOCAL, WRITER, measured_loader, read_exact, sha

CONFIRM=0x1b5e0
ARCHIVES=(("packet-session","packet-session-evidence.json"),
          ("receipt-cut-session","receipt-cut-evidence.json"))


def archived(index):
    name,receipt=ARCHIVES[index]
    path=HERE/name/"public-frames.bin"
    record=json.loads((HERE/receipt).read_bytes())["session"]
    raw=path.read_bytes()
    if sha(raw)!=record["archive_sha256"][path.name]:
        raise ValueError("different archived frames")
    frames=[]
    while raw:
        n=int.from_bytes(raw[:4],"big")
        if not 0<n<=len(raw)-4:
            raise ValueError("invalid frame length")
        frames.append(raw[:4+n])
        raw=raw[4+n:]
    if len(frames)!=7 or frames[6]!=bytes.fromhex("00000020")+hashlib.sha256(frames[5][4:]).digest():
        raise ValueError("different archived receipt")
    return frames[5],frames[6]


def child(service,index,fd):
    raw=service.read_bytes()
    pin=json.loads((HERE/"kernel-receipt-return-evidence.json").read_bytes())
    if sha(raw)!=pin["service_sha256"]:
        raise ValueError("different measured service")
    frame,_=archived(index)
    relocs=subprocess.check_output(["readelf","-rW",service],text=True)
    with socket.socket(fileno=fd) as connection,measured_loader()(raw,relocs,()) as base:
        connection.setblocking(True)
        holder=ctypes.c_int(fd)
        owner=ctypes.pointer(holder)
        ptr=ctypes.c_void_p
        size=ctypes.c_size_t
        write=ctypes.CFUNCTYPE(ctypes.c_ubyte,ptr,ptr,size,size)(base+WRITER)
        confirm=ctypes.CFUNCTYPE(ctypes.c_ubyte,ptr,ptr,size)(base+CONFIRM)
        body=ctypes.create_string_buffer(frame,len(frame))
        print(base,flush=True)
        if write(ctypes.byref(owner),ctypes.addressof(body)+4,len(frame)-4,len(frame)-4)!=255:
            raise ValueError("incomplete response")
        status=confirm(ctypes.byref(owner),body,len(frame))
    print(status,flush=True)


def stopped(proc,fd,base,demand,buffer=None):
    until=time.monotonic()+8
    while time.monotonic()<until and proc.poll() is None:
        row=(Path("/proc")/str(proc.pid)/"syscall").read_text().split()
        if len(row)==9:
            nr,*args,_,pc=(int(x,0) for x in row)
            if (nr,pc,args[0],args[2:])==(45,base+SYSCALL+2,fd,[demand,0,0,0]):
                if buffer is None or buffer==args[1]:
                    return args[1]
        time.sleep(.001)
    raise ValueError("missing addressed blocked recvfrom")


def cleanup(proc):
    if proc.poll() is None:
        proc.kill()
    proc.wait()
    proc.stdout.close()


def line(proc):
    if not select.select([proc.stdout],[],[],8)[0]:
        raise ValueError("worker observation timed out")
    return int(proc.stdout.readline())


def exercise(service,order,policy):
    frames=[archived(i) for i in order]
    peers=[]
    children=[]
    fds=[]
    bases=[]
    addresses=[]
    probes=[]
    events=[]
    states=["Pending","Pending"]
    cuts=[]
    def cut():
        cuts.append(list(states))
    with ExitStack() as stack:
        for index in order:
            listener=stack.enter_context(socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM))
            listener.settimeout(8)
            listener.bind((VSOCK_LOCAL,socket.VMADDR_PORT_ANY))
            listener.listen(1)
            peer=stack.enter_context(socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM))
            peer.settimeout(8)
            peer.connect(listener.getsockname())
            with listener.accept()[0] as conn:
                fd=conn.fileno()
                proc=subprocess.Popen([sys.executable,"-B",str(Path(__file__).resolve()),
                                       str(service),"--worker",str(index),str(fd)],
                                      pass_fds=(fd,),stdout=subprocess.PIPE)
                stack.callback(cleanup,proc)
                bases.append(line(proc))
            peers.append(peer)
            children.append(proc)
            fds.append(fd)

        # Only these stream observations select the next endpoint. The process
        # probes qualify each cut without supplying the host's branch predicate.
        received=[]
        for i,peer in enumerate(peers):
            response=read_exact(peer,len(frames[i][0]))
            if response!=frames[i][0]:
                raise ValueError("received another worker's response")
            received.append(hashlib.sha256(response[4:]).digest())
            events.append(["response",i,sha(response)])
        for i,peer in enumerate(peers):
            peer.sendall(frames[i][1][:4])
            events.append(["send_header",i])
            addresses.append(stopped(children[i],fds[i],bases[i],32))
            probes.append([i,32,0])
            peer.sendall(received[i][:31])
            events.append(["send_digest_prefix",i,31])
        def pending(i):
            stopped(children[i],fds[i],bases[i],1,addresses[i]+31)
            probes.append([i,1,31])
        pending(0)
        pending(1)
        cut()
        lead=int(received[1][-1]<received[0][-1])
        other=1-lead
        def finish(i,byte):
            if byte is None:
                peers[i].shutdown(socket.SHUT_WR)
                events.append(["shutdown",i])
            else:
                peers[i].sendall(bytes([byte]))
                events.append(["last_byte",i,byte])
            # This peer EOF follows the harness closing the socket after the
            # measured confirmation call returns, regardless of its Boolean.
            if peers[i].recv(1)!=b"":
                raise ValueError("unexpected trailing response")
            events.append(["peer_eof",i])
            status=line(children[i])
            if children[i].wait(timeout=8) or status!=int(byte==received[i][-1]):
                raise ValueError("incorrect addressed confirmation")
            states[i]="Confirmed" if status else "Refused"
        finish(lead,received[lead][-1])
        pending(other)
        cut()
        last={"honest":received[other][-1],"crossed":received[lead][-1],"shutdown":None}[policy]
        finish(other,last)
        cut()
    return dict(order=list(order),policy=policy,first=lead,public_events=events,local_cuts=cuts,recvfrom_probes=probes)


def check(service):
    if platform.machine()!="x86_64":
        raise ValueError("requires native x86_64")
    pins=json.loads((HERE/"pending-response-evidence.json").read_bytes())
    for name in ("native_noise_flights.py","pending_response.py"):
        if sha((HERE/name).read_bytes())!=pins["inputs_sha256"][name]:
            raise ValueError("different measured loader")
    if archived(0)[1][-1]==archived(1)[1][-1]:
        raise ValueError("identical final octets in qualification inputs")
    runs=[exercise(service,order,policy) for order in ((0,1),(1,0))
          for policy in ("honest","crossed","shutdown")]
    if {run["first"] for run in runs}!={0,1}:
        raise ValueError("public selection did not cover both addresses")
    sources=[Path(__file__).resolve(),HERE/"kernel-receipt-return-evidence.json",HERE/"pending-response-evidence.json",
             HERE/"native_noise_flights.py",HERE/"pending_response.py"]
    for name,receipt in ARCHIVES:
        sources.extend([HERE/receipt,HERE/name/"public-frames.bin"])
    return dict(kernel=platform.release(),machine=platform.machine(),service_sha256=sha(service.read_bytes()),
                transport="Linux AF_VSOCK CID_LOCAL",syscall=45,syscall_return_pc=hex(SYSCALL+2),runs=runs,
                inputs_sha256={str(p.relative_to(HERE)):sha(p.read_bytes()) for p in sources})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("--worker",type=int,nargs=2,metavar=("ARCHIVE","FD"))
    opt=parser.parse_args()
    if opt.worker is None:
        print(json.dumps(check(opt.service.resolve()),indent=2,sort_keys=True))
    else:
        child(opt.service,*opt.worker)
