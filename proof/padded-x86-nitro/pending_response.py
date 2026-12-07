"""Observe a peer receiving measured response bytes during the native VSOCK body send."""
import argparse
import ast
from contextlib import contextmanager
import ctypes
import hashlib
import json
import mmap
from pathlib import Path
import platform
import re
import socket
import struct
import subprocess
import threading
import time

HERE = Path(__file__).resolve().parent
VSOCK_LOCAL = 1
WINDOW = 4096
WRITER, SYSCALL = 0x1b4e0, 0xa8253


def sha(data):
    return hashlib.sha256(data).hexdigest()


def measured_loader():
    # Load the qualified stdlib-only ELF mapper without importing the separate
    # Noise test suite and its architecture-specific Triton Python extension.
    src = ast.parse((HERE/"native_noise_flights.py").read_bytes())
    mapper, = [node for node in src.body if isinstance(node,ast.FunctionDef) and node.name=="measured_image"]
    module = ast.Module(body=[mapper],type_ignores=[])
    env = dict(contextmanager=contextmanager, ctypes=ctypes, mmap=mmap, struct=struct, re=re)
    exec(compile(module,"native_noise_flights.py","exec"),env)
    return env["measured_image"]


def response():
    data = (HERE/"session/public-frames.bin").read_bytes()
    pin = json.loads((HERE/"session-evidence.json").read_bytes())["archive_sha256"]["public-frames.bin"]
    if sha(data)!=pin:
        raise ValueError("changed public session")
    frames = []
    while data:
        n = int.from_bytes(data[:4],"big")
        if len(data)<4+n or n==0:
            raise ValueError("invalid public frame")
        frames.append(data[:4+n])
        data=data[4+n:]
    if len(frames)!=7 or len(frames[5])!=61474 or frames[6][4:]!=hashlib.sha256(frames[5][4:]).digest():
        raise ValueError("invalid response or receipt")
    return frames[5]


def read_exact(sock,size):
    data = bytearray()
    while len(data)<size:
        part = sock.recv(size-len(data))
        if not part:
            raise ValueError("unexpected peer EOF")
        data.extend(part)
    return bytes(data)


def pending(thread,base,fd,buffer,length):
    until=time.monotonic()+3
    while thread.is_alive() and time.monotonic()<until:
        row=(Path("/proc/self/task")/str(thread.native_id)/"syscall").read_text().split()
        if len(row)==9:
            call,*args,sp,ip=map(lambda word:int(word,0),row)
            if call==44 and args==[fd,buffer,length,0x4000,0,0] and ip==base+SYSCALL+2:
                return {"syscall":call,"image_return_pc":hex(ip-base),"offered_body_offset":0,
                        "offered_body_bytes":length,"flags":args[3]}
        time.sleep(.001)
    raise ValueError("full measured body offer was not pending")


def exercise(base,frame):
    size=len(frame)-4
    body=ctypes.create_string_buffer(frame[4:],size)
    address=ctypes.addressof(body)
    fn=ctypes.CFUNCTYPE(ctypes.c_ubyte,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t,ctypes.c_size_t)(base+WRITER)
    with socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM) as server, socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM) as peer:
        server.settimeout(4)
        server.bind((VSOCK_LOCAL,socket.VMADDR_PORT_ANY))
        server.listen(1)
        # Python's generic getsockopt wrapper on some versions rejects an
        # eight-byte VM socket option. Linux expects an unsigned 64-bit value.
        libc=ctypes.CDLL(None,use_errno=True)
        value=ctypes.c_uint64(WINDOW)
        if libc.setsockopt(peer.fileno(),socket.AF_VSOCK,0,ctypes.byref(value),8)!=0:
            raise OSError(ctypes.get_errno(),"setting VSOCK receive allocation")
        value.value=0
        optlen=ctypes.c_uint(8)
        if (libc.getsockopt(peer.fileno(),socket.AF_VSOCK,0,ctypes.byref(value),ctypes.byref(optlen))
                or optlen.value!=8 or value.value!=WINDOW):
            raise ValueError("different VSOCK receive allocation")
        peer.settimeout(4)
        peer.connect(server.getsockname())
        with server.accept()[0] as writer:
            writer.setblocking(True)
            fd=ctypes.c_int(writer.fileno())
            owner=ctypes.pointer(fd)
            status=[]
            def send():
                status.append(fn(ctypes.byref(owner),address,size,size))
            worker=threading.Thread(target=send)
            worker.start()
            try:
                cuts=[]
                seen=read_exact(peer,4)
                for count in (1,255,768):
                    seen+=read_exact(peer,count)
                    if seen!=frame[:len(seen)]:
                        raise ValueError("different peer response prefix")
                    state=pending(worker,base,fd.value,address,size)
                    cuts.append(dict(peer_frame_bytes=len(seen),peer_prefix_sha256=sha(seen),**state))
                all_bytes=seen+read_exact(peer,len(frame)-len(seen))
                if all_bytes!=frame:
                    raise ValueError("different complete response")
            finally:
                peer.shutdown(socket.SHUT_RDWR)
                worker.join(5)
            if worker.is_alive() or status!=[255]:
                raise ValueError("writer did not report complete success")
    return {"cuts":cuts,"writer_status":status[0],"final_frame_bytes":len(all_bytes),"frame_sha256":sha(all_bytes)}


def validate(run,frame):
    if (run["writer_status"]!=255 or run["final_frame_bytes"]!=len(frame) or
            run["frame_sha256"]!=sha(frame) or len(run["cuts"])!=3):
        raise ValueError("unqualified frame completion")
    for cut,count in zip(run["cuts"],(5,260,1028)):
        if (cut["syscall"],cut["image_return_pc"],cut["offered_body_offset"],
                cut["offered_body_bytes"],cut["flags"])!=(44,hex(SYSCALL+2),0,len(frame)-4,0x4000):
            raise ValueError("different active body offer")
        if cut["peer_frame_bytes"]!=count or cut["peer_prefix_sha256"]!=sha(frame[:count]):
            raise ValueError("different read-ahead prefix")


def check(service):
    raw=service.read_bytes()
    markers=json.loads((HERE/"response-markers-evidence.json").read_bytes())
    transport=json.loads((HERE/"record-transport-evidence.json").read_bytes())
    if sha(raw)!=markers["service_sha256"] or sha(raw)!=transport["service_sha256"]:
        raise ValueError("different measured service")
    if sha((HERE/"native_noise_flights.py").read_bytes())!=transport["inputs_sha256"]["native_noise_flights.py"]:
        raise ValueError("different measured ELF loader")
    relocs=subprocess.check_output(["readelf","-rW",service],text=True)
    frame=response()
    with measured_loader()(raw,relocs,()) as base:
        run=exercise(base,frame)
    validate(run,frame)
    paths=("pending_response.py","session-evidence.json","session/public-frames.bin","response-markers-evidence.json",
           "record-transport-evidence.json","native_noise_flights.py")
    return dict(kernel=platform.release(),machine=platform.machine(),transport="Linux AF_VSOCK CID_LOCAL",
                service_sha256=sha(raw),receive_window=WINDOW,**run,
                inputs_sha256={name:sha((HERE/name).read_bytes()) for name in paths})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
