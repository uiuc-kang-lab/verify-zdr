"""Join enrolled dispatcher and origin receiver across a fresh Linux credentialed queue."""
import argparse
from contextlib import contextmanager
import ctypes as C
from dataclasses import replace
from hashlib import sha256
import os
from pathlib import Path
import select
import signal
import socket
import struct
from tempfile import TemporaryDirectory
import time
import traceback

from check_peer_publication_cutoff import (Cutoff, Peer, Provider, OPEN_FIELDS, DIRECT_CLIENT,
                                           Image, require, execute, extract, enrolled_elf)
from check_checkpoint_spawn_entry import PATH
from notification_receipt import ACQUIRE, SERVICE_BOUND, RECEIVE, FIRST_WAIT, Grant, Routine, replay, output
from native_noise_flights import measured_image


def custody(origin):
    image = Image(origin)
    caller = Routine(origin,ACQUIRE,image.sizes[ACQUIRE])
    call = 0x1a4524
    # The successful bind result is the fd passed to SO_PASSCRED, saved at
    # rsp+0x34 and passed by reference. Process::new returns a Child whose
    # pid field (+8) is the very field supplied to pidfd_open.
    points = {
        0x1a3763:("call","1a6790"), 0x1a377f:("mov","0x20c(%rsp),%ebp"),
        0x1a3786:("movl","$0x1,0x2d0(%rsp)"), 0x1a3799:("mov","%ebp,%edi"),
        0x1a379b:("mov","$0x1,%esi"), 0x1a37a0:("mov","$0x10,%edx"),
        0x1a37ab:("call","*"), 0x1a37e4:("mov","%ebp,0x34(%rsp)"),
        0x1a4459:("lea","0x1460(%rsp),%rdi"), 0x1a4469:("call","1a23a0"),
        0x1a44b1:("mov","0x1468(%rsp),%r13"), 0x1a4519:("lea","0x34(%rsp),%rsi"),
        0x1a451e:("mov","%r13d,%edx"), call:("call","1a2fc0"),
    }
    require(caller.reaches(ACQUIRE,call),"unreachable receiver")
    for pc,(op,args) in points.items():
        caller.instruction(pc-ACQUIRE,op,args)
        require(not caller.reaches(ACQUIRE,call,pc),"receiver bypasses endpoint custody")
    require("5386b8" in caller.code[0x1a37ab][1], "different setsockopt slot")
    # Process::new contains an indirect tail jump on error; check the contiguous
    # ordinary pidfd_open wrapper and its two Child copies directly.
    for pc,hexbytes in (
        (0x1a23a5,"4889f34989fe8b7608bfb201000031d231c0ff1533623900"),
        (0x1a23cb,"0f10030f104b0c410f114e0c410f11064189461c5b"),
    ):
        code = bytes.fromhex(hexbytes)
        require(image.load(pc,len(code),5) == code, "different Child/PID layout")
    return image


@contextmanager
def receiver(origin):
    raw = origin.read_bytes()
    require(sha256(raw).hexdigest() == SERVICE_BOUND, "different service-bound origin")
    reloc = output("readelf", "-Wr", origin)
    relative = "\n".join(s for s in reloc.splitlines() if "R_X86_64_RELATIVE " in s)
    externals = {0x538670:"clock_gettime", 0x538690:"recvmsg", 0x538698:"geteuid",
                 0x5386b8:"setsockopt", 0x538540:"__errno_location"}
    libc = C.CDLL(None)
    with measured_image(raw, relative, ()) as base:
        for slot,symbol in externals.items():
            require(any(row.startswith(f"{slot:016x} ") and "R_X86_64_GLOB_DAT" in row and
                        f" {symbol}@GLIBC_" in row for row in reloc.splitlines()), "different receiver import")
            C.c_void_p.from_address(base+slot).value = C.cast(getattr(libc,symbol), C.c_void_p).value
        native = C.CFUNCTYPE(None, C.c_void_p, C.POINTER(C.c_int), C.c_uint, C.c_int64)(base+RECEIVE)
        def read(fd, pid):
            result = (C.c_ubyte*16)()
            native(result, C.byref(C.c_int(fd)), pid, time.monotonic_ns()+2_000_000_000)
            require(result[0] == 0 and result[1] <= 1, "native receiver rejected queued delivery")
            return result[1]
        yield read


class Connected(Cutoff):
    def notice_socket(self, nr, args):
        if nr == 41:
            require(self.tx is None and args == (1,0x80002,0), "second or different socket")
            self.tx = socket.socket(*args)
            self.inode = os.fstat(self.tx.fileno()).st_ino
            return 4
        require(nr == 42 and args == (4,PATH) and self.tx is not None, "different connect")
        self.tx.connect(self.path)
        return 0

    def notice_send(self, fd, data, flags):
        require(fd == 4 and self.tx.getpeername() == self.path and not self.sent and
                os.fstat(self.tx.fileno()).st_ino == self.inode, "different sending descriptor")
        self.sent = True
        return self.tx.send(data, flags)


def peek(rx,pid,bit):
    data, control, flags, _ = rx.recvmsg(1,64,socket.MSG_PEEK|socket.MSG_DONTWAIT)
    require(data == bytes([bit]) and flags == 0 and len(control) == 1, "different queued packet")
    level, kind, creds = control[0]
    require((level,kind) == (socket.SOL_SOCKET,socket.SCM_CREDENTIALS) and
            struct.unpack("3i",creds) == (pid,os.geteuid(),os.getegid()), "different queued sender")
    return Grant(rx.fileno(),pid,1,bit,struct.pack("=Qii",28,level,kind)+creds+bytes(4),0)


def empty(rx):
    try:
        rx.recv(1,socket.MSG_DONTWAIT)
    except BlockingIOError:
        return
    raise ValueError("additional pending datagram")


def joined(image, vdso, service, origin, native, bit, compete=False):
    with TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as rx:
        path = str(Path(tmp)/"notice")
        rx.bind(path)
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        pid = os.fork()
        if pid == 0:
            try:
                rx.close()
                peer = Peer(Provider(image),service,bool(bit),False)
                keys = peer.send_key + peer.receive_key
                fields = OPEN_FIELDS + tuple((i,8,int.from_bytes(keys[i:i+8],"little")) for i in range(0,64,8))
                worker = Connected(vdso,bool(bit),True,peer=peer)
                worker.path,worker.tx,worker.sent = path,None,False
                _,_,(published,_) = execute(image,vdso,0,False,continuation=worker,session_fields=fields)
                require(worker.sent and published == bit, "dispatcher did not enqueue")
                worker.tx.close()
                os._exit(0)
            except BaseException:
                traceback.print_exc()
                os._exit(1)
        task_fd = os.pidfd_open(pid)
        try:
            require(rx in select.select([rx,task_fd],[],[],120)[0], "dispatcher exited or queue timed out")
            grant = peek(rx,pid,bit)
            if compete:
                with rx.dup() as other:
                    require(other.recv(1) == bytes([bit]), "competing read failed")
                empty(rx)
            else:
                require(native(rx.fileno(),pid) == bit, "different physical receipt")
                empty(rx)
                require(replay(origin,grant,1-bit)[0] == FIRST_WAIT, "origin caller rejected receipt")
                require(replay(origin,replace(grant,pid=pid+1),1-bit)[0] == 0x1a3226,
                        "different sender granted credit")
            require(select.select([task_fd],[],[],30)[0], "dispatcher did not return after send")
        except BaseException:
            os.kill(pid,signal.SIGKILL)
            raise
        finally:
            os.close(task_fd)
            _,status = os.waitpid(pid,0)
        require(os.waitstatus_to_exitcode(status) == 0, "dispatcher replay failed")


def check(client,kernel,service,origin):
    image = Image(client)
    require(sha256(image.data).hexdigest() == DIRECT_CLIENT, "different framed client")
    vdso = extract(enrolled_elf(kernel))
    with receiver(origin) as native:
        observer = custody(origin)
        for bit,compete in ((0,False),(1,False),(1,True)):
            joined(image,vdso,service,observer,native,bit,compete)
            print(f"qualified queue bit={bit} competing dequeue={compete}", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("client","kernel","service","origin"):
        cli.add_argument(name,type=Path)
    args = cli.parse_args()
    check(args.client,args.kernel,args.service,args.origin)
