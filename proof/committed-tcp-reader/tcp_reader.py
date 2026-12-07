"""Observe two selected native TCP readers with separately committed public handshakes."""
from contextlib import ExitStack
from dataclasses import dataclass
import fcntl
import hashlib
import os
import re
import socket
import struct
import subprocess
import tempfile
import termios
import time


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def queued(sock):
    return struct.unpack("i",fcntl.ioctl(sock,termios.FIONREAD,struct.pack("i",0)))[0]


def wait_for(check, message):
    end=time.monotonic()+12
    while not check():
        if time.monotonic()>=end: raise ValueError(message)
        time.sleep(0.003)


HEADER=struct.pack(">I",48)


@dataclass
class Material:
    label:str
    init:bytes
    first:bytes
    second:bytes
    keys:bytes
    peer:bytes
    binding:bytes
    handshake_hash:bytes


def handshake(label,profile,cpu,server,qemu):
    from second_flight_ingress_vectors import NAME,BASE,digest,exchange,flight,hkdf,invoke
    # Fixed and deliberately public fixture inputs. Each connection has a
    # separate ephemeral, service secret, response ephemeral and binding.
    def word(role):return hashlib.sha256(f"fv-zdr/committed-tcp/v1/{label}/{role}".encode()).digest()
    a,s,b,binding=(word(n) for n in ("client","service","response","binding"))
    remote=exchange(s,BASE)
    ck,h,first=flight(NAME,digest(digest(NAME+binding)+remote),a,remote)
    ck,h,second=flight(ck,h,b,exchange(a,BASE))
    tx,rx=hkdf(ck,b"")
    actual=invoke(qemu,cpu,server,s+remote+binding+b+first)
    require(actual==b"\x01"+second+rx+tx,"selected "+profile+" responder handoff")
    return Material(label,a+remote+binding,HEADER+first,HEADER+actual[1:49],
                    actual[81:113]+actual[49:81],remote,binding,h)


def tcp_pair(cleanup,listener):
    endpoint=cleanup.enter_context(socket.socket(socket.AF_INET,socket.SOCK_STREAM))
    endpoint.settimeout(15)
    endpoint.connect(listener.getsockname())
    peer,_=listener.accept()
    cleanup.enter_context(peer)
    for sock in (endpoint,peer):
        sock.settimeout(15)
        sock.setsockopt(socket.IPPROTO_TCP,socket.TCP_NODELAY,1)
        require(sock.family==socket.AF_INET and sock.getsockopt(socket.SOL_SOCKET,socket.SO_TYPE)==socket.SOCK_STREAM
                and sock.getsockopt(socket.IPPROTO_TCP,socket.TCP_INFO,1)==b"\x01",
                "connection is not established IPv4 TCP")
    require(endpoint.getpeername()==peer.getsockname() and endpoint.getsockname()==peer.getpeername()
            and endpoint.getsockname()[0]==peer.getsockname()[0]=="127.0.0.1","TCP endpoint association")
    # Python timeouts use O_NONBLOCK on the underlying file description. The
    # inherited guest must receive ordinary blocking socket semantics.
    endpoint.setblocking(True)
    return endpoint,peer


class Reader:
    def __init__(self,cleanup,guest,qemu,cpu,sockets,material,cut):
        self.endpoint,self.peer=sockets
        self.material=material
        self.fd=self.endpoint.fileno()
        self.input=cleanup.enter_context(tempfile.TemporaryFile())
        self.output=cleanup.enter_context(tempfile.TemporaryFile())
        self.trace=cleanup.enter_context(tempfile.TemporaryFile())
        self.input.write(material.init+struct.pack("<Q",self.fd));self.input.seek(0)
        self.command=[qemu,"-cpu",cpu,"-strace",guest]
        self.initial=cut
        self.committed=material.second[:cut]
        if cut:self.peer.sendall(self.committed)
        wait_for(lambda:queued(self.endpoint)==cut,"initial committed TCP queue did not arrive")
        self.peek=self.endpoint.recv(cut,socket.MSG_PEEK) if cut else b""
        require(self.peek==self.committed and queued(self.endpoint)==cut,"TCP precommit or nondestructive peek")
        self.sealed=False

    def start(self,cleanup):
        self.child=subprocess.Popen(self.command,stdin=self.input,stdout=self.output,stderr=self.trace,
                                    pass_fds=(self.fd,))
        def reap():
            if self.child.poll() is None:self.child.kill()
            self.child.wait()
        cleanup.callback(reap)

    def first(self):
        from second_flight_ingress_vectors import receive
        self.sent=receive(self.peer,52)
        require(self.sent==self.material.first,"native first flight belongs to another handshake")

    def seal(self):
        self.peer.shutdown(socket.SHUT_WR)
        self.sealed=True

    def append(self):
        require(not self.sealed,"write after half-close")
        self.peer.sendall(self.material.second[len(self.committed):])
        self.committed=self.material.second

    def log(self):
        return os.pread(self.trace.fileno(),1<<18,0).decode()

    def rows(self,log,operation):
        # Require a fully printed return. An in-progress line is independent.
        pattern=rf"^\d+ {operation}\({self.fd},[^,]*,(\d+),[^\n]*?\) = (-?\d+)$"
        return [(int(a),int(b)) for a,b in re.findall(pattern,log,re.M)]

    def pending(self):
        off=len(self.committed)
        demand=(4 if off<4 else 52)-off
        require(not self.sealed and 0<=off<52,"pending fixture has a live writable peer")
        def observation():
            log=self.log()
            rows=self.rows(log,"recvfrom")
            # QEMU prints the guest receive invocation before running the
            # host syscall. Capture the unterminated record with no return.
            current=log.split("\n")[-1]
            begun=re.fullmatch(rf"\d+ recvfrom\({self.fd},[^,]*,{demand},[^\n=]*\)",current)
            return (begun and all(n>0 for _,n in rows) and sum(n for _,n in rows)==off
                    and self.child.poll() is None and os.fstat(self.output.fileno()).st_size==0 and queued(self.endpoint)==0)
        wait_for(observation,f"no observed pending native recvfrom at {off}; final trace: "+self.log()[-400:])
        return [off,demand]

    def finish(self):
        from second_flight_ingress_vectors import NAME,digest
        self.child.wait(timeout=18)
        log=self.log()
        out=os.pread(self.output.fileno(),305,0)
        require(self.child.returncode==0 and len(out)==304,"selected client failed to reach original return")
        reads=self.rows(log,"recvfrom")
        writes=self.rows(log,"sendto")
        require(sum(n for _,n in writes)==52 and all(0<n<=ask for ask,n in writes),"native outbound syscall count")
        cut=len(self.committed)
        offset=0
        for i,(ask,n) in enumerate(reads):
            require(ask==(4-offset if offset<4 else 52-offset) and 0<=n<=ask,"wrong native receive demand or count")
            require(n!=0 or (i==len(reads)-1 and self.sealed and cut<52),"misclassified TCP EOF")
            offset+=n
        require(offset==cut and queued(self.endpoint)==0,"different final consumed extent")
        full=cut==52
        if full:
            m=self.material
            require(out[:64]==m.keys and out[64:128]==m.peer+m.binding and out[192:288]==self.sent[4:]+m.second[4:]
                    and out[288:292]==bytes(4),"returned keys, peer, binding or saved two-packet transcript")
            hh=digest(digest(NAME+out[96:128])+out[64:96])
            for start in (192,240):hh=digest(digest(hh+out[start:start+32])+out[start+32:start+48])
            require(hh==m.handshake_hash,"hash of the two returned native handshake packets")
        else:
            require(reads and reads[-1][1]==0 and (out[0],out[291])==(3,2),"partial return lacks native I/O discriminant")
        return dict(prequeued=len(self.peek),peek_sha256=sha(self.peek),first_sha256=sha(self.sent),
                    final_bytes=cut,recvfrom=reads,kind="channel" if full else "eof_io_error",
                    returned_keys_sha256=sha(out[:64]) if full else None,
                    returned_packets_sha256=sha(out[192:288]) if full else None)


def exercise(guest,qemu,cpu,pair,cuts,schedule):
    with ExitStack() as cleanup:
        listener=cleanup.enter_context(socket.socket(socket.AF_INET,socket.SOCK_STREAM))
        listener.bind(("127.0.0.1",0));listener.listen(2);listener.settimeout(15)
        peers=[Reader(cleanup,guest,qemu,cpu,tcp_pair(cleanup,listener),mat,cut) for mat,cut in zip(pair,cuts)]
        a,b=peers
        require(a.endpoint.getsockname()!=b.endpoint.getsockname() and a.fd!=b.fd,"aliased TCP socket identities")
        if schedule=="half_close":
            for p in peers:p.seal()
        # Both queues, their actual bytes and (in the EOF cases) FIN have
        # already been installed before either client process exists.
        for p in peers:p.start(cleanup)
        for p in peers:p.first()
        pending=[]
        if schedule=="stagger":
            pending.extend([["A",a.pending()],["B",b.pending()]])
            b.append();b.seal();br=b.finish()
            pending.append(["A",a.pending()])
            a.append();a.seal();ar=a.finish()
        else:ar,br=a.finish(),b.finish()
        return dict(A=ar,B=br,pending=pending)


def identity(m):
    return dict(first=sha(m.first),second=sha(m.second),keys=sha(m.keys),packets=sha(m.first[4:]+m.second[4:]),
                peer_sha256=sha(m.peer),binding_sha256=sha(m.binding),handshake_hash=m.handshake_hash.hex())
