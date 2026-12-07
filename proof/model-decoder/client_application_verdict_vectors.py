"""Real client application records and local receipt observations after native NK handshakes."""
import hashlib
import random
import re
import socket
import struct
import subprocess
import tempfile
from types import FunctionType

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from second_flight_ingress_vectors import BASE, HERE, NAME, build_linked_runner, digest, exchange, fixtures, flight, hkdf, invoke, receive, require


def paired(client, services, work, clang, lld, qemu, hashes):
    def with_application(elf, directory, cc, ld, entries, source, expected):
        if 'client_connect' in entries:
            start, end = source.index('connect_return:'), source.index('fill_random:')
            source = source[:start]+(HERE/'client_application_verdict_fixture.S').read_text()+source[end:]
        return build_linked_runner(elf,directory,cc,ld,entries,source,expected)
    builder = FunctionType(fixtures.__code__,dict(fixtures.__globals__,build_linked_runner=with_application),fixtures.__name__)
    guest, servers = builder(client,services,work,clang,lld,hashes)
    rng = random.Random(20261128253)
    a,static,b,binding = (rng.randbytes(32) for _ in range(4))
    remote=exchange(static,BASE)
    ck,h,first=flight(NAME,digest(digest(NAME+binding)+remote),a,remote)
    ck2,_,second=flight(ck,h,b,exchange(a,BASE))
    t1,t2=hkdf(ck2,b'')
    prefix=bytes([2])+bytes(8)
    success=prefix+b'\0'
    cases = {'complete':(success+b'result bytes',0,True), 'empty':(success,0,True),
             'maximum':(success+b'z'*61440,0,True),
             'wrong_type':(bytes([1])+success[1:],2,False), 'reserved_status':(prefix+bytes([4]),2,False),
             'error_with_body':(prefix+b'\x01x',2,False), 'too_short':(success[:9],4,False),
             'bad_tag':(success,1,False), 'receipt_io_error':(success,3,False)}
    for i in (1,2,3):
        cases[f'status_{i}']=(prefix+bytes([i]),0,True)
    for i in range(8):
        p=bytearray(success)
        p[1+i]=23
        cases[f'wrong_id_{i}']=(bytes(p),2,False)
    results={}
    for profile, server in servers.items():
        channel=invoke(qemu,'max',server,static+remote+binding+b+first)
        require(channel==b'\x01'+second+t2+t1,'wrong responder handshake or traffic keys')
        for case,(opened,error,public) in cases.items():
            with tempfile.TemporaryFile() as inp:
                outside,inside=socket.socketpair()
                with outside,inside:
                    outside.settimeout(15)
                    fd=inside.fileno()
                    inp.write(a+remote+binding+struct.pack('<Q',fd))
                    inp.seek(0)
                    with subprocess.Popen([qemu,'-strace','-cpu','max',guest],stdin=inp,stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE,pass_fds=(fd,)) as proc:
                        try:
                            inside.close()
                            require(receive(outside,52)==struct.pack('>I',48)+first,'wrong first flight')
                            outside.sendall(struct.pack('>I',48)+channel[1:49])
                            req=receive(outside,30)
                            require(req[:4]==struct.pack('>I',26) and ChaCha20Poly1305(t1).decrypt(bytes(12),req[4:],b'')==
                                    b'\x01'+bytes(8)+b'A','wrong original request')
                            wire=ChaCha20Poly1305(t2).encrypt(bytes(12),opened,b'')
                            if case=='bad_tag':
                                wire=wire[:-1]+bytes([wire[-1]^1])
                            if case=='receipt_io_error':
                                outside.shutdown(socket.SHUT_RD)
                            outside.sendall(struct.pack('>I',len(wire))+wire)
                            outside.shutdown(socket.SHUT_WR)
                            got=receive(outside,36) if public else b''
                            out,trace=proc.communicate(timeout=15)
                            require(proc.returncode==0 and len(out)==34,f'{profile}/{case} native return {proc.returncode}: {trace[-1000:]!r}')
                            require(outside.recv(1)==b'', 'additional receipt bytes')
                            trace=trace.decode()
                            sends=[int(n) for n in re.findall(rf'^\d+ sendto\({fd},[^\n]*?\) = (-?\d+)',trace,re.M)]
                            require(sum(max(0,n) for n in sends)==82+(36 if public else 0),'wrong bytes on original stream')
                            if case=='receipt_io_error':
                                require(sends[-1]==-1,'unobserved attempted write failure')
                            elif not public:
                                require(all(n>0 for n in sends),'unexpected receipt attempt on rejected record')
                            if public:
                                require(got==struct.pack('>I',32)+hashlib.sha256(wire).digest(),'receipt did not hash ciphertext and tag')
                                require(out[0]==0 and out[8]==opened[9] and int.from_bytes(out[16:24],'little')==len(opened)
                                        and out[24:]==opened[:10], 'wrong private record/status')
                            else:
                                require(out[:2]==bytes([1,error]),f'{profile}/{case}: wrong private error {out[:2]!r}')
                            results[profile+'/'+case]={'attempted':public or case=='receipt_io_error', 'receipt_bytes':len(got),
                                                       'private_status':opened[9] if public else None,'private_error':None if public else error}
                        finally:
                            if proc.poll() is None:
                                proc.kill()
                                proc.wait()
    return results
