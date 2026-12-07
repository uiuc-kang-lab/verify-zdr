"""Observe a selected worker on its own accepted descriptor up to a named program point."""
import hashlib
import json
from pathlib import Path
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

REQUEST_READ=0xb05c8c
SERVE=0xb0e054
OPEN_CALL,OPEN,OPEN_RET=0xb08044,0xb41eac,0xb08048
SEAL_CALL,SEAL,SEAL_RET=0xb0e364,0xb42330,0xb0e368
CHAT=0xb0b57c
CALLS={
    REQUEST_READ:"read_request",0xb05c90:"request_read_return",SERVE:"service",
    OPEN_CALL:"open_call",OPEN:"open_entry",OPEN_RET:"open_return",
    0xb08060:"open_rejected",0xb0807c:"open_accepted",0xb0e180:"typed_request",
    0xb0e2e0:"bad_producer_header",0xb0e2b8:"model_call",CHAT:"model_entry",
    0xb0e2e8:"encode_response",SEAL_CALL:"seal_call",SEAL:"seal_entry",SEAL_RET:"seal_return",
    0xb0e38c:"seal_length_ok",0xb05d28:"write_response",0xb05d2c:"write_return",
    0xb05d6c:"read_receipt",0xb05d70:"receipt_read_return",0xb05d88:"hash_cipher",
    0xb05d9c:"compare_receipt",0xb05da4:"receipt_accepted",0xb05dec:"receipt_rejected",0xb05d3c:"worker_error",
}
T1=hashlib.sha256(b"public service receive fixture").digest()
T2=hashlib.sha256(b"public service send fixture").digest()
ID=b"REQID123"
CASES=("partial_header","partial_request","short_frame","stop_open_entry","rejected_tag","wrong_outer_type",
       "stop_model_entry","stop_seal_entry","write_stop","partial_receipt","short_receipt","wrong_receipt","matching_receipt")


def require(x,msg):
    if not x:raise ValueError(msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def frame(b):
    return struct.pack(">I",len(b))+b


def build(root,work,elf,selected,clang,lld):
    sys.path.insert(0,str(root/"proof/model-decoder"))
    import accepted_request_vectors as base
    source=(base.HERE/"accepted_request_fixture.S").read_text()
    anchor="    stp q0,q1,[x9,#32]       /* responder receive key */"
    require(source.count(anchor)==1,"changed post-handshake key layout")
    source=source.replace(anchor,anchor+"\n    adr x10,test_send_key\n    ldp q0,q1,[x10]\n    stp q0,q1,[x9]")
    source+="\n.p2align 4\ntest_send_key:\n    .byte "+",".join(map(str,T2))+"\n"
    layout=json.loads((base.HERE/"accepted-socket-layout.json").read_bytes())
    return base.build_linked_runner(elf,work,clang,lld,{n:layout[n] for n in ("worker","listener_accept")},source,selected),base


def data(case):
    prefix=b"\x02" if case=="wrong_outer_type" else b"\x01"
    magic=b"ZNR1" if case=="stop_model_entry" else b"NONE"
    plain=prefix+ID+magic+struct.pack(">I",4)+b"user"
    wire=ChaCha20Poly1305(T1).encrypt(bytes(12),plain,b"")
    if case=="rejected_tag":wire=bytes(len(wire))
    req=frame(wire)
    if case=="partial_header":req=req[:2]
    if case=="partial_request":req=req[:11]
    if case=="short_frame":req=frame(bytes(24))
    response=b"\x02"+ID+b"\x01"
    sealed=ChaCha20Poly1305(T2).encrypt(bytes(12),response,b"")
    h=hashlib.sha256(sealed).digest()
    receipt={"partial_receipt":frame(h)[:9],"short_receipt":frame(h[:7]),"wrong_receipt":frame(bytes(32)),"matching_receipt":frame(h)}.get(case,b"")
    return plain,wire,req,response,sealed,receipt


def expected(case):
    events=["read_request","request_read_return"]
    if case in ("partial_header","partial_request","short_frame"):return events+["worker_error"]
    events+=["service","open_call","open_entry"]
    if case=="stop_open_entry":return events
    events+=["open_return"]
    if case=="rejected_tag":return events+["open_rejected","worker_error"]
    events+=["open_accepted"]
    if case=="wrong_outer_type":return events+["worker_error"]
    events+=["typed_request"]
    if case=="stop_model_entry":return events+["model_call","model_entry"]
    events+=["bad_producer_header","encode_response","seal_call","seal_entry"]
    if case=="stop_seal_entry":return events
    events+=["seal_return","seal_length_ok","write_response","write_return"]
    if case=="write_stop":return events+["worker_error"]
    events+=["read_receipt","receipt_read_return"]
    if case=="partial_receipt":return events+["worker_error"]
    events+=["hash_cipher"]
    if case=="short_receipt":return events+["receipt_rejected"]
    return events+["compare_receipt","receipt_accepted" if case=="matching_receipt" else "receipt_rejected"]


def check_events(case,events):
    require(events==expected(case),f"{case}: unexpected native sites {events}")


def terminal(case):
    return {"stop_open_entry":OPEN,"stop_seal_entry":SEAL,"stop_model_entry":CHAT}.get(case)


def trace(conn,api,case,plain,wire,sealed_plain,sealed):
    # GDB breakpoints are emulator execution observations. No guest memory,
    # register or PC is ever written. Re-arm each point after a single step.
    def cmd(text):return api.command(conn,text)
    def breakpoint(pc,insert):
        require(cmd(f"{'Z' if insert else 'z'}0,{pc:x},4")=="OK","failed observer breakpoint")
    def regs():return struct.unpack_from("<33Q",bytes.fromhex(cmd("g")))
    def stop(command):require(cmd(command).startswith("T05"),"unexpected guest stop")
    for pc in CALLS:breakpoint(pc,True)
    stop("c")
    events=[];conn_fd=None;opening=None;cipher_dst=None;answer="not_called";returned=None;private_error=None
    for _ in range(80):
        r=regs();pc=r[32]
        if pc not in CALLS:
            stop("c");continue
        name=CALLS[pc];events.append(name)
        if pc==REQUEST_READ:
            conn_fd=int.from_bytes(api.memory(conn,r[1],4),"little")
        if pc in (OPEN_CALL,OPEN):
            require(r[1]==r[3]==0 and r[5]==len(wire) and r[7]==len(plain),"wrong opening ABI")
            require(api.memory(conn,r[0],32)==T1 and api.memory(conn,r[4],r[5])==wire,"wrong opening key or ciphertext")
            if pc==OPEN_CALL:require(r[9]==OPEN,"different indirect open target")
            else:require(r[30]==OPEN_RET,"different opening caller")
            opening=(r[8],r[6]);answer="pending"
        if pc==OPEN_RET:
            tag=api.memory(conn,opening[0],1)[0]
            require(tag in (0,1),"different Snow return tag")
            try:opened=ChaCha20Poly1305(T1).decrypt(bytes(12),wire,b"")
            except InvalidTag:opened=None
            require((tag==0)==(opened is not None),"different numerical opening verdict")
            if opened is not None:
                require(api.memory(conn,opening[1],len(plain))==opened,"different opened request")
            answer="accepted" if tag==0 else "rejected"
        if pc==CHAT:require(r[4]==4 and api.memory(conn,r[3],4)==b"user","different native handler input")
        if pc in (SEAL_CALL,SEAL):
            require(r[1]==r[3]==0 and r[5]==len(sealed_plain) and r[7]>=len(sealed),"wrong sealing ABI")
            require(api.memory(conn,r[0],32)==T2 and api.memory(conn,r[4],r[5])==sealed_plain,"wrong seal key or response")
            if pc==SEAL_CALL:require(r[8]==SEAL,"different indirect seal target")
            else:require(r[30]==SEAL_RET,"different sealing caller")
            cipher_dst=r[6]
        if pc==SEAL_RET:
            require(r[0]==len(sealed) and api.memory(conn,cipher_dst,r[0])==sealed,"different numerical seal return")
            returned=digest(sealed)
        if name in ("write_response","hash_cipher"):
            require(r[1]==cipher_dst and r[2]==len(sealed) and api.memory(conn,r[1],r[2])==sealed,"different gate wire")
        if name=="compare_receipt":
            expected_hash=hashlib.sha256(sealed).digest()
            supplied=bytes(32) if case=="wrong_receipt" else expected_hash
            require(api.memory(conn,r[0],32)==supplied and api.memory(conn,r[1],32)==expected_hash,
                    "digest compare did not use the supplied and locally computed receipt")
        if name=="worker_error" or name=="receipt_rejected":private_error=r[0]&255
        if pc==terminal(case) or name in ("worker_error","receipt_rejected","receipt_accepted"):break
        breakpoint(pc,False);stop("s");breakpoint(pc,True)
    check_events(case,events)
    return events,conn_fd,answer,returned,private_error


def run_case(guest,api,case,cpu,qemu,work):
    plain,wire,req,reply,enc,receipt=data(case)
    path=work/"accepted.sock";debug=work/"observer.sock"
    for addr in (path,debug):addr.unlink(missing_ok=True)
    with socket.socket(socket.AF_UNIX) as listener,socket.socket(socket.AF_UNIX) as peer:
        listener.bind(str(path));listener.listen(1);peer.connect(str(path));peer.settimeout(10)
        if case=="write_stop":peer.shutdown(socket.SHUT_RD)
        peer.sendall(req+receipt);peer.shutdown(socket.SHUT_WR)
        with tempfile.TemporaryFile(dir=work) as source,tempfile.TemporaryFile(dir=work) as log:
            source.write(struct.pack("<Q",listener.fileno())+T1);source.seek(0)
            with subprocess.Popen([qemu,"-cpu",cpu,"-strace","-g",str(debug),guest],stdin=source,
                    stdout=subprocess.DEVNULL,stderr=log,pass_fds=(listener.fileno(),)) as proc:
                try:
                    with socket.socket(socket.AF_UNIX) as conn:
                        conn.settimeout(20)
                        for _ in range(400):
                            try:conn.connect(str(debug));break
                            except (FileNotFoundError,ConnectionRefusedError):
                                require(proc.poll() is None,"guest exited before observation");time.sleep(0.01)
                        else:raise TimeoutError("unavailable observation socket")
                        events,fd,answer,returned,error=trace(conn,api,case,plain,wire,reply,enc)
                        # Stop here, before cleanup consumes fixture-owned state.
                        proc.kill();proc.wait()
                finally:
                    if proc.poll() is None:proc.kill();proc.wait()
            log.seek(0);syscalls=log.read().decode()
        actual=bytearray()
        while True:
            part=peer.recv(8192)
            if not part:break
            actual.extend(part)
    transmitted=case in ("partial_receipt","short_receipt","wrong_receipt","matching_receipt")
    require(actual==(frame(enc) if transmitted else b""),"unexpected public reply bytes")
    receive=[int(v) for v in re.findall(rf"\brecvfrom\({fd},[^\n]*?\) = (-?\d+)",syscalls)]
    send=[int(v) for v in re.findall(rf"\bsendto\({fd},[^\n]*?\) = (-?\d+)",syscalls)]
    require(sum(max(0,n) for n in receive)==len(req+receipt),"wrong consumed input")
    require(sum(max(0,n) for n in send)==len(actual),"wrong transmitted byte count")
    if case in ("partial_header","partial_request","partial_receipt"):require(receive[-1]==0,"missing read EOF")
    if case=="write_stop":require(send[-1]==-1,"missing write failure")
    expected_errors={"partial_header":3,"partial_request":3,"short_frame":4,"rejected_tag":1,"wrong_outer_type":2,
                     "write_stop":3,"partial_receipt":3,"short_receipt":4,"wrong_receipt":4}
    require(error==expected_errors.get(case),f"{case}: unexpected private error {error}")
    return {"ordered_sites":events,"open_answer_at_cut":answer,"returned_cipher_sha256":returned,
            "open_cipher_sha256":digest(wire) if "open_entry" in events else None,
            "response_bytes_sent":len(actual),"request_and_receipt_bytes_read":len(req+receipt),"worker_error":error}
