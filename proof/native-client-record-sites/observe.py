"""Record ordinary application call sites on real linked client instructions."""
import hashlib
import random
import re
import socket
import struct
import subprocess
import sys
import tempfile
from types import FunctionType

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from sites import CLIENT, SITES, require


def build(client,work,clang,lld,root,small_destination=False):
    decoder=root/"proof/model-decoder"
    sys.path.insert(0,str(decoder))
    import second_flight_ingress_vectors as predecessor
    original=predecessor.fixtures
    def with_request(elf,directory,cc,ld,entries,source,selected):
        require(set(entries)=={"client_connect"},"unexpected native fixture")
        start=source.index("connect_return:")
        stop=source.index("fill_random:")
        request=(decoder/"client_application_verdict_fixture.S").read_text()
        if small_destination:
            needle="    mov x9, #26\n"
            require(request.count(needle)==1,"changed fixture length input")
            request=request.replace(needle,"    mov x9, #25\n")
        return predecessor.build_linked_runner(elf,directory,cc,ld,entries,source[:start]+request+source[stop:],selected)
    builder=FunctionType(original.__code__,dict(original.__globals__,build_linked_runner=with_request),original.__name__)
    guest,_=builder(client,{},work,clang,lld,{"client":CLIENT})
    return guest,predecessor


def normal_trace(trace):
    # -one-insn-per-tb makes the guest start PC the executed instruction.
    # In QEMU's user trace the bracket tuple is segment-base/guest-PC/flags/flags.
    addresses=[int(m,16) for m in re.findall(r'^Trace \d+: [^\[]*\[[0-9a-f]+/([0-9a-f]+)/[0-9a-f]+/[0-9a-f]+\]',trace,re.M)]
    require(addresses and all(x in SITES for x in addresses),"invalid or unfiltered executed-PC trace")
    names=[SITES[x] for x in addresses]
    require(names.count("request")==1,"unbound application invocation")
    return names[names.index("request"):]


def expected(case):
    if case=="small_destination":return ["request","preseal_tail_return"]
    events=["request","seal_call","seal_entry","seal_return","seal_length_ok"]
    if case=="request_write_stop":return events+["io_before_body","request_return"]
    events+=["request_sent"]
    if case=="partial_header":return events+["io_before_body","request_return"]
    events+=["header_complete"]
    if case=="partial_body":return events+["body_io_stop","request_return"]
    events+=["frame_complete"]
    if case=="short_complete":return events+["length_stop","request_return"]
    events+=["finish_call","open_call","open_entry","open_return"]
    if case=="rejected_open":return events+["crypto_error_block","finish_return","request_return"]
    events+=["some_arm","finish_return"]
    if case=="rejected_record":return events+["request_return"]
    return events+["response_digest","receipt_call","receipt_return","request_return"]


def check_trace(case,names):
    require(names==expected(case),f"{case}: unexpected ordered sites {names}")


def capture(case,qemu,cpu,guest,work,api,inputs):
    a,remote,binding,first,second,t1,t2=inputs
    response=b"\x02"+bytes(8)+b"\x00public"
    if case=="rejected_record":response=b"\x02"+bytes(8)+bytes([4])
    enc=ChaCha20Poly1305(t2).encrypt(bytes(12),response,b"")
    if case=="rejected_open":enc=bytes(len(enc))
    if case=="short_complete":enc=bytes(25)
    framed=struct.pack(">I",len(enc))+enc
    wire=framed[:2] if case=="partial_header" else framed[:11] if case=="partial_body" else framed
    if case in ("request_write_stop","small_destination"):wire=b""
    log=work/f"{cpu}-{case}.log"
    filters=",".join(hex(pc)+"+4" for pc in sorted(SITES))
    observed_cipher=None
    with tempfile.TemporaryFile(dir=work) as inp:
        outside,inside=socket.socketpair()
        with outside,inside:
            outside.settimeout(45)
            fd=inside.fileno()
            inp.write(a+remote+binding+struct.pack("<Q",fd));inp.seek(0)
            with subprocess.Popen([qemu,"-cpu",cpu,"-one-insn-per-tb","-d","exec,nochain","-dfilter",filters,
                    "-D",log,"-strace",guest],stdin=inp,stdout=subprocess.PIPE,stderr=subprocess.PIPE,pass_fds=(fd,)) as p:
                try:
                    inside.close()
                    require(api.receive(outside,52)==struct.pack(">I",48)+first,"incorrect first Noise flight")
                    if case=="request_write_stop":outside.shutdown(socket.SHUT_RD)
                    outside.sendall(struct.pack(">I",48)+second)
                    if case not in ("request_write_stop","small_destination"):
                        request=api.receive(outside,30)
                        observed_cipher=hashlib.sha256(request[4:]).hexdigest()
                        require(request[:4]==struct.pack(">I",26) and
                                ChaCha20Poly1305(t1).decrypt(bytes(12),request[4:],b"")==b"\x01"+bytes(8)+b"A",
                                "incorrect numerical request returned by the guest")
                        if case=="receipt_stop":outside.shutdown(socket.SHUT_RD)
                        outside.sendall(wire)
                    outside.shutdown(socket.SHUT_WR)
                    if case=="success":
                        receipt=api.receive(outside,36)
                        require(receipt==struct.pack(">I",32)+hashlib.sha256(enc).digest(),"wrong receipt")
                    result,stderr=p.communicate(timeout=45)
                    require(p.returncode==0 and len(result)==34,"wrong guest return "+repr(stderr[-800:]))
                    require(outside.recv(1)==b"","extra public bytes")
                finally:
                    if p.poll() is None:p.kill();p.wait()
    text=log.read_text();names=normal_trace(text)
    check_trace(case,names)
    errors={"small_destination":4,"request_write_stop":3,"partial_header":3,"partial_body":3,"short_complete":4,
            "rejected_open":1,"rejected_record":2,"receipt_stop":3}
    if case in errors:require(result[:2]==bytes([1,errors[case]]),"wrong private failure")
    else:require(result[0]==0 and result[8]==0 and int.from_bytes(result[16:24],"little")==len(response),"wrong private success")
    syscalls=stderr.decode()+text
    reads=[int(v) for v in re.findall(rf"\brecvfrom\({fd},[^\n]*?\) = (-?\d+)",syscalls)]
    writes=[int(v) for v in re.findall(rf"\bsendto\({fd},[^\n]*?\) = (-?\d+)",syscalls)]
    require(sum(max(0,x) for x in reads)==52+len(wire),f"wrong observed input on fixture socket: {reads}")
    sent=52 if case in ("request_write_stop","small_destination") else 82+(36 if case=="success" else 0)
    require(sum(max(0,x) for x in writes)==sent,f"wrong observed socket writes: {writes}")
    if case in ("partial_header","partial_body"):require(reads[-1]==0,"missing stopped read")
    if case in ("request_write_stop","receipt_stop"):require(writes[-1]==-1,"missing stopped write")
    reference_plain=None
    if "open_call" in names:
        try:reference_plain=ChaCha20Poly1305(t2).decrypt(bytes(12),enc,b"")
        except InvalidTag:pass
        require((reference_plain is not None)==("some_arm" in names),"different reference opening verdict")
    if reference_plain is not None:
        require(reference_plain==response and result[24:34]==reference_plain[:10],"different authenticated private prefix")
    rows={
        "seal_entries":names.count("seal_entry"),
        "seal_expected_length_returns":names.count("seal_length_ok"),
        "request_cipher_sha256_on_socket":observed_cipher,
        "open_entries":names.count("open_entry"),
        "opening_answer":("some" if "some_arm" in names else "none" if "open_return" in names else None),
        "submitted_cipher_sha256":hashlib.sha256(enc).hexdigest() if "open_entry" in names else None,
        "reference_opened_plaintext_sha256":hashlib.sha256(reference_plain).hexdigest() if reference_plain is not None else None,
    }
    return {"ordered_sites":names,"record_operations":rows,"private_error":errors.get(case),"response_bytes_consumed":len(wire),
            "request_bytes_sent":0 if case in ("request_write_stop","small_destination") else 30,"receipt_bytes_sent":36 if case=="success" else 0}


def run(client,work,clang,lld,qemu,root,cases):
    ordinary=work/"ordinary";ordinary.mkdir()
    guest,api=build(client,ordinary,clang,lld,root)
    rng=random.Random(20261129384)
    a,static,b,binding=(rng.randbytes(32) for _ in range(4))
    remote=api.exchange(static,api.BASE)
    ck,h,first=api.flight(api.NAME,api.digest(api.digest(api.NAME+binding)+remote),a,remote)
    ck2,_,second=api.flight(ck,h,b,api.exchange(a,api.BASE))
    t1,t2=api.hkdf(ck2,b"")
    inputs=(a,remote,binding,first,second,t1,t2)
    guests={case:guest for case in cases}
    if "small_destination" in cases:
        smaller=work/"early";smaller.mkdir()
        guests["small_destination"],_=build(client,smaller,clang,lld,root,small_destination=True)
    return {
        cpu:{case:capture(case,qemu,cpu,guests[case],work,api,inputs) for case in cases}
        for cpu in ("max","cortex-a53")
    }
