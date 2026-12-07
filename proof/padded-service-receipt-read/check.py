"""Replay the selected service's entire original receipt confirmation on a local stream."""
import argparse
import array
import base64
import fcntl
import hashlib
import json
from pathlib import Path
import re
import runpy
import socket
import struct
import subprocess
import tempfile
import termios
import time

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
lower=runpy.run_path(str(PROOF/"padded-client-receipt-gate/check.py"))["lower"]
need,expect,sha=lower.need,lower.expect,lower.sha


def available(sock):
    count=array.array("i",[0])
    fcntl.ioctl(sock,termios.FIONREAD,count,True)
    return count[0]


def native(runner,qemu,capture):
    frames=[base64.b64decode(w["frames_base64"][4],validate=True) for w in capture["stream_audit"]]
    receipts=[struct.pack(">I",32)+hashlib.sha256(f[4:]).digest() for f in frames]
    for w,r in enumerate(receipts):
        need(len(frames[w])==61474 and next(x["receipt_hex"] for x in capture["public_log"]
             if x["op"]=="confirm" and x["worker"]==w)==r.hex(),"captured confirmed response")
    r=receipts[0]; extra=b"END"
    cases=[("immediate_eof",0,b"",b"",False,0),
           ("partial_header",0,r[:3],b"",False,3),
           ("header_only",0,r[:4],b"",False,4),
           ("short_digest",0,r[:35],b"",False,35),
           ("last_byte_later",0,r[:35],r[35:],True,36),
           ("exact_plus_trailing",0,r+extra,b"",True,36),
           ("wrong_worker_digest",0,receipts[1],b"",False,36),
           ("other_worker_correct",1,receipts[1],b"",True,36),
           ("hash_includes_header",0,r[:4]+hashlib.sha256(frames[0]).digest(),b"",False,36),
           ("zero_length",0,bytes(4)+extra,b"",False,4),
           ("oversize_length",0,struct.pack(">I",33)+extra,b"",False,4),
           ("announced_31",0,struct.pack(">I",31)+r[4:]+extra,b"",False,35)]
    rows=[]
    for label,worker,first,last,accepted,consumed in cases:
        tx,rx=socket.socketpair()
        with tx,rx:
            tx.sendall(frames[worker]+first)
            if not last:tx.shutdown(socket.SHUT_WR)
            with subprocess.Popen([qemu,"-strace",runner],stdin=rx,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as guest:
                try:
                    if last:
                        deadline=time.monotonic()+10
                        while available(rx):
                            if time.monotonic()>=deadline or guest.poll() is not None:
                                raise ValueError("initial prefix was not consumed")
                            time.sleep(.005)
                        tx.sendall(last)
                    out,trace=guest.communicate(timeout=15)
                except BaseException:
                    guest.kill();guest.wait();raise
            need(guest.returncode==0 and out==bytes([int(accepted)]),(label,out,trace))
            # Guest harness reads the retained frame using read(). Only the actual
            # service routine issues recvfrom() for the subsequent header and digest.
            amounts=[int(n) for n in re.findall(rb'recvfrom\(0,[^\n]*?\) = (\d+)',trace)]
            need(amounts and sum(amounts)==consumed and available(rx)==len(first+last)-consumed,(label,amounts))
            if label=="short_digest":need(amounts==[4,31,0],label)
            if label=="last_byte_later":need(amounts==[4,31,1],label)
            rows.append(dict(case=label,worker=worker,accepted=accepted,recv_returns=amounts,unread=len(first+last)-consumed))
    return rows


def check(service,solver,clang,lld,qemu):
    base=PROOF/"padded-arm64/evidence.json"; consumer=PROOF/"padded-service-request-read/evidence.json"
    capture=PROOF/"padded-joint-schedule/replay-evidence.json"
    inputs=[base,consumer,capture,PROOF/"padded-joint-schedule/replay.py",PROOF/"padded-receipt-read/evidence.json",
        PROOF/"padded-service-request-read/loop.py",PROOF/"padded-service-request-read/check.py",
        PROOF/"padded-client-receipt-gate/check.py",PROOF/"padded-entropy-provider/check.py",
        PROOF/"client-entropy/vectors.py",ROOT/"experiments/static-sha256/check_primitive_vectors.py",
        ROOT/"experiments/static-sha256/check_integration.py",HERE/"check.py",HERE/"adapter.S"]
    for path in [base,consumer,inputs[4]]:
        for name,h in json.loads(path.read_bytes())["inputs_sha256"].items():need(sha(ROOT/name)==h,name)
    subprocess.run(["python3","-B",inputs[3],"--check-capture",capture],check=True,capture_output=True)
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    ident=json.loads(base.read_bytes())["artifacts"]["nitro-service"]
    need(sha(service)==ident["sha256"] and service.stat().st_size==ident["bytes"],"padded service")
    need(sha(solver)==json.loads(consumer.read_bytes())["solver_sha256"],"solver")
    elf=lower.arm.Elf(service)
    sym=lower.unique(elf,"confined_boundary::receipt::confirm::<","VsockStream")
    serve=lower.unique(elf,"<confined_boundary::issued::Ready<",">>::serve::<")
    elf.bind("serve",serve);elf.bind("confirm",sym);elf.bind("same","confined_boundary::same_digest")
    elf.targets("serve",{0x3ac:sym})
    op=elf.ops("confirm");pc,code=elf.images["confirm"]
    need(len(op)*4==len(code)==316,"incomplete decode")
    elf.targets("confirm",{0x60:lower.READ,0x64:lower.STEP,0xd8:lower.READ,0xdc:lower.STEP,
        0x110:lower.unique(elf,"<confined_nitro::protocol::ReceiptHash","sha256"),0x11c:"confined_boundary::same_digest"})
    expect(op,0x20,"ldr x21, [x0]","mov x19, x2","mov x20, x1","mov x22, xzr","mov w23, #4",
           "add x24, sp, #0x20","str wzr, [sp, #0x20]","stp q0, q0, [sp]","b #0xb0d9a0")
    expect(op,0x54,"add x1, x24, x22","sub x2, x23, x22","mov x0, x21")
    expect(op,0x7c,"ldr w22, [sp, #0x20]","rev w23, w22","sub w8, w23, #0x21",
           "cmn w8, #0x20","b.hs #0xb0d9fc","mov w0, wzr")
    expect(op,0xb0,"mov x24, xzr","mov x25, sp","b #0xb0da18")
    expect(op,0xcc,"add x1, x25, x24","sub x2, x23, x24","mov x0, x21")
    expect(op,0xf4,"mov w8, #0x20000000","cmp w22, w8","b.ne #0xb0d9dc","subs x1, x19, #4","b.lo #0xb0da70",
           "add x8, sp, #0x20","add x0, x20, #4")
    expect(op,0x114,"mov x0, sp","add x1, sp, #0x20")
    expect(op,0x120,"b #0xb0d9e0")
    expect(op,0x94,"ldp x20, x19, [sp, #0x80]","ldr x25, [sp, #0x50]","ldp x22, x21, [sp, #0x70]",
           "ldp x24, x23, [sp, #0x60]","ldp x29, x30, [sp, #0x40]","add sp, sp, #0x90","ret")
    expect(elf.ops("serve"),0x3a0,"mov x0, x20","mov x1, x23","mov x2, x21",f"bl #{pc:#x}",
           "mov w8, #2","cmp w0, #0","cinc w20, w8, ne")
    same=elf.ops("same")
    def equality(ins):
        need(len(ins)==10,"digest equality body")
        expect(ins,0,"ldp x8, x11, [x1]","ldp x9, x10, [x0]","ldp x12, x13, [x1, #0x10]","cmp x9, x8",
               "ldp x8, x9, [x0, #0x10]","ccmp x10, x11, #0, eq","ccmp x8, x12, #0, eq",
               "ccmp x9, x13, #0, eq","cset w0, eq","ret")
    equality(same)
    # Model cmn's unsigned carry exactly on the decoded 32-bit length guard.
    query="""(set-logic QF_BV)(declare-const n (_ BitVec 32))
    (assert (distinct (bvuge (bvsub n (_ bv33 32)) (_ bv4294967264 32))
                      (and (bvule (_ bv1 32) n) (bvule n (_ bv32 32)))))
    (check-sat)"""
    need(subprocess.check_output([solver,"-in"],input=query,text=True).strip()=="unsat","length guard")
    controls=[]
    for label,start,retry,done,reg,total in [("header",0x68,0x54,0x7c,"x23",4),
             *(("digest",0xe0,0xcc,0xf4,"x23",n) for n in range(1,33))]:
        # Alpha-rename the body cursor x24 to the decoder's x22 cursor variable.
        ops=op if label=="header" else {k:(mn,re.sub(r"\bx24\b","x22",a)) for k,(mn,a) in op.items()}
        args=(solver,ops,pc,start,retry,done,0x90,reg,total)
        result,_=lower.compare(*args)
        need(result=="unsat",(label,total))
        if label=="header" or total==32:
            bad,_=lower.compare(*args,(start+4,"cbz",f"x1, #{pc+done:#x}"))
            need(bad=="sat",label);controls.append(label+"_accepts_zero")
    try:equality({**same,0x1c:("ccmp","x9, x9, #0, eq")})
    except ValueError:controls.append("omit_last_digest_word")
    else:raise ValueError("ignored last digest word")
    with tempfile.TemporaryDirectory() as tmp:
        runner=lower.arm.vectors.build_linked_runner(service,Path(tmp),clang,lld,{"confirm":elf.layout["confirm"]},
            (HERE/"adapter.S").read_text(),sha(service))
        rows=native(runner,qemu,json.loads(capture.read_bytes())["capture"])
    need(all(sha(ROOT/k)==v for k,v in pins.items()),"changed during replay")
    return dict(service=ident,confirm=elf.layout["confirm"],digest_comparison=elf.layout["same"],solver_sha256=sha(solver),length_guard="1..32 inclusive",verified_loop_widths=33,
                rejected_changes=controls,linked_confirmation=rows,inputs_sha256=pins)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--service",type=Path,default=ROOT/"target/padded-arm64/nitro-service")
    parser.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    parser.add_argument("--clang",default="clang-19");parser.add_argument("--qemu",default="qemu-aarch64")
    parser.add_argument("--lld",default=str(ROOT/".tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"))
    a=parser.parse_args();print(json.dumps(check(a.service,a.solver,a.clang,a.lld,a.qemu),indent=2,sort_keys=True))
