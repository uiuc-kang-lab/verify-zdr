"""Check the selected ARM64 client's response read loop and replay its return on a stream."""
import argparse
import base64
import hashlib
import array
import fcntl
import json
from pathlib import Path
import re
import runpy
import socket
import subprocess
import tempfile
import termios
import time

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
gate = runpy.run_path(str(PROOF / "padded-client-receipt-gate/check.py"))
lower, need, expect, sha = (gate[k] for k in ["lower","need","expect","sha"])
WIDTH = 61474


def exercise(exe, qemu, work, capture):
    # The parent's duplicate of the receiving descriptor is used only to check
    # that the guest consumed the first chunk before the next one is offered.
    cases = [("empty",0,0,0),("partial_header",3,0,0),("early_body",19,0,0),
             ("one_short",WIDTH-1,0,0),("complete",WIDTH,0,0),
             ("worker_0_split",19,WIDTH-19,0),("worker_1_split",17,WIDTH-17,1)]
    rows = []
    for label, first, second, worker in cases:
        stream=capture["stream_audit"][worker]
        sample=base64.b64decode(stream["frames_base64"][4],validate=True)
        need(len(sample)==WIDTH and sample[:4]==(WIDTH-4).to_bytes(4,"big")
             and hashlib.sha256(sample).hexdigest()==stream["phase_sha256"][4],"captured response")
        if second:
            read=next(row for row in capture["public_log"] if row["op"]=="read"
                      and row["worker"]==worker and row["phase"]==4)
            need(read["budget"]==first and read["sha256"]==hashlib.sha256(sample[:first]).hexdigest(),"first returned read")
        with socket.socket() as listener:
            listener.bind(("127.0.0.1",0));listener.listen(1)
            tx=socket.create_connection(listener.getsockname());rx,_=listener.accept()
        with tx,rx,(work/(label+".out")).open("w+b") as output:
            tx.sendall(sample[:first])
            if not second:
                tx.shutdown(socket.SHUT_WR)
            with subprocess.Popen([qemu,"-strace",exe],stdin=rx,stdout=output,stderr=subprocess.PIPE) as proc:
                try:
                    if second:
                        deadline=time.monotonic()+10
                        count=array.array("i",[0])
                        while True:
                            fcntl.ioctl(rx,termios.FIONREAD,count,True)
                            if count[0]==0:break
                            if time.monotonic()>deadline or proc.poll() is not None:
                                raise ValueError("first chunk was not consumed")
                            time.sleep(.005)
                        tx.sendall(sample[first:first+second])
                        # Keep the stream live. Completion needs neither a probe nor peer EOF.
                    _,trace=proc.communicate(timeout=15)
                except BaseException:
                    proc.kill();proc.wait();raise
            output.seek(0)
            n=first+second
            need(proc.returncode==0 and output.read()==bytes([int(n==WIDTH)])+sample[:n]+bytes([165])*(WIDTH-n),label)
            text=trace.decode()
            returns=[int(v) for v in re.findall(r'recvfrom\(0,[^\n]*?\) = (\d+)',text)]
            need(returns and sum(returns)==n and (n==WIDTH or returns[-1]==0),(label,text))
            if second:need(returns[0]==first and sum(returns[1:])==second,label)
            rows.append(dict(case=label,worker=worker,accepted=n==WIDTH,bytes=n,
                             received_sha256=hashlib.sha256(sample[:n]).hexdigest(),recv_returns=returns))
    failed=subprocess.run([qemu,"-strace",exe,"invalid"],capture_output=True,timeout=15)
    need(failed.returncode==0 and failed.stdout==bytes([0])+bytes([165])*WIDTH
         and re.search(rb"recvfrom\(-1,[^\n]*errno=9",failed.stderr),"EBADF")
    rows.append(dict(case="invalid_descriptor",accepted=False,bytes=0,errno=9))
    return rows


def check(client,solver,clang,lld,qemu):
    build=PROOF/"padded-arm64/evidence.json"
    receipt=PROOF/"padded-client-receipt-gate/evidence.json"
    inputs=[build,receipt,PROOF/"padded-arm64-observation/evidence.json",
            PROOF/"padded-service-request-read/check.py",PROOF/"padded-service-request-read/loop.py",
            PROOF/"padded-client-receipt-gate/check.py",PROOF/"client-entropy/vectors.py",
            PROOF/"padded-entropy-provider/check.py",ROOT/"tee/boundary/src/stream.rs",
            ROOT/"tee/nitro/src/protocol.rs",PROOF/"padded-arm64/request.in",HERE/"check.py",HERE/"adapter.S"]
    for path in inputs[:3]:
        row=json.loads(path.read_bytes())
        for p,h in row.get("inputs_sha256",row.get("source_sha256")).items():
            need(sha(ROOT/p)==h,p)
    capture_path=PROOF/"padded-joint-schedule/replay-evidence.json"
    inputs.extend([capture_path,PROOF/"padded-joint-schedule/replay.py",
                   ROOT/"experiments/static-sha256/check_primitive_vectors.py",ROOT/"experiments/static-sha256/check_integration.py"])
    subprocess.run(["python3","-B",PROOF/"padded-joint-schedule/replay.py","--check-capture",capture_path],
                   check=True,capture_output=True)
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    identity=json.loads(build.read_bytes())["artifacts"]["nitro-client"]
    upstream=json.loads(receipt.read_bytes())
    need(client.stat().st_size==identity["bytes"] and sha(client)==identity["sha256"],"padded client")
    need(sha(solver)==upstream["solver_sha256"],"solver")
    import capstone
    need(capstone.__version__==upstream["capstone"],"instruction decoder")
    elf=lower.arm.Elf(client)
    caller=lower.unique(elf,"confined_nitro::protocol::request::","TcpStream")
    reader=lower.unique(elf,"<confined_boundary::stream::Checked<","TcpStream>> as confined_boundary::effects::Io>::read_exact")
    tcp=lower.unique(elf,"<std::net::tcp::TcpStream as alloc::io::read::Read>","::read")
    elf.bind("request",caller);elf.bind("reader",reader)
    pc,code=elf.images["reader"];op=elf.ops("reader");callpc=elf.images["request"][0]
    elf.targets("request",{0x38933c-callpc:reader,0x38938c-callpc:lower.unique(elf,"confined_boundary::receipt::deliver::","TcpStream")})
    expect(elf.ops("request"),0x389334-callpc,"add x2, x24, #0x22","mov x1, x19",f"bl #{pc:#x}","cbz w0, #0x389544")
    need(len(code)==144 and 4*len(op)==len(code),"incomplete read")
    expect(op,0,"cbz x2, #0x384a4c","stp x29, x30, [sp, #-0x30]!","stp x22, x21, [sp, #0x10]",
           "stp x20, x19, [sp, #0x20]","mov x29, sp","ldr x21, [x0]","mov x19, x2","mov x20, x1","mov x22, xzr","b #0x384a10")
    expect(op,0x38,"add x1, x20, x22","sub x2, x19, x22","mov x0, x21")
    elf.targets("reader",{0x44:tcp,0x48:lower.STEP})
    need([i for i,(mn,_) in op.items() if mn in ("bl","blr")]==[0x44,0x48],"unexpected calls")
    epilogue=["ldp x20, x19, [sp, #0x20]","ldp x22, x21, [sp, #0x10]","ldp x29, x30, [sp], #0x30","ret"]
    expect(op,0x60,"mov w0, #1",*epilogue,"mov w0, #1","ret","mov w0, wzr",*epilogue)
    args=(solver,op,pc,0x4c,0x38,0x60,0x7c,"x19",WIDTH)
    verified,visited=lower.compare(*args)
    need(verified=="unsat","transition")
    controls=[]
    for label,mutation in [("zero_progress_as_success",(0x50,"cbz",f"x1, #{pc+0x60:#x}")),
                           ("finish_early",(0x5c,"b.hs",f"#{pc+0x38:#x}")),
                           ("drop_previous_progress",(0x54,"add","x22, x1, #0"))]:
        result,_=lower.compare(*args,mutation)
        need(result=="sat",label);controls.append(label)
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        runner=lower.arm.vectors.build_linked_runner(client,work,clang,lld,{"reader":elf.layout["reader"]},(HERE/"adapter.S").read_text(),sha(client))
        rows=exercise(runner,qemu,work,json.loads(capture_path.read_bytes())["capture"])
    need(all(sha(ROOT/p)==h for p,h in pins.items()),"changed input")
    return dict(client=identity,reader=elf.layout["reader"],caller=hex(0x38933c),solver_sha256=sha(solver),
        decoded_transition_instructions=visited,rejected_changes=controls,guest=rows,inputs_sha256=pins)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--client",type=Path,default=ROOT/"target/padded-arm64/nitro-client")
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--clang",default="clang-19");p.add_argument("--qemu",default="qemu-aarch64")
    p.add_argument("--lld",default=str(ROOT/".tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"))
    a=p.parse_args();print(json.dumps(check(a.client,a.solver,a.clang,a.lld,a.qemu),indent=2,sort_keys=True))
