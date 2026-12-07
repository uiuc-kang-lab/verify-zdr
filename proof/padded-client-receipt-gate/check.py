"""Qualify the selected client's return gate and both receipt-write loops on AArch64."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
LOWER = PROOF / "padded-service-request-read"
sys.path.insert(0, str(LOWER))
spec = importlib.util.spec_from_file_location("service_reader", LOWER / "check.py")
lower = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lower)
need, expect, sha = lower.need, lower.expect, lower.sha


def graph(ops, pc, start=0, cut=None):
    reached = set()
    todo = [start]
    while todo:
        x = todo.pop()
        if x in reached:
            continue
        reached.add(x)
        op, arg = ops[x]
        need(op not in ("br", "blr", "braa", "brab"), "unresolved control transfer")
        edges = []
        if op == "b" or op.startswith("b.") or op in ("cbz", "cbnz", "tbnz", "tbz"):
            edges.append(int(arg.split("#")[-1], 0)-pc)
        if op not in ("b", "ret"):
            edges.append(x+4)
        for y in edges:
            need(y in ops, (hex(pc+x), "branch outside symbol"))
            if (x, y) != cut:
                todo.append(y)
    return reached


def gates(elf, ops, mutate=None):
    pc = elf.images["deliver"][0]
    code = dict(ops)
    if mutate is not None:
        code[mutate[0]] = mutate[1:]
    def at(address, *rows):
        expect(code, address-pc, *rows)
    # Register custody. x24/x27 hold the framed ciphertext pointer/length,
    # x21/x19 the AEAD scratch, and x22/x20 the separate release destination.
    at(0x38331c, "ldr x8, [x2]", "ldp x22, x20, [x29, #0x60]", "mov x19, x7", "mov x21, x6",
       "mov x27, x5", "mov x24, x4", "mov w25, w3", "mov x23, x1", "mov x26, x0",
       "stur x8, [sp, #0x11]", "mov w8, #1", "strb w8, [sp, #0x10]")
    at(0x38334c, "cbz x7, #0x383360", "mov x0, x21", "mov w1, wzr", "mov x2, x19")
    at(0x383360, "cbz x20, #0x383374", "mov x0, x22", "mov w1, wzr", "mov x2, x20")
    at(0x383374, "mov w8, #-0xf001", "add w8, w25, w8", "cmn w8, #0xf, lsl #12",
       "b.lo #0x3834a4", "add w8, w25, #0xe", "sub x9, x8, #4", "cmp x20, x9", "add x9, x8, #0x14",
       "ccmp x19, x8, #0, hs", "ccmp x27, x9, #0, eq", "b.ne #0x3834a4", "ldr w8, [x24]",
       "add x9, x19, #0x10", "rev w8, w8", "cmp x9, x8", "b.ne #0x3834a4")
    at(0x3833b4, "ldrb w9, [x26, #0x121]", "mov w8, #1", "strb w8, [x26, #0x121]", "tbnz w9, #0, #0x383480",
       "ldrb w9, [x26, #0x122]", "tbnz w9, #0, #0x383480", "sub x27, x27, #4", "add x0, x26, #0x80",
       "add x1, x26, #0x20", "add x3, x29, #0x1f", "add x5, x24, #4", "mov x2, xzr", "mov x4, xzr",
       "mov x6, x27", "mov x7, x21", "str x19, [sp]")
    at(0x3833f8, "tbz w0, #0, #0x38347c", "cmp x1, x19", "b.ne #0x383494", "add x0, sp, #0x10",
       "mov w1, w25", "mov x2, x21", "mov x3, x19", "mov x4, x22", "mov x5, x20")
    at(0x383420, "mov x26, x0", "mov x25, x1", "mov x0, x21", "mov w1, wzr", "mov x2, x19")
    at(0x383438, "tbz w26, #0, #0x3834a4", "add x8, sp, #0x10", "add x0, x24, #4", "mov x1, x27")
    at(0x38344c, "add x1, sp, #0x10", "mov x0, x23", "mov w2, #0x20", "mov w3, #0x20")
    at(0x383460, "mov w8, #0xff", "bics wzr, w8, w0", "b.eq #0x3834cc", "mov x0, x22",
       "mov w1, wzr", "mov x2, x20", "b #0x3834a0")
    at(0x38347c, "mov w8, #1", "add x0, x26, #0x80", "mov x1, x21", "mov x2, x19", "strb w8, [x26, #0x122]")
    at(0x383494, "mov x0, x21", "mov w1, wzr", "mov x2, x19")
    at(0x3834a4, "mov x0, xzr", "mov x1, x25", "ldp x20, x19, [sp, #0x80]", "ldr x27, [sp, #0x40]",
       "ldp x22, x21, [sp, #0x70]", "ldp x24, x23, [sp, #0x60]", "ldp x26, x25, [sp, #0x50]",
       "ldp x29, x30, [sp, #0x30]", "add sp, sp, #0x90", "ret")
    at(0x3834cc, "mov w0, #1", "b #0x3834a8")
    # Every path to Some crosses each success edge, with ordinary returning callees.
    edges = [(0x383380,0x383384), (0x38339c,0x3833a0),(0x3833b0,0x3833b4),
             (0x3833c0,0x3833c4),(0x3833c8,0x3833cc),(0x3833f8,0x3833fc),
             (0x383400,0x383404),(0x383438,0x38343c),(0x383468,0x3834cc)]
    need(0x3834cc-pc in graph(code,pc), "missing Some")
    for u, v in edges:
        need(0x3834cc-pc not in graph(code,pc,cut=(u-pc,v-pc)), hex(u))
    after_failure = graph(code,pc,start=0x38346c-pc)
    need({0x3834a0-pc,0x3834a4-pc,0x3834c8-pc} <= after_failure and
         0x3834cc-pc not in after_failure, "write failure bypasses wipe")
    return len(edges)


def check(client, solver, clang, lld, qemu):
    inputs = [HERE/"check.py", HERE/"adapter.S", LOWER/"loop.py", LOWER/"check.py", PROOF/"padded-entropy-provider/check.py",
              PROOF/"padded-arm64/request.in", PROOF/"padded-delivery-receipt/receipt.rs",
              PROOF/"padded-channel-operations/operations.rs", PROOF/"client-entropy/vectors.py", ROOT/"experiments/static-sha256/check_primitive_vectors.py",
              ROOT/"experiments/static-sha256/check_integration.py", ROOT/"tee/boundary/src/stream.rs"]
    receipts = [PROOF / d / file for d,file in [
        ("padded-arm64","evidence.json"),("padded-arm64-observation","evidence.json"),
        ("padded-service-request-read","evidence.json"),("padded-delivery-receipt","evidence.json"),
        ("padded-session-replay","evidence.json")]]
    for receipt in receipts:
        data=json.loads(receipt.read_bytes())
        for path, pin in data.get("inputs_sha256",data.get("source_sha256")).items():
            need(sha(ROOT / path)==pin,path)
    inputs += receipts
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    identity=json.loads(receipts[0].read_bytes())["artifacts"]["nitro-client"]
    need(sha(client)==identity["sha256"] and client.stat().st_size==identity["bytes"],"different candidate")
    need(sha(solver)==json.loads(receipts[2].read_bytes())["solver_sha256"],"solver identity")
    elf=lower.arm.Elf(client)
    names={key:lower.unique(elf,frag,qual) for key,frag,qual in [
        ("deliver","confined_boundary::receipt::deliver::","TcpStream"),("request","confined_nitro::protocol::request::","TcpStream"),
        ("writer","confined_boundary::effects::write_frame::","TcpStream"),("hash","<confined_nitro::protocol::ReceiptHash","sha256"),
        ("unpack","confined_boundary::operations::unpack",""),("tcp","<std::net::tcp::TcpStream as core::io::write::Write>","::write"),
        ("open","<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>","::open")]}
    for label,name in names.items():
        if label != "tcp":
            elf.bind(label,name)
            continue
        # LLVM coalesced TcpStream::write and UdpSocket::send at this address.
        pc,size=elf.names[name]
        raw=[symbol for symbol,loc in elf.symbols.items() if loc==(pc,size) and "TcpStream" in symbol]
        need(len(raw)==1,"TCP symbol alias")
        code=lower.arm.rng.integration.native.elf._linked_data(elf.data,pc,size,5)
        elf.layout[label]=dict(symbol=raw[0],pc=hex(pc),bytes=size,sha256=hashlib.sha256(code).hexdigest())
        elf.images[label]=(pc,code)
    d=elf.ops("deliver");pc=elf.images["deliver"][0]
    for label in ("deliver","writer","request","unpack"):
        need(4*len(elf.ops(label))==elf.layout[label]["bytes"],"incomplete decode")
    need(pc==0x3832fc,"different delivery entry")
    elf.targets("deliver",{a-pc:n for a,n in [
        (0x38335c,"memset"),(0x383370,"memset"),(0x3833f4,names["open"]),(0x38341c,names["unpack"]),
        (0x383434,"memset"),(0x383448,names["hash"]),(0x38345c,names["writer"]),
        (0x383490,lower.unique(elf,"<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>","::wipe")),
        (0x3834a0,"memset")]})
    import capstone
    need(capstone.__version__==json.loads(receipts[1].read_bytes())["capstone"],"different instruction decoder")
    gate_count=gates(elf,d)
    req=elf.ops("request");rpc=elf.images["request"][0]
    elf.targets("request",{0x38938c-rpc:names["deliver"],0x3893f8-rpc:"memcpy",
        0x389408-rpc:"<confined_tee::channel::Response>::from_adapter_parts"})
    expect(req,0x38938c-rpc+4,"cmp x0, #1","b.ne #0x389628","cmp x27, #9","b.ls #0x389814","ldrb w8, [x26, #9]")
    expect(req,0x3893ec-rpc,"ldr x0, [sp, #0x1f8]","mov x1, x26","mov x2, x19")
    need(0x3893f8-rpc not in graph(req,rpc,start=0x389628-rpc),"failure reaches release copy")
    u=elf.ops("unpack");up=elf.images["unpack"][0]
    # The response arm checks all eight enrolled ID bytes before the sole private copy.
    expect(u,0x5200a4-up,"ldrb w10, [x0]","cbz w10, #0x520168","sub x10, x1, #0xa","cmp x10, w8, uxtw",
           "ccmp w1, #0xa, #0, ls","b.lo #0x520094","ldurb w8, [x2, #4]","cmp w8, #2","b.ne #0x520094",
           "ldrb w8, [x2, #0xd]","cmp w8, #3","b.hi #0x520094","mov w10, #0xa000000","cmp w9, w10",
           "b.eq #0x5200e4","cbnz w8, #0x520094")
    expect(u,0x520094-up,"mov x0, xzr","ldr x19, [sp, #0x10]","ldp x29, x30, [sp], #0x20","ret")
    for i in range(8):
        adr=0x5200e4+16*i
        branch="b.eq #0x520184" if i==7 else "b.ne #0x520094"
        disp=lambda reg,n: "["+reg+", #"+(hex(n) if n>=10 else str(n))+"]"
        expect(u,adr-up,"ldrb w8, "+disp("x2",5+i),"ldrb w9, "+disp("x0",1+i),"cmp w8, w9",branch)
    expect(u,0x520190-up,"ldrb w9, [x2, x8]","cbnz w9, #0x520094","add x8, x8, #1","cmp x8, x3","b.lo #0x520190",
           "mov x19, x1","cmp x5, x1","b.lo #0x5201d4","add x1, x2, #4","mov x0, x4","mov x2, x19")
    elf.targets("unpack",{a-up:n for a,n in [(0x5201bc,"memcpy"),
        (0x5201e8,"core::slice::index::slice_index_fail"),(0x5201fc,"core::panicking::panic_bounds_check"),
        (0x520210,"core::panicking::panic_bounds_check"),(0x520224,"core::panicking::panic_bounds_check"),
        (0x520238,"core::panicking::panic_bounds_check")]})
    need([up+k for k,(op,_) in u.items() if op in ("bl","blr")]==
         [0x5201bc,0x5201e8,0x5201fc,0x520210,0x520224,0x520238],"unclassified unpack call")
    need([(op,arg) for op,arg in u.values() if op.startswith("st")]==
        [("stp","x29, x30, [sp, #-0x20]!"),("str","x19, [sp, #0x10]")],"unpack writes outside sole copy")
    need([up+k for k,(op,_) in u.items() if op=="ret"]==[0x5200a0,0x5201d0],"unexpected unpack return")
    expect(u,0x5201c0-up,"mov x1, x19","mov w0, #1")
    w=elf.ops("writer");wp=elf.images["writer"][0]
    expect(w,0,"sub x8, x2, #1","cmp x8, x3","and x8, x2, #0xffffffff00000000","ccmp x8, #0, #0, lo",
        "b.eq #0x38a074","mov w0, #4","ret")
    expect(w,0x34,"mov x19, x2","ldr x21, [x0]","mov x20, x1","mov x22, xzr","rev w8, w19","mov w23, #4",
           "sub x24, x29, #4","stur w8, [x29, #-4]","b #0x38a0c0")
    expect(w,0x68,"add x1, x24, x22","sub x2, x23, x22","mov x0, x21")
    expect(w,0x90,"cbz x19, #0x38a12c","mov x22, xzr","b #0x38a104")
    expect(w,0xac,"add x1, x20, x22","sub x2, x19, x22","mov x0, x21")
    expect(w,0xd4,"mov w0, #0xff");expect(w,0xf0,"mov w0, #3")
    elf.targets("writer",{0x74:names["tcp"],0x78:lower.STEP,0xb8:names["tcp"],0xbc:lower.STEP})
    need([o for o,(op,_) in w.items() if op in ("bl","blr")]==[0x74,0x78,0xb8,0xbc],
         "unexpected writer calls/flush implementation")
    elf.targets("tcp",{0x14:"send"})
    expect(elf.ops("tcp"),0xc,"ldr w0, [x0]","mov w3, #0x4000")
    loops={};controls=[]
    for label,start,retry,done,reg,size in [("header",0x7c,0x68,0x90,"x23",4),("digest",0xc0,0xac,0xd4,"x19",32)]:
        res,n=lower.compare(solver,w,wp,start,retry,done,0xf0,reg,size)
        need(res=="unsat",label);loops[label]={"decoded_instructions":n,"bytes":size}
        bad,_=lower.compare(solver,w,wp,start,retry,done,0xf0,reg,size,(start+4,"cbz",f"x1, #{wp+done:#x}"))
        need(bad=="sat","accepted zero progress");controls.append(label+"_treat_zero_as_complete")
    for label,site,op,arg in [("hash_plaintext",0x383440,"mov","x0, x22"),("accept_failed_writer",0x383468,"b.ne","#0x3834cc"),
                              ("skip_release_wipe",0x383478,"b","#0x3834a4")]:
        try:gates(elf,d,(site-pc,op,arg))
        except ValueError:controls.append(label)
        else:raise ValueError(label)
    cases=[]
    with tempfile.TemporaryDirectory() as tmp:
        runner=lower.arm.vectors.build_linked_runner(client,Path(tmp),clang,lld,{k:elf.layout[k] for k in ("writer","hash","unpack")},(HERE/"adapter.S").read_text(),sha(client))
        for length,fd in [(31,0),(61470,0),(61470,-1)]:
            body=bytes((j*11+3)%256 for j in range(length))
            digest=hashlib.sha256(body).digest()
            tx,rx=socket.socketpair()
            with tx,rx:
                tx.sendall(struct.pack("<iI",fd,length)+body);tx.shutdown(socket.SHUT_WR)
                run=subprocess.run([qemu,str(runner)],stdin=rx,capture_output=True,timeout=20)
                need(run.returncode==0 and len(run.stdout)==36,(run.returncode,run.stderr))
                status,=struct.unpack("<I",run.stdout[:4]);need(status==(255 if fd==0 else 3) and run.stdout[4:]==digest,"linked hash or return")
                rx.close();tx.settimeout(3)
                with tx.makefile("rb") as stream:wire=stream.read()
                need(wire==(struct.pack(">I",32)+digest if fd==0 else b""),"different socket bytes")
                cases.append(dict(ciphertext_bytes=length,descriptor="socket" if fd==0 else "invalid",status=status,wire_bytes=len(wire)))
        ok=bytes([2])+bytes(8)+bytes([0])+b"Y"
        err=bytes([2])+bytes(8)+bytes([1])
        packed=lambda raw: (struct.pack(">I",len(raw))+raw).ljust(20,b"\0")
        unpack_cases=[]
        for label,body,wanted in [
                ("original_id",packed(ok),ok),("empty_error",packed(err),err),
                ("different_id",packed(ok[:1]+bytes([1])+ok[2:]),None),
                ("nonzero_padding",packed(ok)[:-1]+b"!",None),
                ("error_with_body",packed(ok[:9]+bytes([1])+ok[10:]),None)]:
            run=subprocess.run([qemu,str(runner)],input=struct.pack("<iI",2,len(body))+body,
                               capture_output=True,timeout=20)
            expected=struct.pack("<II",int(wanted is not None),len(wanted or b""))+(wanted or b"").ljust(16,b"\0")
            need(run.returncode==0 and run.stdout==expected,(label,run.stdout,run.stderr))
            unpack_cases.append(label)
    need(pins=={str(p.relative_to(ROOT)):sha(p) for p in inputs},"changed source")
    return {"client":identity,"capstone":capstone.__version__,"symbols":elf.layout,"solver_sha256":sha(solver),"loops":loops,"necessary_success_edges":gate_count,
            "rejected_changes":controls,"linked_hash_writer":cases,"linked_unpack":unpack_cases,"inputs_sha256":pins}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--client",type=Path,default=ROOT/"target/padded-arm64/nitro-client")
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--clang",default="clang-19");p.add_argument("--qemu",default="qemu-aarch64")
    p.add_argument("--lld",default=str(ROOT/".tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"))
    a=p.parse_args();print(json.dumps(check(a.client,a.solver,a.clang,a.lld,a.qemu),indent=2,sort_keys=True))
