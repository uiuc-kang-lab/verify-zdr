"""Check receiver cursor accounting against the original Raw, Header, Capture and Bank."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import socket_cases

HERE=Path(__file__).resolve().parent
LEAF="proof/received-byte-receipt-budget/"
BANK="proof/metered-receipt-bank/evidence.json"
PIN="656e9a87085b5744a0ad0d49e8ba0b7840b409a9c10b3f522947f9668f967f4a"
STREAM="tee/boundary/src/stream.rs"
ADAPTER="tee/nitro/src/protocol.rs"

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def bank_at(root):
    receipt=root/BANK
    assert sha(receipt)==PIN
    data=json.loads(receipt.read_bytes())
    for path,h in data["inputs_sha256"].items():
        assert sha(root/path)==h,path
    sys.path.insert(0,str(receipt.parent))
    spec=importlib.util.spec_from_file_location("received_budget_bank",receipt.parent/"check.py")
    bank=importlib.util.module_from_spec(spec);spec.loader.exec_module(bank)
    parent,prior=bank.load_parent(root)
    return bank,parent,data

def stage(root,w,bank,parent):
    entry=bank.stage(root,w,parent,light=True)
    for name,src in (("online_receipt","remaining.rs"),("metered_receipt_bank","demand.rs")):
        with (w/(name+".rs")).open("a") as f:f.write((HERE/src).read_text())
    src=(root/STREAM).read_text()
    raw=src[src.index("#[derive(Debug"):src.index("/// No termination claim:")]
    (w/"stream.rs").write_text("use vstd::prelude::*;\nverus!{\n"+raw+"}\n")
    (w/"receiver.rs").write_bytes((HERE/"receiver.rs").read_bytes())
    with entry.open("a") as f:f.write("pub mod stream; pub mod receiver;\n")
    return entry

SOCKET="proof/paired-socket-prefix-projection/evidence.json"
SOCKET_PIN="56314da51856af23fb5728507a51990b5bcaa215743d159c5924b2b3ec4a302e"
SOURCE_PINS={ADAPTER:"f3c161acce575821b6b4594ec047907794a9868a7a215690dcc86de18ff60ab6",
             STREAM:"0ec80120950aadbdde7a5a42f95d808c764f32748f7d7902c3b6af3c5e645875"}
def compile_socket(root,w,v,entry,parent):
    rustc=parent.pinned_rustc()
    pre=[str(rustc),"--edition=2021","-L","dependency="+str(v.parent)]
    lib=w/"libreceived_budget.rlib";exe=w/"socket-cases"
    # The runner uses the selected program's ordinary one-read adapter.
    src=(root/ADAPTER).read_text()
    adapter=src[src.index("struct StreamIo<"):src.index("struct ReceiptHash;")]
    assert "fn read_once(&mut self,bytes:&mut[u8])->Step { io_step(self.0.read(bytes)) }" in adapter
    request=src[src.index("let (code,n)=effects::request"):]
    assert request.startswith("let (code,n)=effects::request::<_,_,ReceiptHash>(&mut Checked::new(StreamIo(stream))")
    (w/"stream_adapter.rs").write_text(adapter)
    (w/"runner.rs").write_bytes((HERE/"runner.rs").read_bytes())
    for command in (pre+["--crate-type","lib","--crate-name","confined_boundary","--extern","vstd="+str(v.parent/"libvstd.rlib"),
                       str(entry),"-o",str(lib)],
                    pre+["--extern","confined_boundary="+str(lib),str(w/"runner.rs"),"-o",str(exe)]):
        p=subprocess.run(command,cwd=w,text=True,capture_output=True,timeout=100)
        assert p.returncode==0,p.stderr
    return exe
def call_site(w):
    s=(w/"receiver.rs").read_text()
    assert s.count("read_once(")==1
    assert s.count("self.streams[i].io.read_once(&mut scratch[..cap])")==1
    assert s.count("let reply=self.bank.act(k,cmd);")==1
def controls(bank,v,entry):
    w=entry.parent;fail={}
    mutations=[
        ("foreign_read_handle","receiver","pump","let step=self.streams[i].io.read_once","let step=self.streams[0].io.read_once"),
        ("read_beyond_frame_demand","receiver","pump","&mut scratch[..cap]","&mut scratch[..]"),
        ("drop_last_returned_octet","receiver","pump","let part=&scratch[..n];","let part=&scratch[..n-1];"),
        ("skip_interrupted_partial_eof","receiver","pump","Step::Progress(0)|Step::Failed=>{self.bank.act(k,Input::Stop);}","Step::Progress(0)|Step::Failed=>{},"),
        ("consume_more_on_closed_prefix","metered_receipt_bank","demand","if lane.stopped {return Demand::Done;}","if lane.stopped {return Demand::Header(1);}"),
        ("charge_prior_received_bytes","receiver","ledger","network(ports.drop_last())+(p.io.received().len()-p.base@.len()) as nat",
                     "network(ports.drop_last())+p.io.received().len()"),
        ("overstate_bytes_per_compression","receiver","one_frame","ensures 30*crate::hash_work::blocks(n)<=n+4",
                     "ensures 31*crate::hash_work::blocks(n)<=n+4"),
        ("charge_baseline_on_first_read","receiver","pump","final(self).returned()==old(self).returned()+match notice",
                     "final(self).returned()==old(self).returned()+1+match notice"),
        ("raise_minimum_paid_frame","receiver","budget","p<=r/30 && p<=self.count()","p<=r/31 && p<=self.count()"),
    ]
    for name,mod,fn,old,new in mutations:
        path=w/(mod+".rs");src=path.read_text();assert src.count(old)==1,(name,src.count(old))
        try:
            path.write_text(src.replace(old,new))
            fail[name]=bank.verify(v,entry,w,["--verify-only-module",mod,"--verify-function","*"+fn],name)
        finally:path.write_text(src)
    path=w/"receiver.rs";src=path.read_text();before="let step=self.streams[i].io.read_once"
    try:
        path.write_text(src.replace(before,"let _=self.streams[i].io.read_once(&mut []); "+before))
        try:call_site(w)
        except AssertionError:fail["hidden_additional_read"]="call-site check rejected"
        else:raise AssertionError("accepted extra read")
    finally:path.write_text(src)
    return fail
def main():
    if not __debug__:raise SystemExit("Python assertions required")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    p.add_argument("--dev",action="store_true")
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    root=a.root.resolve();v=a.verus.resolve()
    bank,parent,data=bank_at(root)
    with tempfile.TemporaryDirectory(prefix="received-budget-") as tmp:
        w=Path(tmp);entry=stage(root,w,bank,parent)
        count=bank.verify(v,entry,w)
        print(count,flush=True)
        if a.dev:return
        assert all(sha(root/n)==h for n,h in SOURCE_PINS.items())
        assert sha(root/SOCKET)==SOCKET_PIN
        tree,_,archive=parent.sources(root,v)
        assert tree==data["production_boundary_tree_sha256"] and data["images"]["client_sha256"]==archive["native_client_sha256"]
        call_site(w);bank.call_sites(parent,w)
        exe=compile_socket(root,w,v,entry,parent)
        runtime=socket_cases.check(root,exe,archive)
        failures=controls(bank,v,entry)
    result={"schema":"received-byte-receipt-budget-v1","parents_sha256":{BANK:PIN,SOCKET:SOCKET_PIN},
        "production_boundary_tree_sha256":tree,"images":data["images"],"tools_sha256":data["tools_sha256"],
        "strict_no_cheating":count,"controls":failures,"executable":runtime,
        "scope":{"wire_quantity":"sum of positive response-phase read_once returns since per-address enrollment",
                 "header_bytes_plus_body_bytes":"R","digest_calls_upper":"min(c,R//30)","digest_input_bytes_upper":"min(R-4*P,61466*c)",
                 "compression_blocks_upper":"min(961*P,(R+68*P)//64,R//30)","receipt_bytes_upper":"min(36*c,(6*R)//5)",
                 "phase":"post-request response","same_addressed_native_read_contract_required":True,
                 "global_delivery_budget_or_native_time":None,"primitive_advantages":None,"packet_advantage_terms_added":0},
        "inputs_sha256":{**SOURCE_PINS,**{LEAF+n:sha(HERE/n) for n in
            ("check.py","socket_cases.py","remaining.rs","demand.rs","receiver.rs","runner.rs","README.md")}}}
    wire=json.dumps(result,indent=2,sort_keys=True)+"\n";dest=HERE/"evidence.json"
    if a.write:dest.write_text(wire)
    else:assert dest.read_text()==wire,"receipt changed"
    print(hashlib.sha256(wire.encode()).hexdigest())
if __name__=="__main__":main()
