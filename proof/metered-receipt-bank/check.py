"""Verify the addressed receipt bank, its stopped resource accounting and native fixture."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import vectors
import hash_vectors

HERE=Path(__file__).resolve().parent
PREFIX="proof/metered-receipt-bank/"
PARENT="proof/public-response-receipt/evidence.json"
PIN="b3ccc8c4e039f20c903efaf1dfa5dee79a31e7485c2611677390551e3ffcb8f3"
MODS={"metered_receipt_bank":"bank.rs","receipt_bank_history":"history.rs","receipt_bank_source":"source.rs"}
CHANGES={
    "accept_duplicate_registration":("metered_receipt_bank","register",
        "if self.locate(k).is_some(){return false;}","if self.locate(k).is_some(){return true;}"),
    "revive_closed_slot":("metered_receipt_bank","run",
        "if self.stopped{return Reply::Ignored;}","if self.stopped{return Reply::Stopped;}"),
    "count_unconsumed_coalesced_tail":("metered_receipt_bank","run",
        "capture_facts::<D>(c);}Reply::Consumed(used)","capture_facts::<D>(c);}Reply::Consumed(input.len())"),
    "bill_every_retry_above_four":("metered_receipt_bank","cost_step",
        "=>x.sent<=4 && t>4","=>t>4"),
    "bill_unfinished_bodies_as_hash_input":("metered_receipt_bank","cost_step",
        "Cost::HashInput=>if x.hashed{x.body.len()}else{0}","Cost::HashInput=>x.body.len()"),
    "underpad_fifty_six_byte_message":("hash_work","boundaries","(n + 72) / 64","(n + 71) / 64"),
    "charge_unhashed_lane_padding":("metered_receipt_bank","lengths_from_bank",
        "if x.hashed {crate::hash_work::blocks(x.body.len())} else {0}","crate::hash_work::blocks(x.body.len())"),
    "omit_prior_batch_cost":("receipt_bank_history","batch",
        "spent(states.drop_last(),calls.drop_last(),results.drop_last(),m)+charged","charged"),
}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load_parent(root):
    receipt=root/PARENT
    assert sha(receipt)==PIN,"different capture theorem"
    base=receipt.parent
    record=json.loads(receipt.read_bytes())
    for name,digest in record["inputs_sha256"].items():
        assert sha(root/name)==digest,"different capture article "+name
    sys.path.insert(0,str(base))
    spec=importlib.util.spec_from_file_location("receipt_bank_parent",base/"check.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module,record

def stage(root,w,parent,light=False):
    if light:
        w.mkdir(exist_ok=True);entry=w/"lib.rs";src=w
        def excerpt(path,begin,end):
            text=path.read_text();i=text.index(begin);return text[i:text.index(end,i)]
        offer=excerpt(root/"tee/boundary/src/offer.rs","pub open spec fn word(","pub fn digest(")
        effects=excerpt(root/"tee/boundary/src/effects.rs","pub trait Hash {","/// Encrypt before")
        entry.write_text("extern crate alloc;\npub mod effects{use vstd::prelude::*;verus!{"+effects+"}}\n"+
                         "pub mod offer{use vstd::prelude::*;verus!{"+offer+"}}\npub mod online_receipt;\n")
        original=(root/PARENT).parent/"receipt.rs"
        s=original.read_text().split("/// The hash covers the response ciphertext body")[0]+"}\n"
        unused="#[cfg(verus_keep_ghost)]\nuse crate::{composition::Transport, effects, receipt_gate as gate, transcript::SourceReport};\n"
        assert s.count(unused)==1
        (src/"online_receipt.rs").write_text(s.replace(unused,""))
    else:
        w.mkdir(exist_ok=True);entry=parent.stage(root,w);src=entry.parent
    parent.retained_hash_call((src/"online_receipt.rs").read_text())
    with (src/"online_receipt.rs").open("a") as f:f.write((HERE/"facts.rs").read_text())
    for mod,name in MODS.items():
        if light and mod=="receipt_bank_source":continue
        shutil.copyfile(HERE/name,src/(mod+".rs"))
        with entry.open("a") as f:f.write("\npub mod "+mod+";\n")
    shutil.copyfile(HERE/"hash_work.rs",src/"hash_work.rs")
    with entry.open("a") as f:f.write("\npub mod hash_work;\n")
    with (src/"metered_receipt_bank.rs").open("a") as f:f.write((HERE/"bank_padding.rs").read_text())
    return entry

def call_sites(parent,src):
    # The hash trait specifies its output. Meter the call by inspecting the frozen
    # executable source as well, so an extra discarded evaluation cannot be hidden.
    parent.retained_hash_call((src/"online_receipt.rs").read_text())
    bank=(src/"metered_receipt_bank.rs").read_text();history=(src/"receipt_bank_history.rs").read_text()
    assert "sha256" not in bank+history
    for spelling in ("self.head.push(input)","self.head.open::<D>()","c.fragment::<D>(input)",
                     "c.extend::<D>(attempted,target)","self.rows[idx].run::<D>(cmd)"):
        assert bank.count(spelling)==1
    for spelling in ("bank.register(k)","bank.act(k,cmd)","dispatch(bank,call)"):
        assert history.count(spelling)==1

def execute(cmd,cwd):
    return subprocess.run([str(s) for s in cmd],cwd=cwd,text=True,capture_output=True,timeout=700)

def verify(v,entry,w,extra=None,control=None):
    flags=[v,"--crate-type","lib","--crate-name","confined_boundary","--num-threads","1","--rlimit","30","--triggers-mode","silent"]
    run=execute(flags+(extra or ["--no-cheating"])+[entry],w)
    log=run.stdout+run.stderr
    if control:
        reason=re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied[^\n]*|precondition not satisfied)",log,re.M)
        assert run.returncode and reason and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log) and not re.search(r"error\[E|resource limit|timed out|no function|internal error",log,re.I),control+"\n"+log
        return reason[1]
    ok=re.search(r"verification results:: (\d+) verified, 0 errors",log)
    assert run.returncode==0 and ok and ("--no-cheating" not in (extra or ["--no-cheating"]) or "partial verification" not in log),log
    return int(ok[1])

def native(parent,v,entry,w):
    rustc=parent.pinned_rustc()
    common=[rustc,"--edition=2021","-L","dependency="+str(v.parent)]
    library=w/"libreceipt_bank.rlib";exe=w/"bank-vectors"
    for cmd in (common+["--crate-type","lib","--crate-name","receipt_bank","--extern","vstd="+str(v.parent/"libvstd.rlib"),entry,"-o",library],
                common+["--extern","confined_boundary="+str(library),HERE/"runner.rs","-o",exe]):
        r=execute(cmd,w);assert r.returncode==0,r.stdout+r.stderr
    return vectors.check(exe)

def main():
    if not __debug__:raise SystemExit("Python assertion checks must be enabled")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=HERE.parents[1]);p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--write",action="store_true");a=p.parse_args();root=a.root.resolve()
    if not a.verus:p.error("pass --verus or set ZDR_VERUS")
    v=a.verus.resolve();parent,prior=load_parent(root)
    tree,_,_=parent.sources(root,v)
    assert tree==prior["production_boundary_tree_sha256"]
    with tempfile.TemporaryDirectory(prefix="metered-receipt-bank-") as d:
        w=Path(d)
        focused=stage(root,w/"focused",parent,True)
        call_sites(parent,focused.parent)
        focus=verify(v,focused,w)
        full=stage(root,w/"cold",parent)
        call_sites(parent,full.parent)
        count=verify(v,full,w)
        fixture=native(parent,v,full,w)
        failures={}
        for name,(mod,function,old,new) in CHANGES.items():
            path=focused.parent/(mod+".rs");text=path.read_text();assert text.count(old)==1,name
            path.write_text(text.replace(old,new))
            try:
                failures[name]=verify(v,focused,w,["--verify-only-module",mod,"--verify-function","*"+function],name)
            finally:path.write_text(text)
        source=focused.parent/"metered_receipt_bank.rs";old=source.read_text()
        assert old.count("let result=c.extend::<D>")==1
        source.write_text(old.replace("let result=c.extend::<D>","let _=D::sha256(&[]);let result=c.extend::<D>"))
        try:
            try:call_sites(parent,focused.parent)
            except AssertionError:failures["discarded_extra_hash"]="call-site guard rejected"
            else:raise AssertionError("accepted an unmetered hash call")
        finally:source.write_text(old)
    result={"schema":"metered-receipt-bank-v1","parents_sha256":{PARENT:PIN},"tools_sha256":prior["tools_sha256"],
            "images":prior["images"],"production_boundary_tree_sha256":tree,
            "focused_no_cheating":focus,"strict_full_boundary":count,"controls":failures,"executable":fixture,"sha256_padding":hash_vectors.verify(),
            "scope":{"key":["lifetime","attempt"],"mode":"one retained bank per observer execution",
                     "addresses_append_only":True,"same_hash_provider_for_all_rows":True,
                     "digest_calls_upper":"c","digest_input_bytes_upper":"min(b,61466*c)",
                     "sha256_blocks_upper":"min(961*P,(B+72*P)//64)","accepted_receipt_bytes_upper":"36*c","consumed_response_header_bytes_upper":"4*c",
                     "registration_cap_and_consumed_body_budget_required":True,"original_same_connection_cut_required":True,
                     "packet_advantage_terms_added":0,"deployment_caps_or_probability":None},
            "inputs_sha256":{PREFIX+n:sha(HERE/n) for n in ("facts.rs","bank.rs","source.rs","history.rs","runner.rs","vectors.py","hash_work.rs","hash_vectors.py","bank_padding.rs","check.py","README.md")}}
    wire=json.dumps(result,indent=2,sort_keys=True)+"\n";dest=HERE/"evidence.json"
    if a.write:dest.write_text(wire)
    else:assert dest.read_text()==wire,"receipt differs from replay"
    print(hashlib.sha256(wire.encode()).hexdigest())

if __name__=="__main__":main()
