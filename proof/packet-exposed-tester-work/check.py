"""Replay the one-encryption ChaCha distinguisher and its signed work budgets."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import estimate_work as e
import fixtures

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-exposed-tester-work/"
BLIND="proof/packet-blind-integrity/evidence.json"
PARENTS={e.ROOT:e.EXPOSED,e.GUARD:e.GUARD_SHA,BLIND:"dbdf19b99744b6a400390bc84c63a3bdb7a628583ea75a773f3f95a9757229a0"}
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
WORKLOAD="proof/packet-resource-frontier/metered-example.json"
MUTATIONS={
    "reuse_zero_for_payload":("blocks","let ctr=1+i/64;","let ctr=i/64;"),
    "duplicate_low_pad":("blocks","s[i]=v[i+16];","s[i]=v[i];"),
    "count_replay_as_block_call":("work","Op::Novel(c,_,_)=>seq![(c.nonce,0u32)],_=>Seq::empty()",
        "Op::Novel(c,_,_)=>seq![(c.nonce,0u32)],Op::Replay(r)=>seq![(r.output.nonce,0u32)],_=>Seq::empty()"),
    "omit_poly1305_length_block":("work","{(a+15)/16+(n+15)/16+1}","{(a+15)/16+(n+15)/16}"),
    "omit_plaintext_xor":("blocks","let v=plain[i]^block[j];","let v=block[j];"),
    "waive_replay_output_cost":("work","Class::Replay=>match m{Metric::LookupBytes=>28+u.ad+u.body,Metric::ReplayReturn=>u.plain,_=>0}",
        "Class::Replay=>match m{Metric::LookupBytes=>28+u.ad+u.body,Metric::ReplayReturn=>0,_=>0}"),
}


def command(cmd,work):
    return subprocess.run([str(x) for x in cmd],cwd=work,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,text=True)


def stage(root,w):
    parents={}
    for name,expected in PARENTS.items():
        e.require(e.sha(root/name)==expected,"different parent "+name)
        parents[name]=json.loads((root/name).read_bytes())
    for rec in parents.values():
        e.require(rec["selected_game_sha256"]==GAME,"different signed process")
        for name,digest in rec["inputs_sha256"].items():
            e.require(e.sha(root/name)==digest,"different predecessor source "+name)
    blind_dir=root/Path(BLIND).parent
    sys.path.insert(0,str(blind_dir))
    base=e.load("packet_blind_parent",blind_dir/"check.py")
    traffic=base.TRAFFIC
    e.require(e.sha(root/traffic)==parents[BLIND]["source_domain"]["input_files"][traffic],"different numerical transport")
    excerpt=base.stage(root,w)
    e.require(excerpt==parents[BLIND]["staged_numeric_excerpt_sha256"],"changed numerical excerpt")
    with (w/"zero.rs").open("a") as f:f.write((HERE/"source.rs").read_text())
    with (w/"lib.rs").open("a") as f:
        for name,src in (("observer",root/Path(e.ROOT).parent),("blocks",HERE),("work",HERE),("test_table",HERE)):
            shutil.copyfile(src/(name+".rs"),w/(name+".rs"));f.write("pub mod "+name+";\n")
    return parents


def verify(root,w,v,rustc,broken=None):
    cmd=[v,"--no-cheating","--num-threads","1","--rlimit","25","--triggers-mode","silent",
         "--crate-type","lib","--crate-name","exposed_meter"]
    if not broken:cmd+=["--compile"]
    p=command(cmd+["lib.rs"],w)
    if broken:
        e.require(p.returncode!=0 and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout)
                  and any(x in p.stdout for x in ("assertion failed","precondition not satisfied","postcondition not satisfied","invariant not satisfied"))
                  and "resource limit" not in p.stdout and "timed out" not in p.stdout,"invalid semantic control "+broken+"\n"+p.stdout)
        return
    m=re.search(r"verification results:: (\d+) verified, 0 errors",p.stdout)
    e.require(p.returncode==0 and m,"strict positive replay failed\n"+p.stdout)
    run=command([rustc,"--edition=2021","-L","dependency="+str(v.parent),"--extern",
                 "exposed_meter="+str(w/"libexposed_meter.rlib"),"-o",w/"vectors",HERE/"vectors.rs"],w)
    e.require(run.returncode==0,"fixture failed to compile\n"+run.stdout)
    run=command([w/"vectors"],w)
    e.require(run.returncode==0,"fixture failed\n"+run.stdout)
    native=json.loads(run.stdout)
    e.require(native==[[n,1+(n+63)//64] for n in (0,1,63,64,65,128,129,16401,61450)],"Rust fixture lost a counter boundary")
    return int(m[1]),native


def replay(root,w,v,rustc):
    tester=e.load("exposed_work_tester",HERE/"tester.py")
    parents=stage(root,w)
    tools={name:e.sha(v.parent/name) for name in ("verus","rust_verify","z3","vstd.vir")}
    e.require(all(r["tools_sha256"]==tools for r in parents.values()),"wrong verifier")
    count,rust=verify(root,w,v,rustc)
    for label,(name,original,changed) in MUTATIONS.items():
        p=w/(name+".rs");old=p.read_text()
        e.require(old.count(original)==1,"ambiguous mutation "+label)
        p.write_text(old.replace(original,changed))
        try:verify(root,w,v,rustc,label)
        finally:p.write_text(old)
    e.require(e.sha(root/WORKLOAD)=="515278d9a08f83bf7d90b729712e63c50b2f3cfe4ae93af32298d8a4ddf15a85","different metered workload")
    workload=json.loads((root/WORKLOAD).read_bytes())
    source=e.report(root,workload,"source_sized");provider=e.report(root,workload,"provider_sized")
    expected={"fixed":18,"turn":66,"seal":18,"open":30,"zero":48,"stream":4872,"xor":311404,"mac":39048,
              "auth_bytes":623832,"compare_tag":30,"lookup_bytes":312948,"seal_return":311692,"replay_return":311404}
    e.require(source["weighted_coordinate_caps"]==expected,"different signed application work vector")
    return {"schema":"packet-exposed-tester-work-v1","selected_game_sha256":GAME,"parents_sha256":PARENTS,
            "tools_sha256":tools,"strict_verus_obligations":count,"verus_controls":sorted(MUTATIONS),
            "scope":{"per_key_encryption_cap":1,"full_block_bytes":64,"nonce_bits":96,"counter_bits":32,
                     "one_table_for_auth_and_payload":True,"first_hit_stops":True,"exact_replay_returns_saved_plaintext":True,
                     "timing_rate_certificate":None,"deployment_workload_or_primitive_advantages":None},
            "worked":{"metered_workload_sha256":e.sha(root/WORKLOAD),"source_sized":source,"provider_sized":provider,
                      "illustrative_branch_pricing":fixtures.prices(source,provider),
                      "illustrative_combined_signed_times":fixtures.combined_times(root,workload)},
            "fixtures":{"rust_payload_lengths_and_total_queries":rust,"rfc8439":fixtures.rfc(tester),
                        "replay_and_novel_saturation":fixtures.endpoints(source,tester)},
            "input_controls":["different_work_domain","missing_rate","negative_cost","boolean_cost","inexact_cost"],
            "inputs_sha256":{PREFIX+n:e.sha(HERE/n) for n in ("blocks.rs","work.rs","source.rs","vectors.rs","test_table.rs","tester.py",
                                                              "fixtures.py","estimate_work.py","check.py","README.md")}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--rustc",default="rustc");p.add_argument("--write",action="store_true")
    a=p.parse_args();e.require(a.verus is not None,"pass --verus or set ZDR_VERUS")
    with tempfile.TemporaryDirectory(prefix="exposed-tester-work-") as d:
        data=replay(a.sources.resolve(),Path(d),a.verus.resolve(),a.rustc)
    encoded=json.dumps(data,indent=2,sort_keys=True)+"\n";dest=HERE/"evidence.json"
    if a.write:dest.write_text(encoded)
    else:e.require(dest.read_text()==encoded,"receipt differs from replay")
    print(sha256(encoded.encode()).hexdigest())


if __name__=="__main__":main()
