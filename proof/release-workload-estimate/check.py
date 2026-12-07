"""Replay the selected dispatch, the online cap, the release inputs and ordinary application."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import application_workload as e
import fixtures as cases
from population import ARMS, SETUP, TRAFFIC

HERE=Path(__file__).resolve().parent
ARTICLE="proof/release-workload-estimate/"
BASE="933e73703aeeaf98eb89aea757964583dce63365"


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def verify(root,v,rustc,w):
    source=root/"proof/packet-uniform-size-guard"
    sr=e.read(source/"evidence.json")
    tools={k:sha(v.parent/k) for k in sr["tools_sha256"]}
    e.need(tools==sr["tools_sha256"],"different Verus toolchain")
    stage=e.module("workload_guard_stage",source/"stage_guard.py")
    entry=stage.guarded(w,root)
    # The parent selected this exact generated crate and its two adjacent modules.
    original=entry.read_bytes()
    st=entry.parent
    dependencies={p.name:sha(p) for p in st.iterdir() if p.is_file()}
    shutil.copyfile(HERE/"guard.rs",st/"meter.rs")
    insertion=original+b"\npub mod meter;\n"
    dispatch=(HERE/"dispatch.rs").read_text()
    entry.write_bytes(insertion+dispatch.encode())
    def run(path,args,negative=False):
        c=[str(v),"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--rlimit","50",
           "--out-dir",str(w),*args,str(path)]
        result=subprocess.run(c,cwd=w,capture_output=True,text=True)
        log=result.stdout+result.stderr
        if negative:
            e.need(result.returncode and re.search("postcondition not satisfied|assertion failed|precondition not satisfied",log) and
                   not re.search("error\\[E|resource limit|timed out",log),"mutation failed for unintended reason: "+log[-1500:])
            return
        m=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
        e.need(result.returncode==0 and m,"strict selected dispatch failed: "+log[-2700:])
        return int(m.group(1))
    verified=run(entry,["--no-cheating"])
    e.need(verified==sr["strict"]["gate"]+11,"different strict joined obligation count")
    controls={}
    try:
        for name,old,new in [
            ("cap checks ineligible asks","if d.will_forward(ch,i) {","if true {"),
            ("wrong packet input component","let n=data.first.len() as u64;","let n=data.second.len() as u64;"),
            ("lifetime restart after a cut","if g.stopped{return None;}","if g.stopped{g.stopped=false;}"),
        ]:
            e.need(dispatch.count(old)==1,"different mutation anchor")
            entry.write_bytes(insertion+dispatch.replace(old,new).encode())
            run(entry,["--verify-module","limited"],True)
            controls[name]="specification rejected"
    finally:
        entry.write_bytes(insertion+dispatch.encode())
    for name,old,new in [
        ("admit one extra counted submit","self.used[j]>=self.caps[j]","self.used[j]>self.caps[j]"),
        ("skip last first-refusal body byte","3=>n>=26 && n<=61466","3=>n>=26 && n<=61465"),
    ]:
        text=(HERE/"guard.rs").read_text()
        e.need(text.count(old)==1,"different scalar guard mutation")
        broken=w/"broken.rs";broken.write_text(text.replace(old,new))
        run(broken,["--no-cheating"],True)
        controls[name]="specification rejected"
    original_vectors=(source/"vectors.rs").read_text()
    harness=w/"samples.rs"
    harness.write_text(original_vectors[:original_vectors.index("fn run(case:")]+(HERE/"vectors.rs").read_text())
    build=e.module("workload_rust_build",root/"proof/packet-blind-work/fixtures.py")
    lines=build.compile_pair(w,entry,"driver_guard",v,rustc,harness).splitlines()
    captures={arm:[] for arm in ARMS}
    oracle={}
    for line in lines:
        val=line.split()
        if val[0]=="run":
            arm=ARMS[int(val[1]=="true")]
            row={"id":val[2],"weight":int(val[3]),"events":[]}
            if row["id"]!="counter":
                captures[arm].append(row)
        elif val[0]=="tick":
            ch=val[2]
            wire=None if ch=="none" else {"port":ch,"context":int(val[3]),"session":int(val[4]),
                        "argument_bytes":None if ch in SETUP+(TRAFFIC[0],) else int(val[5])}
            row["events"].append({"event":"tick","phase":val[1],"wire":wire})
        elif val[0]=="end":
            oracle[arm,row["id"]]=(val[1]=="true",int(val[2]))
        else:
            raise ValueError("unexpected ordinary fixture output "+line)
    # The fixture starts with a refused oversized ask. It uses the common
    # query driver; the chosen setup horizon is only a resource ceiling here.
    d=cases.fixture("original");d["populations"]=captures
    d["application"]["horizon"].update(epochs=1,attempts=1,setup_limit=2)
    d["application"]["prefix"].update(total=11,matched_open=11,bad=0)
    x=e.prepare(root,d);caps=e.plan(x)["signed_counts"]
    for arm in ARMS:
        for row in x.arms[arm]["rows"]:
            assert oracle[arm,row["id"]]==(row["first_refusal"] is not None,row["guarded_submits"])
        assert oracle[arm,"counter"]==(True,4)
    refusal=[x.arms[arm]["first_refusal_weight"] for arm in ARMS]
    e.need(refusal==[sr["fixture"]["arms"][b]["first_cut"] for b in ("false","true")],"changed linked first refusals")
    return {"strict_obligations":verified,"parent_obligations":sr["strict"]["gate"],"tools_sha256":tools,
            "original_dispatch_stage_sha256":dependencies,"proof_mutations":controls,
            "ordinary_packet_port":{"per_arm_weight":11,"first_refusal_weights":refusal,
                  "forwarded_sha256":e.digest(captures),"same_public_prefix_and_answers":True,
                  "counter_only_cut_after_forwards":4,"signed_counts":caps}}


def main():
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("--sources",type=Path,default=HERE.parents[1])
    c.add_argument("--verus",required=True,type=Path);c.add_argument("--rustc",default="rustc")
    c.add_argument("--check",action="store_true")
    a=c.parse_args();root=a.sources.resolve()
    e.need(__debug__,"run evidence replay without Python optimization")
    # Check input pins before running the stage.
    e.libraries(root)
    with tempfile.TemporaryDirectory(prefix="zdr-release-workload-") as t:
        formal=verify(root,a.verus.resolve(),a.rustc,Path(t))
    result=cases.run(root)
    report={"schema":"fv-zdr-release-workload-estimate-v1","proof_source_commit":BASE,"selected_game_sha256":e.GAME,
            "parents_sha256":e.PARENTS,"inputs_sha256":{ARTICLE+p.name:sha(p) for p in sorted(HERE.iterdir())
                if p.suffix in (".rs",".py",".md") or p.name=="example.json"},
            "selected_resource_sources_sha256":{f:sha(root/f) for f in (
                "proof/noise-packets/application_risk_calculator.py","proof/packet-resource-frontier/risk_calls.py",
                "proof/packet-odh-extract/price_odh.py","proof/signing-registry-budget/calculator.py",
                "proof/packet-uniform-size-guard/vectors.rs")},
            "formal":formal,"examples":result,"production_probability":None,"registry_event_added_to_application":False}
    raw=json.dumps(report,sort_keys=True,indent=2)+"\n"
    if a.check:e.need((HERE/"evidence.json").read_text()==raw,"frozen evidence differs")
    print(raw,end="")
if __name__=="__main__":main()
