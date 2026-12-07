"""Verify packet length caps and the blind-tester reduction work on the signed schedule."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import fixtures
import stage_work as stage
import verify_inputs
import work as costs

HERE=Path(__file__).resolve().parent
PARENTS={
    "proof/packet-blind-integrity/evidence.json":"dbdf19b99744b6a400390bc84c63a3bdb7a628583ea75a773f3f95a9757229a0",
    "proof/packet-schedule-resources/evidence.json":stage.PARENT,
    "proof/ideal-attestation/packet_environment_evidence.json":"c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670",
}
CONTROLS={
 "shrink_reached_response_cap":("schedule","application_scheduler.rs","Input::InitiatorReceive=>application_frame::record_length(Phase::Response,n as int)",
                "Input::InitiatorReceive=>application_frame::record_length(Phase::Response,n as int) && n<61466"),
 "advance_oversized_call":("join","driver_guard.rs","!candidate_fits(ch,&data) && d.will_forward(ch,id)",
                           "false && !candidate_fits(ch,&data) && d.will_forward(ch,id)"),
 "omit_authenticated_length_block":("join","tester_work.rs","((cipher-16) as nat+15)/16+1","((cipher-16) as nat+15)/16"),
 "skip_response_framing":("join","driver_guard.rs","Value::Receive(counter,payload)=>parsed(4294967296nat*(counter as nat),r.ad,payload)",
                          "Value::Receive(counter,payload)=>parsed(4294967296nat*(counter as nat),r.ad,payload.take(15))"),
}

def stable(x):return json.dumps(x,sort_keys=True,indent=2)+"\n"

def run_v(v,path,broken=False):
    cmd=[v,"--crate-name",path.stem,"--crate-type","lib","--num-threads","1","--rlimit","50",
         "--no-cheating","--triggers-mode","silent","--out-dir",path.parent,path]
    out=subprocess.run(cmd,cwd=path.parent,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if broken:
        ok=(out.returncode!=0 and re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",out.stdout,re.M)
            and re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out.stdout,re.M)
            and not re.search(r"timed out|resource limit|error\[E",out.stdout))
    else:ok=out.returncode==0 and re.search(r"^verification results:: (\d+) verified, 0 errors$",out.stdout,re.M)
    if not ok:raise ValueError("unexpected verification status\n"+out.stdout)
    if not broken:return int(ok[1])

def verify(root,v,rustc,d):
    assert all(stage.digest(root/p)==pin for p,pin in PARENTS.items())
    for relative in PARENTS:
        rec=json.loads((root/relative).read_text())
        for f,pin in rec["inputs_sha256"].items():
            assert stage.digest(root/f)==pin,f
    parent=json.loads((root/"proof/packet-blind-integrity/evidence.json").read_text())
    tools={p:stage.digest(v.parent/p) for p in parent["tools_sha256"]}
    assert tools==parent["tools_sha256"]
    orig=stage.scheduler(d,root);joined=stage.join(d,root)
    for path in [orig,joined]:assert path.exists()
    verified={name:run_v(v,p) for name,p in (("source_scheduler",orig),("signed_tester_and_guard",joined))}
    native_stage=d/"runtime";native_stage.mkdir()
    # The runtime crate is the same checked driver, port, and event code. The
    # joined proof's probability-only modules are erased for rustc.
    native_guard=stage.guarded(native_stage,root)
    actual=fixtures.runtime(d,root,orig,native_guard,v,rustc,HERE)
    for _,(group,file,before,after) in CONTROLS.items():
        entry=orig if group=="schedule" else joined
        p=entry.with_name(file);t=p.read_text();assert t.count(before)==1
        p.write_text(t.replace(before,after))
        try:run_v(v,entry,broken=True)
        finally:p.write_text(t)
    tree=verify_inputs.replay(d,root)
    source=costs.api(root).frontier(root)
    workload=source.read(root/"proof/packet-resource-frontier/metered-example.json")
    report=costs.bounds(workload,root);aggregate=report["weighted_reduction_work"]
    assert aggregate==dict(zip(costs.BASIS,(12,24,24,15428,24,246184,640)))
    # A measured small input on this fixture must not silently narrow a
    # different intermediate game. Validate every repeated binder's full cap.
    narrow=deepcopy(workload); narrow["lengths"]={"maxlength(game 106: ciphertext_data_rcvd_2)":26}
    report2=costs.bounds(narrow,root)
    assert report2["workload_with_proved_size_caps"]==report["workload_with_proved_size_caps"]
    rates={"scope_sha256":report["scope_sha256"],"units":"abstract ticks","basis":"arithmetic unit check only",
           "rate_upper":{k:(1 if k=="mac_blocks" else 0) for k in costs.BASIS}}
    priced=costs.price(report,rates)
    assert [x["overhead_upper"] for x in priced["conditional"]]==["12","3","3842","3","3842"] and all(
        x["total_upper"] is None for x in priced["conditional"])
    for mutation in ("missing_length_check","negative_block_charge","different_domain","boolean_unit_cost"):
        bad=deepcopy(rates)
        if mutation=="missing_length_check":del bad["rate_upper"]["observer_resumes_and_length_checks"]
        if mutation=="negative_block_charge":bad["rate_upper"]["mac_blocks"]=-1
        if mutation=="different_domain":bad["scope_sha256"]="0"*64
        if mutation=="boolean_unit_cost":bad["rate_upper"]["block_zero_calls"]=False
        try:costs.price(report,bad)
        except ValueError:continue
        raise ValueError("accepted ungrounded time assumption")
    return {"schema":"packet-blind-work-v1","selected_game_sha256":costs.GAME,
        "source_revision":"86d0e6e399c220f20587f1c726e7d7534bd7c314","parents_sha256":PARENTS,
        "tools_sha256":tools,"strict":verified,"semantic_controls":sorted(CONTROLS),
        "domain_controls":["crossed_response_port","substituted_handshake_field","single_fixture_not_length_cap",
            "missing_length_check","negative_block_charge","different_domain","boolean_unit_cost"],
        "cv_bindings":tree,"source_fixture":actual,"worked":{"rows":report["rows"],"weighted_reduction_work":aggregate},
        "scope":{"public_domain":"guarded original dispatch or a proved all-hybrids size-conforming program",
            "native_receiver_caps":{"first_payload":16,"second_payload":16,"request_wire":16417,"response_wire":61466},
            "public_frame_header_included":False,"middle_packet_terms":1,"reported_elapsed_time":None,
            "deployed_workload_or_security_advantage":None,"original_alias_time_and_certified_rate_units_required":True},
        "inputs_sha256":{"proof/packet-blind-work/"+p.name:stage.digest(p) for p in sorted(HERE.iterdir())
                         if p.suffix in (".md",".py",".rs")}}

def main():
    if not __debug__:raise RuntimeError("replay requires Python assertions")
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--sources",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"));p.add_argument("--rustc",default="rustc")
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.verus is None:p.error("set ZDR_VERUS or use --verus")
    with tempfile.TemporaryDirectory(prefix="packet-blind-work-") as d:
        data=verify(a.sources.resolve(),a.verus.resolve(),a.rustc,Path(d))
    text=stable(data)
    if a.check and text!=(HERE/"evidence.json").read_text():raise ValueError("changed checked receipt")
    print(text,end="")

if __name__=="__main__":main()
