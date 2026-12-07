"""Qualify the V2 commitment-view overlap bound on the confirmed private source menu."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
CHOICE=ROOT/"proof/response-header-choice"
PAIR=CHOICE/"private-pair"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify():
    receipt=json.loads((PAIR/"evidence.json").read_bytes())
    if receipt["confirmed_source_laws"]["matched_ballot"]!={"qualified_mass":2,"total_mass":2}:
        raise ValueError("different source qualification")
    for k,v in receipt["source_sha256"].items():
        if sha(ROOT/k)!=v:raise ValueError(k)
    native=json.loads((PAIR/"native-evidence.json").read_bytes())
    rows=native["matched_count_confirmation"]
    if ([r["body_hex"] for r in rows]!=["48656c6c6f21","5061726973206973"]
        or [r["worker_polls"] for r in rows]!=[17,17]):
        raise ValueError("different matched source arms")
    measured=(PAIR/"ballot.rs.in").read_text()
    left=native["rows"][0]
    candidate=next(r for r in native["screen"] if r["worker_polls"]==left["worker_polls"] and r["header_hex"]!=left["header_hex"])
    targets=[json.loads((PAIR/"menu.json").read_bytes())["body_targets"][0],len(bytes.fromhex(candidate["body_hex"]))]
    for prefix,row,target in zip(("LOW","HIGH"),rows,targets,strict=True):
        for tag,field in (("_BODY","body_hex"),("_HEADER","header_hex")):
            seq="seq!["+",".join(str(b)+"u8" for b in bytes.fromhex(row[field]))+"]"
            measured=measured.replace(prefix+tag,seq)
        measured=measured.replace(prefix+"_TARGET",str(target)+"u32")
    pins=json.loads((CHOICE/"evidence.json").read_bytes())
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    for name,v in pins["tools_sha256"].items():
        if sha(verus.parent/name)!=v:raise ValueError(name)
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if sha(rustc)!=pins["rustc_sha256"]:raise ValueError("compiler")
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for k,v in pins["source_sha256"].items():
            if sha(ROOT/k)!=v:raise ValueError(k)
            dst=work/k;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/k,dst)
        root=work/(CHOICE/"choice.rs").relative_to(ROOT)
        root.write_text(root.read_text()+"\nmod matched; mod deadline;\n")
        root.with_name("matched.rs").write_text(measured)
        module=root.with_name("deadline.rs");s=(HERE/"deadline.rs").read_text()
        module.write_text(s)
        flags=[verus,"--crate-type","lib","--out-dir",work,"--num-threads","1","--triggers-mode","silent"]
        def run(extra):
            return subprocess.run([*flags,*extra,root],capture_output=True,text=True,timeout=240)
        good=run(["--compile","--no-cheating"])
        count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
        if good.returncode or not count or "partial verification" in good.stdout:raise ValueError(good.stdout+good.stderr)
        controls=[
            ("predictions","if qualifies(m,false,p(r.view)){1nat}else{0nat}","0nat","erase_the_earlier_view_test"),
            ("arm","p(view) matches Some(n) && n<=m.cap && h.bytes==choice::prefix(n,m.cut)","p(view) matches Some(n) && n<=m.cap","break_committed_to_returned_header"),
            ("ceiling","if x<y{x}else{y}","if x<y{y}else{x}","charge_larger_cell_mass"),
            ("refine","minimum(left0,right0)+minimum(left1,right1)<=minimum(left0+left1,right0+right1)",
             "minimum(left0,right0)+minimum(left1,right1)==minimum(left0+left1,right0+right1)","retain_overlap_after_refinement"),
        ]
        for method,old,new,name in controls:
            if s.count(old)!=1:raise ValueError(name)
            module.write_text(s.replace(old,new))
            bad=run(["--verify-only-module","deadline","--verify-function",method])
            if bad.returncode!=1 or not re.search(r'\d+ verified, [1-9]\d* errors',bad.stdout) or not re.search(r'(assertion failed|postcondition not satisfied|requires not satisfied)',bad.stderr):
                raise ValueError(name+"\n"+bad.stdout+bad.stderr)
    inputs=[Path(__file__),HERE/"deadline.rs",PAIR/"evidence.json",CHOICE/"evidence.json",ROOT/"tee/nitro/src/bin/relay.rs",
            ROOT/"proof/ideal-attestation/scheduled_ideal_release_header.rs",ROOT/"proof/ideal-attestation/joint_environment.rs"]
    return {"schema":"v2-complete-decision-view-marginals/v1","strict_bodies":int(count[1]),
            "rejected_changes":[r[-1] for r in controls],"deployment_overlap_supplied":False,
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


if __name__=="__main__":
    print(json.dumps(verify(),indent=2,sort_keys=True))
