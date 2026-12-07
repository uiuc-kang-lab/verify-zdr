"""Verify the addressed issuer schedule against the existing public disclosure."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
SHARED=HERE.parent/"nsm-failed-issuance"
sys.path.insert(0,str(SHARED))
from projection import projection_source


def captured_bracket(path, base):
    receipt=json.loads((HERE/"session-evidence.json").read_bytes())
    record=(HERE/"session/socket-returns.json").read_bytes()
    if hashlib.sha256(record).hexdigest()!=receipt["archive_sha256"]["socket-returns.json"]:
        raise ValueError("different session journal")
    calls=json.loads(record)["calls"]
    challenge_send,header_recv=calls[2:4]
    if (challenge_send[:4]!=["upstream_relay","send",36,36] or
        header_recv[:4]!=["upstream_relay","recv",4,4] or
        not challenge_send[4]<=challenge_send[5]<=header_recv[4]<=header_recv[5]):
        raise ValueError("different challenge or first offer header")
    lo,hi=challenge_send[4],header_recv[5]
    cuts=sorted({value for call in calls for value in call[4:]} | {lo-1,hi-1,hi+1})
    runner=path.with_name("readiness")
    path.write_text(base+"""
fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    assert!(args[0]<=args[1]);
    for t in &args[2..] {
        let (p,r)=possible_readiness(args[0],args[1],*t);
        println!("{} {} {}",t,p,r);
    }
}
""")
    subprocess.run([os.environ["ZDR_VERUS"],"--crate-type=bin","--no-cheating","--compile","-o",runner,path],
                   cwd=path.parent,check=True,stdout=subprocess.DEVNULL)
    lines=subprocess.check_output([runner,str(lo),str(hi),*map(str,cuts)],text=True).splitlines()
    expected=[f"{v} {str(v<hi).lower()} {str(v>=lo).lower()}" for v in cuts]
    if expected!=lines:
        raise ValueError("different replay classifications")
    return {"lower_ns":lo,"upper_ns":hi,"width_ns":hi-lo,
            "selected_deadlines":len(cuts),"only_pending":sum(v<lo for v in cuts),
            "either":sum(lo<=v<hi for v in cuts),"only_ready":sum(v>=hi for v in cuts),
            "socket_returns_sha256":hashlib.sha256(record).hexdigest()}


def check():
    article=(SHARED/"prefix.rs").read_text()+"\n"+(HERE/"issuer_schedule.rs").read_text()
    article+="\n"+(HERE/"timed_issuer.rs").read_text()
    base=projection_source(HERE.parents[1],article)
    variants={
        "verified":None,
        "omit_different_public_sample":("Some(next)=>if poll_disagrees(s,t,c,l,r) || (l.observe)(t,c,s.history)!=(r.observe)(t,c,s.history)", "Some(next)=>if poll_disagrees(s,t,c,l,r)"),
        "ignore_readiness_difference":("wake(x,t)!=wake(y,t) || (wake(x,t)", "false || (wake(x,t)"),
        "exclude_exact_deadline":("(deadline<hi,deadline>=lo)","(deadline<hi,deadline>lo)"),
        "publish_another_handle":("seq![(i,e)]\n        },\n        _ => Seq::empty()", "seq![(if ideal {i+1} else {i},e)]\n        },\n        _ => Seq::empty()"),
        "forget_failure_on_completion":("poisoned:rows[i as int].poisoned || d is LinuxError","poisoned:rows[i as int].poisoned"),
        "publish_grant_as_completion":("view(native_events(row.poisoned,c,d))[1]", "view(native_events(row.poisoned,c,d))[0]"),
    }
    result={}
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"schedule.rs"
        for name,edit in variants.items():
            if edit and base.count(edit[0])!=1:
                raise ValueError("ambiguous control")
            path.write_text(base.replace(*edit) if edit else base)
            run=subprocess.run([os.environ["ZDR_VERUS"],"--crate-type=lib","--no-cheating","--num-threads","1",path],
                               cwd=tmp,capture_output=True,text=True)
            logs=run.stdout+run.stderr
            m=re.search(r"verification results:: (\d+) verified, (\d+) errors?",logs)
            if not m or (not edit and run.returncode) or (edit and (not run.returncode or not int(m[2]) or not re.search(r"(postcondition not satisfied|assertion failed|precondition not satisfied)",logs))):
                raise ValueError(logs)
            result[name]={"verified":int(m[1]),"errors":int(m[2])}
        result["hardware_bracket"]=captured_bracket(path,base)
        result["article_sha256"]=hashlib.sha256(base.encode()).hexdigest()
    return result


if __name__=="__main__":
    print(json.dumps(check(),sort_keys=True,indent=2))
