"""Verify the two-activation V3 length interface with the original joint game."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
JOINT = ROOT / "proof/ideal-attestation/joint_environment.rs"
ROUTING = JOINT.with_name("joint_routing.rs")
BOUND = JOINT.with_name("joint_environment_evidence.json")
FINITE = ROOT / "tee/boundary/src/finite_oracle.rs"
TOOLS = ROOT / "proof/response-header-choice/evidence.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify():
    receipts = json.loads(BOUND.read_bytes())["inputs_sha256"]
    for f in (JOINT,ROUTING,FINITE):
        if sha(f)!=receipts[str(f.relative_to(ROOT))]:
            raise ValueError("different original joint game")
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    pins=json.loads(TOOLS.read_bytes())
    for n,d in pins["tools_sha256"].items():
        if sha(verus.parent/n)!=d:raise ValueError(n)
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if sha(rustc)!=pins["rustc_sha256"]:raise ValueError("different Rust compiler")
    article=HERE/"experiment.rs"
    with tempfile.TemporaryDirectory(prefix="v3-joint-") as tmp:
        work=Path(tmp)
        for f in (JOINT,ROUTING,FINITE,article):
            dest=work/f.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(f,dest)
        root=work/"lib.rs"
        root.write_text('#[path="proof/ideal-attestation/joint_environment.rs"] mod joint;\n'
                        '#[path="proof/v3-length-experiment/experiment.rs"] mod experiment;\n')
        flags=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--out-dir",work]
        def run(extra):
            return subprocess.run([*flags,*extra,root],text=True,capture_output=True,timeout=240)
        good=run(["--no-cheating","--compile"])
        count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
        if good.returncode or not count or "partial verification" in good.stdout:
            raise ValueError(good.stdout+good.stderr)
        target=work/article.relative_to(ROOT)
        source=target.read_text()
        controls=[
            ("prepared","record_bytes:p.record.len()}),Seq::empty()),","record_bytes:0}),Seq::empty()),","replace_genuine_length"),
            ("wrong_directive","if key==target && f.parked.contains_key(key)","if f.parked.contains_key(key)","spend_another_request"),
            ("submitted","m.remove(key),Visible","m,Visible","leave_authority_after_submit"),
            ("submitted","if published {f.awaiting_receipt.insert(key,f.parked[key])}else{f.awaiting_receipt}","f.awaiting_receipt.insert(key,f.parked[key])","queue_private_answer_on_suppression"),
            ("prepared","Visible{notice:if share(n,t){Some(n)}else{None},application:None}","Visible{notice:None,application:None}","hide_shared_length_at_stop"),
        ]
        for method,old,new,label in controls:
            if source.count(old)!=1:raise ValueError("ambiguous change "+label)
            target.write_text(source.replace(old,new))
            bad=run(["--verify-only-module","experiment","--verify-function",method])
            if (bad.returncode!=1 or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors',bad.stdout)
                    or not re.search(r'(postcondition not satisfied|assertion failed)',bad.stderr)):
                raise ValueError(label+"\n"+bad.stdout+bad.stderr)
    return {"schema":"v3-joint-two-activation-length/v1","strict_verified_bodies":int(count[1]),
            "rejected_changes":[row[-1] for row in controls],
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in (article,Path(__file__),JOINT,ROUTING,FINITE,BOUND,TOOLS)}}


if __name__=="__main__":
    print(json.dumps(verify(),indent=2,sort_keys=True))
