"""Replay the original stopped issuer and packet application experiment in a single crate."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from hashlib import sha256

HERE = Path(__file__).resolve().parent
ARTICLE = "proof/issuer-packet-application-bound"
ISSUER = "proof/stopped-issuer-handoff/evidence.json"
BRANCH = "proof/branching-prefix-reservation/evidence.json"
PACKET = "proof/ideal-attestation/middle_packet_reduction_evidence.json"
PARENTS = {ISSUER: "f9e724e34458fbaa83292f5743365e9d52c176ab09513b5fe8a04b74108c556d",
           BRANCH: "d93d59828280f2e9a5ed8c4502824a1ab9efabd95a078cd9375fa192b4d97961",
           PACKET: "ac8a9fdcf8639379e74e882f03f33117874f3d88947858a68ee2c143a057ebae"}
SOURCES = ("lift.rs", "application_bound.rs", "packet.rs", "acquisition.rs")
BASE = "70045815b365b551f59905010a43f97c0982c8e2"
SCOPE = {"active_populations": 2, "constructed_reference_populations": 2,
         "stopping": "one fixed public seed, rule, emitter, handoff decision, history feed and final test",
         "modes_per_arm": ["Exact", "BeforeSuffix", "Branching"],
         "fair_guess_denominator": "2*A*B*W", "common_baseline": "A*B*W",
         "excess": "B*dL + A*B*(left.limit + original packet epsilon + right.limit) + A*dR",
         "packet_middle_terms": 1, "positive_finite_source_laws_required": True,
         "deployed_joint_laws": None, "cv_assignments_instantiated": False, "aws_grant": None}
CONTROLS = {
    "ignore_world_binding":("lift.rs","issuer_trial_lift","row_vote"," && (self.ex.world)(q)==world\n","\n"),
    "reset_live_observer_history":("lift.rs","issuer_trial_lift","row_vote",
        "if (self.open)(pre){history}else{Seq::empty()}","Seq::empty()"),
    "discard_acquired_state":("acquisition.rs","issuer_acquisition_labels","from_reached",
        "Some(old)=>Some((old,t)),None=>None","Some(old)=>None,None=>None"),
    "unconditional_branch_credit":("lift.rs","issuer_trial_lift","transfer",
        "weight(base)>0,self.can_use(base,how),","weight(base)>0,"),
    "omit_right_normalization":("application_bound.rs","issuer_packet_application","combine",
        "let cost=b*dl+(a*b)*middle+a*dr;","let cost=b*dl+(a*b)*middle+dr;"),
    "drop_middle_epsilon":("application_bound.rs","issuer_packet_application","after",
        "let middle=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);",
        "let middle=left.limit(setup,h.rounds)+right.limit(setup,h.rounds);"),
    "expose_challenger_to_issuer_label":("packet.rs","issuer_packet_instance","local_projection",
        "requires a.before==(|z:(L,Seed<G>)|labels(z.0)),","requires true,"),
    "waive_signed_packet_certificate":("packet.rs","issuer_packet_instance","complete",
        "packet_instance::certified(d,g0,g1,ls,gs,h,forward,reverse,common),",""),
}

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def check(condition, message):
    if not condition:
        raise ValueError(message)

def pins(root, verus):
    receipts = {}
    for name, pin in PARENTS.items():
        path=root/name
        check(digest(path)==pin, "changed parent "+name)
        rec=receipts[name]=json.loads(path.read_bytes())
        for field in ("inputs_sha256","parents_sha256"):
            for n,h in rec[field].items():
                check(digest(root/n)==h, "changed parent input "+n)
        for n,h in rec["tools_sha256"].items():
            check(digest(verus.parent/n)==h, "changed verifier "+n)
    return receipts

def load(name, path):
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def components(root):
    issuer=load("selected_stopped_issuer_stage",(root/ISSUER).with_name("stage_handoff.py"))
    sampler=issuer.loader(root)
    branch=load("selected_branching",(root/BRANCH).with_name("check.py"))
    return issuer,sampler,branch

def stage(root, directory, verus, rec, issuer, sampler, branch):
    entry=issuer.stage(root,directory/"issuer",sampler)
    for n,h in rec[ISSUER]["staged_sha256"].items():
        check(digest(entry.with_name(n))==h,"changed issuer experiment "+n)
    # Each archived checker has its own sibling module named examples.
    sys.modules.pop("examples",None)
    be,_=branch.stage(root,directory/"branch",branch.parents(root,verus),verus)
    check(digest(be)==rec[BRANCH]["staged_entry_sha256"],"changed branching experiment")
    iroot,broot=entry.parents[2],be.parents[2]
    branch_only = {"coupling.rs","flow.rs","budget.rs","application.rs","root.rs","mixed_application.rs",
                   "application_prefix/reservation.rs","application_prefix/rounding.rs"}
    added=set()
    for source in broot.rglob("*.rs"):
        dest=iroot/source.relative_to(broot)
        if not dest.exists():
            rel=str(source.relative_to(be.parent))
            check(rel in branch_only,"unrecognized branching-only source "+rel)
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(source,dest);added.add(rel)
        elif dest==entry:
            continue
        elif source==be.parent.parent/"noise-packets/header_deadline_profile.rs":
            prefix=json.loads((root/branch.PREFIX).read_bytes())['parent_induction']
            check(digest(dest)==prefix['original_sha256'] and digest(source)==prefix['strengthened_sha256'],
                  "different proof-only profile change")
            shutil.copyfile(source,dest)
        else:
            check(source.read_bytes()==dest.read_bytes(),"incompatible upstream experiment "+str(dest))
    check(added==branch_only,"missing branching modules")
    sep='\ninclude!("stopped_public_observer.rs");'
    shared, extra=be.read_text().split(sep)
    check(entry.read_text().startswith(shared),"different #291 experiment prefix")
    observer='\ninclude!("stopped_public_observer_law.rs");'
    imports=extra.split(observer)[1]
    check(extra.split(observer)[0].strip()=="","additional observer declarations")
    with entry.open("a") as out:
        out.write(imports)
        for name in SOURCES:
            shutil.copyfile(HERE/name,entry.with_name(name))
            out.write(f'\ninclude!("{name}");\n')
    for name in ("checked_packet_expression.rs","packet_advantage_arithmetic.rs","middle_packet_instance.rs",
                 "middle_packet_machine.rs","middle_packet_reduction.rs","packet_environment.rs",
                 "packet_environment_arguments.rs","packet_environment_witness.rs"):
        rel="proof/ideal-attestation/"+name
        check(digest(iroot/rel)==rec[PACKET]["staged_experiment_sha256"][rel],"changed middle packet component "+name)
    check(rec[PACKET]["selected_game_sha256"]==rec[ISSUER]["selected_game_sha256"],"different process")
    return entry

def strict(w,v,s,entry):
    flags=s.ir.flags(w,v)
    p=subprocess.run([*flags,"--no-cheating",entry],cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=780)
    m=re.search(r"^verification results:: (\d+) verified, 0 errors$",p.stdout,re.M)
    check(p.returncode==0 and m and "partial verification" not in p.stdout,p.stdout)
    return int(m[1])

def controls(w,v,s,entry):
    result={}
    for name,(file,module,method,before,after) in CONTROLS.items():
        path=entry.with_name(file);source=path.read_text()
        # Prove the loss of the guarantee at after, whose chosen cap is then handed to both entry points.
        if name=="drop_middle_epsilon":
            pos=source.index("pub proof fn complete<")
            check(source[:pos].count(before)==1,"ambiguous method-scoped mutation")
            mutant=source[:pos].replace(before,after)+source[pos:]
        else:
            check(source.count(before)==1,"ambiguous mutation "+name)
            mutant=source.replace(before,after)
        path.write_text(mutant)
        try:
            cmd=[*s.ir.flags(w,v),"--verify-only-module",module,"--verify-function","*"+method,entry]
            p=subprocess.run(cmd,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=300)
        finally:
            path.write_text(source)
        pattern=r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)\n\s*--> [^\n]*/"+re.escape(file)+r":\d+:"
        match=re.search(pattern,p.stdout,re.M)
        check(p.returncode and match and re.search(r"verification results:: \d+ verified, [1-9]\d* error",p.stdout)
              and not re.search(r"timeout|timed out|resource limit|error\[E|internal error",p.stdout,re.I),
              "expected semantic rejection "+name+"\n"+p.stdout)
        result[name]={"theorem":module+"::"+method,"diagnostic":match[1]}
        print("rejected",name,file=sys.stderr,flush=True)
    return result

def finish(w,v,root,comps,rec,entry,count,prereq,driver):
    issuer,sampler,branch=comps
    check(prereq==rec[ISSUER]["strict_prerequisites"]==rec[BRANCH]["strict_addressed_prerequisites"],"different verifier dependencies")
    check(driver==rec[ISSUER]["strict_query_driver"],"different query driver")
    controls_done=controls(w,v,sampler,entry)
    names=("README.md","check.py",*SOURCES)
    return {"schema":"issuer-packet-application-bound-v1","source_revision":BASE,
        "parents_sha256":PARENTS,"inputs_sha256":{ARTICLE+"/"+n:digest(HERE/n) for n in names},
        "staged_entry_sha256":digest(entry),"strict_join":count,"strict_prerequisites":prereq,
        "strict_query_driver":driver,"tools_sha256":rec[ISSUER]["tools_sha256"],
        "selected_game_sha256":rec[ISSUER]["selected_game_sha256"],"semantic_controls":controls_done,
        "scope":SCOPE,"theorems":["issuer_trial_lift::Arm::represented","issuer_trial_lift::Arm::transfer",
        "issuer_acquisition_labels::from_reached","issuer_packet_application::complete","issuer_packet_instance::complete"]}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources",type=Path,default=HERE.parents[1]);p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check",action="store_true");a=p.parse_args()
    if not a.verus:p.error("source scripts/env.sh or pass --verus")
    root=a.sources.resolve();v=a.verus.resolve();rec=pins(root,v);comps=components(root);issuer,s,branch=comps
    s.coupled.parents(v)
    with tempfile.TemporaryDirectory(prefix="issuer-packet-") as tmp:
        w=Path(tmp);prereq=s.ir.parent.prior.joint.dependencies(w,v);driver=s.ir.parent.driver(w,v)
        entry=stage(root,w/"joined",v,rec,issuer,s,branch)
        count=strict(w,v,s,entry)
        result=finish(w,v,root,comps,rec,entry,count,prereq,driver)
    data=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
    if a.check:
        check(data==(HERE/"evidence.json").read_bytes(),"frozen receipt differs")
        print("Verified "+sha256(data).hexdigest())
    else:sys.stdout.buffer.write(data)
if __name__=="__main__":main()
