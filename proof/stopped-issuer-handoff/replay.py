"""Check the sharp stopped-handoff law, typed source and simulator, and finite computations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from stage_handoff import HERE,PARENTS,SAMPLER,digest,loader,pin,stage
from vectors import examples

REFINEMENT="proof/application-issuance-refinement/evidence.json"
CONTROLS={
    "discard_open_configuration":("handoff.rs","issuer_handoff","materializes",
        "Some(q)=>Some((x.prelude,q)),None=>None","Some(_)=>None,None=>None"),
    "retain_secret_after_stop":("handoff.rs","issuer_handoff","materializes",
        "if c.1.1.done() {None} else","if false {None} else"),
    "replace_retained_packet_words":("acquired.rs","acquired_issuer_handoff","acquire",
        "challenger:port.state(),challenges:book.seen@","challenger:Seed{inner:port.state().inner,words:Seq::empty()},challenges:book.seen@"),
    "reset_final_provider_state":("acquired.rs","acquired_issuer_handoff","provider_path",
        "Some(q)=>Some((s.0,q)),None=>None","Some(q)=>Some((x.initial,q)),None=>None"),
    "remove_issuer_rebate":("handoff.rs","issuer_handoff","exact",
        "self.claims+self.responses-self.issuer_erased+self.setup+self.continuation-self.boundary_erased",
        "self.claims+self.responses+self.setup+self.continuation-self.boundary_erased"),
    "weaken_open_tie_check":("handoff.rs","issuer_handoff_criterion","open_criterion",
        "(f>0 ==> g>0) && (f<0 ==> g<=0)","(f>0 ==> g>=0) && (f<0 ==> g<=0)"),
}

def controls(w,v,entry,s):
    results={}
    for name,(file,module,fn,before,after) in CONTROLS.items():
        target=entry.with_name(file);old=target.read_text()
        if old.count(before)!=1:raise ValueError(f"ambiguous control {name}")
        target.write_text(old.replace(before,after))
        try:
            args=[*s.ir.flags(w,v),"--verify-only-module",module,"--verify-function","*"+fn,entry]
            p=subprocess.run(args,cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        finally:target.write_text(old)
        log=p.stdout
        loc=re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)\n\s*--> [^\n]*/"
                      +re.escape(file)+r":(\d+):",log,re.M)
        if (not p.returncode or not loc or not re.search(r"verification results:: \d+ verified, [1-9]\d* error",log)
                or re.search(r"timed out|resource limit|error\[E|timeout|internal error",log,re.I)):
            raise ValueError(f"expected semantic failure {module}::{fn} for {name}\n"+log)
        results[name]={"theorem":module+"::"+fn,"diagnostic":loc[1]}
        print("rejected",name,file=sys.stderr,flush=True)
    return results

def host(w,v,s,root):
    original=root/"proof/application-issuance-refinement/vectors.rs"
    text=original.read_text()
    old="let game=multi_context::run(&policy,&mut issuer,&mut book,&mut d,&mut q,&mut port,max);"
    new=("let (game,_private_proof_row)=public_context_bootstrap::acquired_issuer_handoff::acquire::<_,_,_,()>("
         "&policy,&mut issuer,&mut book,&mut d,&mut q,&mut port,max,vstd::prelude::Ghost::assume_new());")
    if text.count(old)!=1:raise ValueError("different same-acquisition fixture entry")
    harness=w/"issuer_handoff_vectors.rs";harness.write_text(text.replace(old,new))
    with tempfile.TemporaryDirectory(prefix="issuer-handoff-bin-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as tmp:
        exe=Path(tmp)/"host"
        env=dict(os.environ,ISSUANCE_PUBLIC_FIXTURE=str(s.ir.parent.prior.VECTORS))
        subprocess.run(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols","-L",f"dependency={w}",
              "-L",f"dependency={v.parent}","--extern",f"vstd={v.parent}/libvstd.rlib","--extern",
              f"public_context_bootstrap={w}/libmulti_context_setup.rlib","--extern",f"query_driver={w}/libquery_driver.rlib",
              harness,"-o",exe],env=env,check=True,stdout=subprocess.PIPE)
        rows=subprocess.check_output([exe],text=True).splitlines()
    expected=json.loads((root/REFINEMENT).read_bytes())["public_fixtures"]
    if rows!=expected:raise ValueError(f"acquisition rows differ: {rows}")
    return rows

def prerequisites(w,v,s):
    return s.ir.parent.prior.joint.dependencies(w,v),s.ir.parent.driver(w,v)

def positive(w,v,s,root):
    directory=Path(tempfile.mkdtemp(prefix="stopped-",dir=w))
    entry=stage(root,directory,s)
    count=s.ir.packed.strict([*s.ir.flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    print("strict joined obligations",count,file=sys.stderr,flush=True)
    return entry,count

def finish(w,v,s,root,counts,driver,entry,count):
    parent=json.loads((root/SAMPLER).read_bytes())
    if counts!=parent["strict_prerequisites"] or driver!=parent["strict_query_driver"]:
        raise ValueError("changed checked issuer prerequisites")
    if count!=738:raise ValueError(f"expected 738 strict joined obligations, received {count}")
    for path,h in parent["tools_sha256"].items():pin(v.parent/path,h)
    names=["README.md","handoff.rs","acquired.rs","stage_handoff.py","replay.py","finite.py","vectors.py"]
    files={"proof/stopped-issuer-handoff/"+n:digest(HERE/n) for n in names}
    for n in ("proof/application-issuance-refinement/vectors.rs","proof/ideal-attestation/stopped_public_observer.rs",
              "proof/ideal-attestation/stopped_public_observer_law.rs","proof/ideal-attestation/joint_environment.rs"):
        files[n]=digest(root/n)
    return {"source_revision":"45c0ba1684260642d3f49c54a75e8a73d280546a","parents_sha256":PARENTS,
        "inputs_sha256":files,"staged_sha256":{p.name:digest(p) for p in [entry,*[entry.with_name(n) for n in
            ("bound.rs","handoff.rs","acquired.rs","stopped_public_observer.rs","stopped_public_observer_law.rs")]]},
        "strict_join":count,"strict_prerequisites":counts,"strict_query_driver":driver,"tools_sha256":parent["tools_sha256"],
        "selected_game_sha256":parent["selected_game_sha256"],
        "identities":{"actual":"claims + responses - issuer_erased + setup + continuation - boundary_erased",
                      "before_suffix":"claims + responses - issuer_erased + setup + protected",
                      "normalization":"left_weight * right_weight","fair_guess_denominator":"2 * left_weight * right_weight"},
        "finite_cases":examples(),"acquisition_fixtures":host(w,v,s,root),"controls":controls(w,v,entry,s),
        "scope":{"deployment_joint_laws":None,"aws_authorization":None,"wall_clock_leakage":None,
                 "handoff_domain":"nonempty Ready prefix at Limit or Policy","pre_stop_state_revealed":False,
                 "sampler_tail":"same finite tape; exposed seed may correlate with the protected configuration"}}

def check(root,w,v):
    s=loader(root);s.coupled.parents(v)
    counts,driver=prerequisites(w,v,s);entry,count=positive(w,v,s,root)
    return finish(w,v,s,root,counts,driver,entry,count)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--source-root",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"));a=p.parse_args()
    if not a.verus:p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="stopped-issuer-") as d:out=check(a.source_root.resolve(),Path(d),a.verus.resolve())
    print(json.dumps(out,indent=2,sort_keys=True))
