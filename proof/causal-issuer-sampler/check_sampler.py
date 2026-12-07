"""Verify the public finite-weight adaptive issuer and its source-only overlap bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PRIOR=ROOT/"proof/application-issuance-coupling"
sys.path.insert(0,str(PRIOR))
import check_coupling as coupled
from profile_cases import regressions

PARENT=PRIOR/"evidence.json"
PARENT_SHA="3e49bc611040ee367adc76fb12e8661eadc79ef51e9f6727ecf3e4ce0deee082"
FILES=("sampler.rs","likelihood.rs","bound.rs","exposure.rs")
ir=coupled.ir


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    entry=coupled.stage(work)
    previous=json.loads(PARENT.read_bytes())
    for name,digest in previous["staged_sources_sha256"].items():
        if sha(entry.with_name(name))!=digest:
            raise ValueError("different prior source "+name)
    with entry.open("a") as output:
        for name in FILES:
            shutil.copyfile(HERE/name,entry.with_name(name))
            output.write('\ninclude!("'+name+'");\n')
    return entry


NSM = {
    "proof/ideal-attestation/client_challenge_exposure_evidence.json":"d83e5767911f8014ceba337f135d0e606a0cae5f2c5f3f6633fcc07fb277b6d4",
    "proof/nsm-issuer/request-evidence.json":"a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd",
    "proof/nsm-issuer/response-evidence.json":"c23628f6a5f230d59ec3d0e31c1e59c373f47f128a536999a6372224d4069802",
}
CONTROLS=(
    ("ignore_claim_binding","sampler.rs","public_issuer_sampler","same_claim",
     " || !digest(&a.binding,&b.binding)",""),
    ("include_upper_ticket_boundary","sampler.rs","public_issuer_sampler","select",
     "if rank<b.tickets {return b.result.copy();}", "if rank<=b.tickets {return b.result.copy();}"),
    ("serve_an_unlisted_claim","sampler.rs","public_issuer_sampler","draw",
     "Some(r)=>select(&r.bands,ticket),None=>Response::Missing", "Some(r)=>select(&r.bands,ticket),None=>Response::Denied"),
    ("read_future_ticket","sampler.rs","public_issuer_sampler","play",
     "let v=t.draw(h,&c,coins[i]);", "let v=t.draw(h,&c,coins[coins.len()-1]);"),
    ("forget_unused_stop_tickets","likelihood.rs","issuer_likelihood","probability",
     "if h==w {power(256,n)} else {0}", "if h==w {1nat} else {0}"),
    ("accept_log_at_wrong_claim","likelihood.rs","issuer_likelihood","probability",
     "h.len()>=w.len() || w[h.len() as int].0!=c", "h.len()>=w.len()"),
    ("count_covered_log_twice","bound.rs","issuer_sampler_bound","agrees",
     "if support(p).contains(w) {before}", "if false {before}"),
    ("discard_issuer_prefix","sampler.rs","issuer_sampler_bound","original_simulator",
     "(h.push((c,r)),r,Seq::empty())", "(seq![(c,r)],r,Seq::empty())"),
)


def controls(w,v,entry):
    results={}
    for name,file,module,function,before,after in CONTROLS:
        path=entry.with_name(file)
        original=path.read_text()
        if original.count(before)!=1:
            raise ValueError("ambiguous mutation "+name)
        path.write_text(original.replace(before,after))
        try:
            args=[arg for arg in ir.flags(w,v) if arg!="--no-cheating"]
            rc,log=ir.packed.capture([*args,"--verify-only-module",module,"--verify-function","*"+function,entry],w,ok=False)
        finally:
            path.write_text(original)
        failure=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
        summary=re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
        if (not rc or not failure or not summary or not any(f+":" in log for f in FILES)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong semantic rejection "+name+"\n"+log)
        results[name]=failure[1]
    return results


def native(w,v):
    with tempfile.TemporaryDirectory(prefix="issuer-public-test-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as tmp:
        binary=Path(tmp)/"test"
        subprocess.run(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols",
            "-L",f"dependency={w}","-L",f"dependency={v.parent}",
            "--extern",f"multi_context_setup={w}/libmulti_context_setup.rlib",str(HERE/"vectors.rs"),"-o",str(binary)],check=True)
        return subprocess.check_output([binary],text=True).splitlines()


def finish(w,v,counts,driver):
    old=json.loads(PARENT.read_bytes())
    if counts!=old["strict_prerequisites"] or driver!=old["strict_query_driver"]:
        raise ValueError("different strict prerequisites")
    if sha(PARENT)!=PARENT_SHA or any(sha(ROOT/name)!=pin for name,pin in NSM.items()):
        raise ValueError("different starting receipt")
    entry=stage(w/"sampler-join")
    count=ir.packed.strict([*ir.flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    inputs=[HERE/name for name in (*FILES,"public_kernel.py","profile_cases.py","vectors.rs")]
    inputs.extend((Path(__file__).resolve(),PRIOR/"check_coupling.py",PRIOR/"issuer.rs",PRIOR/"law.rs",
                   ir.ARTICLE,ir.IDEAL/"header_overlap.rs",ROOT/"tee/boundary/src/challenge_sampling.rs"))
    return {
        "claim":"The byte-ticket policy and public responder realize the defined causal program. Full-log likelihoods are products of the actual conditional ticket counts with stopped continuations retained.",
        "bound":"Covered source counts give the stated upper bound for every test of #351's normalized issuer activity; full counts give its attainable total variation. No simulator endpoint frequencies are supplied.",
        "parents_sha256":{str(PARENT.relative_to(ROOT)):PARENT_SHA,**NSM},
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
        "tools_sha256":old["tools_sha256"],"selected_game_sha256":old["selected_game_sha256"],
        "strict_prerequisites":counts,"strict_query_driver":driver,"strict_join":count,
        "staged_sha256":{p.name:sha(p) for p in (entry,*(entry.with_name(f) for f in FILES))},
        "controls":controls(w,v,entry),"synthetic_regressions":regressions(native(w,v)),
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    v=args.verus.resolve()
    if sha(PARENT)!=PARENT_SHA:
        raise ValueError("different issuer law")
    coupled.parents(v)
    with tempfile.TemporaryDirectory(prefix="public-issuer-sampler-") as tmp:
        w=Path(tmp)
        counts=ir.parent.prior.joint.dependencies(w,v)
        nd=ir.parent.driver(w,v)
        evidence=finish(w,v,counts,nd)
    print(json.dumps(evidence,indent=2,sort_keys=True))
