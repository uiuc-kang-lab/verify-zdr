#!/usr/bin/env python3
"""Replay the joint observer theorem, semantic mutations and executable endpoint experiment."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
from stage import BASE, HERE, ISSUED, PINS, load, sha, stage
from capture import capture
import cases
import refine

NEGATIVE = {
    "lose_private_delivery":("bridge","private:r.private","private:Seq::empty()"),
    "erase_bypass_history_condition":("bridge","} else {y.history(o)==word.1}","} else {true}"),
    "do_not_charge_different_eligible_word":("bridge","{issued::bad(pair(y,c.left,o),issued::model::<P,N,D,F>())}","{0nat}"),
    "remove_ordinary_cost_after_scaling":("bridge","let cap=a::least(whole,s*cost(a,epsilon,lc,rc,arms)+u);","let cap=a::least(whole,u);"),
    "identify_first_column_with_second":("marginal","if pick(r)==i {1nat}","if pick(r)==i+1 {1nat}"),
    "drop_registered_matrix_unit":("marginal","hits(xs,pick,i)==scale*#[trigger] ys[i].1","hits(xs,pick,i)<=scale*#[trigger] ys[i].1"),
}
EXTERNAL_FILES=(
    "proof/ideal-attestation/coupling.rs","proof/ideal-attestation/causal_trial_sampling.rs",
    "proof/ideal-attestation/causal_coin_tree.rs","proof/ideal-attestation/measured_application_endpoints.rs",
    "proof/ideal-attestation/measured_application.rs","proof/ideal-attestation/reached_packet_application.rs",
    "proof/ideal-attestation/unconditioned_packet_application.rs","proof/ideal-attestation/setup_population_complete.rs",
    "proof/ideal-attestation/measured_prefix_kernel.py","proof/release-workload-estimate/guard.rs",
    "proof/release-workload-estimate/application_workload.py","proof/release-workload-estimate/population.py",
    "proof/release-workload-estimate/fixtures.py","proof/interleaved-issued-application/check.py",
    "proof/interleaved-issued-application/runtime.py","proof/interleaved-issued-application/vectors.rs",
)


def check(root,verus,scratch,verified):
    parent=load("verify_old_bank",root/"proof/interleaved-issued-application/check.py")
    evidence={k:json.loads((root/k).read_bytes()) for k in PINS}
    for k,v in PINS.items():
        if sha(root/k)!=v:raise ValueError("different selected parent "+k)
    original=parent.verify_inputs(root,verus)
    deps=parent.imports(root,verus,scratch/"deps",verified,original[parent.MODEL])
    tree=scratch/"joined";tree.mkdir()
    p,entry=stage(root,tree)
    oldstage=evidence[ISSUED]["staged_sha256"]
    for name,digest in oldstage.items():
        if name in ("joint.rs","lib.rs"):
            data=(tree/name).read_bytes()
            tail=b"\nverus!{pub proof fn sum_map" if name=="joint.rs" else b"pub mod app;pub mod guard;"
            if data.count(tail)!=1 or __import__("hashlib").sha256(data.split(tail,1)[0]).hexdigest()!=digest:
                raise ValueError("different original bank prefix "+name)
        elif sha(tree/name)!=digest:raise ValueError("different original bank module "+name)
    cmd=p.command(verus,deps,tree)
    positive=p.run([*cmd,"--no-cheating","--compile",entry],tree)
    totals=p.COUNT.search(positive.stdout)
    if positive.returncode or not totals or "partial verification" in positive.stdout:raise ValueError(positive.stdout[-4000:])
    print(f"combined strict obligations: {totals[1]}",file=sys.stderr,flush=True)
    negatives={}
    for label,(module,old,new) in NEGATIVE.items():
        path=tree/(module+".rs");saved=path.read_text()
        try:
            path.write_text(p.replace(saved,old,new));bad=p.run([*cmd,"--verify-only-module",module,entry],tree)
        finally:path.write_text(saved)
        found=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",bad.stdout,re.M)
        if not found or not bad.returncode or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",bad.stdout) or re.search(r"error\[E|timed? ?out|resource limit|internal error",bad.stdout,re.I):
            raise ValueError(label+" did not reject semantically\n"+bad.stdout[-4200:])
        negatives[label]=found[1]
        print("rejected "+label,file=sys.stderr,flush=True)
    streams,native=capture(root,scratch,deps,verus,tree/"libinterleaved.rlib")
    if sha(HERE/"captures.json")!=refine.hashed(streams):raise ValueError("recorded bank run differs from published capture")
    print("fresh ordinary executable recordings matched",file=sys.stderr,flush=True)
    profiles,rejected=cases.run(root,streams)
    return {"schema":"joint-workload-refinement/v1","source_revision":BASE,"parents_sha256":PINS,
            "tools_sha256":evidence[ISSUED]["tools_sha256"],"rustc_sha256":evidence[ISSUED]["rustc_sha256"],
            "strict_no_cheating":int(totals[1]),"inherited_strict_no_cheating":evidence[ISSUED]["imported_strict_no_cheating"],
            "semantic_controls":negatives,"inputs_sha256":{**{"proof/joint-workload-refinement/"+p.name:sha(p) for p in HERE.iterdir()
                    if p.is_file() and p.name!="evidence.json"},**{k:sha(root/k) for k in EXTERNAL_FILES}},
            "staged_sha256":{p.name:sha(p) for p in tree.glob("*.rs")},"ordinary_recording":native,
            "profiles":profiles,"rejected_inputs":rejected,
            "scope":{"edge":"outer_reference_to_issued","source":"Prefix.actual and fair suffix tapes",
                     "matched_submeasure":"Prefix.setup and same fair suffix tapes","packet_selector":"original dummy arm first guard refusal",
                     "joint_observer":"address, signal, directional public bytes and chronological private replies",
                     "source_trial_correspondence":"required","target_trial_correspondence":"required",
                     "joint_packet_association":"required","efficient_common_observer":"required for cryptographic application",
                     "deployment_population":None,"production_epsilon":None}}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--verus",type=Path,required=True)
    p.add_argument("--sources",type=Path,default=HERE.parents[1]);p.add_argument("--verified-imports",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="joint-workload-") as tmp:
        out=check(a.sources.resolve(),a.verus.resolve(),Path(tmp),a.verified_imports.resolve() if a.verified_imports else None)
    text=json.dumps(out,sort_keys=True,indent=2)+"\n"
    if a.output:a.output.write_text(text)
    else:print(text,end="")

if __name__=="__main__":main()
