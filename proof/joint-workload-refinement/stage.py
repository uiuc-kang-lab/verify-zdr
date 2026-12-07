"""Install actual ordinary experiment definitions in the selected typed joint-environment crate."""
from hashlib import sha256
import importlib.util
from pathlib import Path
import shutil
HERE=Path(__file__).resolve().parent
BASE="eed4b4267a0007a36b50205a42988f1b7a04919e"
APP="proof/release-workload-estimate/evidence.json"
ISSUED="proof/interleaved-issued-application/evidence.json"
SETUP="proof/ideal-attestation/setup_population_evidence.json"
PINS={APP:"27f2dfd0a323514e8e5900345076c956c363ddba83efbb972648e864dcc5078e",
      ISSUED:"bd81d8f911e691e536085ee113248a5e6a63ce9e4cc3a595788bfeb80cbe5c0b",
      SETUP:"8d82326c7ded9268fd7b8267d20bf70bf56462a01bf1a0c0537401ecde24a581"}
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def sha(p):return sha256(p.read_bytes()).hexdigest()
def decl(s,anchor):
    if s.count(anchor)!=1:raise ValueError("nonunique declaration "+anchor)
    start=s.index(anchor);i=s.index('{',start);n=1;i+=1
    while n:
        n+=(s[i]=='{')-(s[i]=='}');i+=1
    return s[start:i]+'\n'
def stage(root,d):
    p=load("r19_issued",root/"proof/interleaved-issued-application/check.py")
    lib=p.stage(root,d); base=root/"proof/ideal-attestation"
    def src(n):return (base/n).read_text()
    sampling=src("causal_trial_sampling.rs");coins=src("causal_coin_tree.rs");ends=src("measured_application_endpoints.rs")
    measured=src("measured_application.rs");kernel=src("coupling.rs")
    parts=["use crate::joint::*;use crate::joint::finite_oracle::{Law,weight,expectation,power};use vstd::prelude::*;verus!{\n"]
    for text,patterns in [(kernel,["pub type Outcome<","pub type Row<","pub type Kernel<","pub type Scheduler<","pub type Own<"]),
                          (coins,["pub type Tape ="]),(ends,["pub type End<"]),(sampling,["pub type Observer<"]),(measured,["pub type Transcript<"])]:
        for t in patterns:parts.append(next(l for l in text.splitlines() if l.startswith(t))+'\n')
    for text,names in [(kernel,["pub open spec fn first_difference<"]),(src("reached_packet_application.rs"),["pub open spec fn transfer("]),(src("unconditioned_packet_application.rs"),["pub open spec fn least("]),(coins,["pub open spec fn children(","pub open spec fn fair("]),
        (sampling,["pub struct Strategies<","pub struct Sampling<","pub struct Horizon ","impl Horizon {","pub open spec fn sample<","pub open spec fn copies<","pub open spec fn tickets<"]),
        (ends,["pub open spec fn bind<","pub open spec fn matched_tree<","pub open spec fn ends<","pub open spec fn own_tree<","pub open spec fn own_ends<","pub struct Prefix<"]),
        (measured,["pub struct Viewer<","impl<V,P,U,A> Viewer<","pub open spec fn record<","pub open spec fn experiment<","pub open spec fn accept<"])]:
        for a in names:
            segment=decl(text,a)
            if a.startswith("pub struct "):
                # Preserve the original positivity declarations as well as the body.
                head=text[:text.index(a)].splitlines()
                while head and head[-1].startswith("#[verifier::reject_recursive_types"):
                    segment=head.pop()+'\n'+segment
            parts.append(segment)
    parts+=["impl<S,V,A> Prefix<S,V,A>{\n"]+[decl(ends,"pub open spec fn "+n+"(") for n in ("leaves","total","bad","actual","route","setup")]+["}\n}\n"]
    (d/"app.rs").write_text("".join(parts))
    m=(root/"proof/release-workload-estimate/guard.rs").read_text()
    (d/"guard.rs").write_text("use vstd::prelude::*;verus!{pub type Row=(u8,u64);"+decl(m,"pub open spec fn fits(")+decl(m,"pub open spec fn cut(")+"}")
    joint=d/"joint.rs"
    with joint.open("a") as out:
        out.write("\nverus!{pub proof fn sum_map<X,Y>(rows:Law<X>,p:spec_fn(X)->Y,f:spec_fn(Y)->nat) ensures expectation(pushforward(rows,p),f)==expectation(rows,|x:X|f(p(x))){weighted_push(rows,p,f);}}")
    for name in ("marginal","bridge"):
        shutil.copyfile(HERE/(name+".rs"),d/(name+".rs"))
    lib.write_text(lib.read_text()+"pub mod app;pub mod guard;pub mod marginal;pub mod bridge;\n")
    return p,lib
