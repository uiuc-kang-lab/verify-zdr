"""Replay the sharp finite-observer bound for the scoped stateful issuer."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PRIOR = ROOT / "proof/application-issuance-refinement"
IDEAL = ROOT / "proof/ideal-attestation"
sys.path.insert(0, str(PRIOR))
import check_issuance as ir
from examples import examples

PARENTS = {
    PRIOR / "evidence.json": "10aa203777f671ec8335ce6514e5ae936338d3eebdd87de08aa6e27f8574dc0a",
    IDEAL / "header_overlap_evidence.json": "786a693cc6e003fe82353e58fd4d3be3a1cfa96a0528f6e2d913b559f8e06706",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parents(verus):
    for path,digest in PARENTS.items():
        if sha(path)!=digest:
            raise ValueError("different parent: "+path.name)
        receipts=json.loads(path.read_bytes())
        for group in ("inputs_sha256","parents_sha256"):
            for name,pin in receipts[group].items():
                if sha(ROOT/name)!=pin:
                    raise ValueError("different parent source: "+name)
        for name,pin in receipts["tools_sha256"].items():
            if sha(verus.parent/name)!=pin:
                raise ValueError("different tool: "+name)


def stage(work):
    entry=ir.stage(work)
    previous=json.loads((PRIOR/"evidence.json").read_bytes())
    for name,pin in previous["staged_sha256"].items():
        if sha(entry.with_name(name))!=pin:
            raise ValueError("different issuer experiment: "+name)
    for name in ("law.rs","issuer.rs"):
        shutil.copyfile(HERE/name,entry.with_name(name))
    shutil.copyfile(IDEAL/"header_overlap.rs",entry.with_name("issuer_overlap.rs"))
    with entry.open("a") as output:
        output.write('\n#[path="issuer_overlap.rs"] pub mod issuer_overlap;\ninclude!("law.rs");\ninclude!("issuer.rs");\n')
    return entry


def verify(w,v):
    entry=stage(w/"coupled")
    count=ir.packed.strict([*ir.flags(w,v),"--no-cheating",entry],w)
    return entry,count


CONTROLS = (
    ("lose_negative_refinement", "law.rs", "issuance_law", "partition",
     "else if s<0 && old(x) {(-s) as nat}", "else if s<0 && old(x) {0nat}"),
    ("charge_duplicate_atoms", "law.rs", "issuance_law", "partition",
     "if support(prior).contains(x) {0nat} else {penalty(a,b,old,x)}", "penalty(a,b,old,x)"),
    ("charge_an_unreached_query", "issuer.rs", "issuance_coupling", "step",
     "match q {None=>bs,Some(c)=>bs.push((c,r))}", "match q {None=>bs.push((q.unwrap(),r)),Some(c)=>bs.push((c,r))}"),
    ("reset_hidden_issuer", "issuer.rs","issuance_coupling","ideal_path",
     "let (next,result,_)=f(state,t.private[i],p,q,t.coins[i]);",
     "let (next,result,_)=f(t.initial,t.private[i],p,q,t.coins[i]);"),
    ("drop_malformed_status", "issuer.rs", "issuance_coupling", "lossless",
     "VisibleOperation::Malformed=>Return::Malformed,_=>Return::Missing", "VisibleOperation::Malformed=>Return::Missing,_=>Return::Missing"),
    ("drop_schedule_loss", "issuer.rs", "issuance_coupling", "accounting",
     "(schedule+law::increment(a,b,prior(i),next_query(i),forget_query()),",
     "(schedule,"),
    ("drop_return_loss", "issuer.rs", "issuance_coupling", "accounting",
     "feedback+law::increment(a,b,next_query(i),prior(k),next_query(i)))", "feedback)"),
)


def controls(w,v,entry):
    outcomes={}
    for name,filename,module,function,before,after in CONTROLS:
        source=entry.with_name(filename)
        original=source.read_text()
        if original.count(before)!=1:
            raise ValueError("ambiguous mutation "+name)
        source.write_text(original.replace(before,after))
        try:
            flags=[arg for arg in ir.flags(w,v) if arg!="--no-cheating"]
            rc,log=ir.packed.capture([*flags,"--verify-only-module",module,"--verify-function","*"+function,entry],w,ok=False)
        finally:
            source.write_text(original)
        err=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)
        summary=re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
        if (not rc or not err or not summary or filename+":" not in log
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong rejection for "+name+"\n"+log)
        outcomes[name]=err[1]
    return outcomes


def finish(w,v,counts,driver):
    old=json.loads((PRIOR/"evidence.json").read_bytes())
    if counts!=old["strict_addressed_prerequisites"] or driver!=old["strict_query_driver"]:
        raise ValueError("different prerequisites")
    entry,count=verify(w,v)
    inputs=(Path(__file__).resolve(), HERE/"issuer.rs", HERE/"law.rs", HERE/"examples.py",
            PRIOR/"check_issuance.py", PRIOR/"refinement.rs", IDEAL/"header_overlap.rs",
            ROOT/"tee/boundary/src/receipt_public_law.rs", ROOT/"tee/boundary/src/finite_oracle.rs")
    return {
        "claim":"Sharp variation of the complete normalized restricted issuer log equals the sum of the stop/next-claim and reached-return refinement charges.",
        "result":"The bound is attained by a Boolean observer of the original visible operations. No paired histories or pointwise feedback equality are required.",
        "parents_sha256":{str(p.relative_to(ROOT)):h for p,h in PARENTS.items()},
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
        "tools_sha256":old["tools_sha256"],
        "selected_game_sha256":old["selected_game_sha256"],
        "strict_prerequisites":counts,"strict_query_driver":driver,"strict_join":count,
        "staged_sources_sha256":{p.name:sha(p) for p in (entry,entry.with_name("issuer_overlap.rs"),
                                  entry.with_name("issuer.rs"),entry.with_name("law.rs"),entry.with_name("refinement.rs"))},
        "controls":controls(w,v,entry),"regressions":examples(),
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=parser.parse_args()
    if not args.verus:
        parser.error("supply --verus or source scripts/env.sh")
    v=args.verus.resolve()
    parents(v)
    with tempfile.TemporaryDirectory(prefix="issuance-coupling-") as tmp:
        w=Path(tmp)
        counts=ir.parent.prior.joint.dependencies(w,v)
        driver=ir.parent.driver(w,v)
        evidence=finish(w,v,counts,driver)
    print(json.dumps(evidence,sort_keys=True,indent=2))
