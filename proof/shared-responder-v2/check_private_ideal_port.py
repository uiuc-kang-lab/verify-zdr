#!/usr/bin/env python3
"""Check the two private completion operations on one preselected, admitted request."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import check_anonymous_application as v2
import stage_private_ideal_port as stage

ROOT=v2.previous.joined.ROOT
HERE=v2.HERE
IDEAL=ROOT/"proof/ideal-attestation"
PRIOR=HERE/"anonymous-application-evidence.json"
PIN="49ced2ebc91732218423386c62ef2e40299ab1e782d51e45dc76bcf0d0a0d256"
OLD={
    IDEAL/"joint_port_delivery_evidence.json":"add191e6b1bc6372e325cbabee2211521f210a784cb357952b7e7fc6f3e4a896",
    IDEAL/"joint_environment_evidence.json":"e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729",
}
CONTROLS=(
    ("swap_the_privately_chosen_id","connect","Connected{account:row.client,id}","Connected{account:row.client,id:[0u8;8]}"),
    ("submit_other_bytes_to_old_account","Connected::submit","self.account.submit(l,&body)","self.account.submit(l,&[])"),
    ("address_a_different_v2_receipt","after_receipt","app.complete(socket)","app.complete(socket^1)"),
    ("discard_the_actual_old_private_return","after_receipt","let actual=joint_port_delivery::deliver(&mut account,l);",
        "let _lost=joint_port_delivery::deliver(&mut account,l);let actual:Option<PrivateResponse>=None;"),
    ("lose_private_record_on_completed_receipt","after_receipt","if !completed{return (false,Ghost(None));}","if completed{return (false,Ghost(None));}"),
    ("discard_a_returned_record_on_the_private_channel","after_receipt","if let Some(x)=actual {","if let Some(x)=None::<PrivateResponse> {"),
)

def snapshot(entries):
    return {n:{str(f.relative_to(root.parent)):stage.sha(f) for f in sorted(root.parent.rglob("*.rs*")) if f.is_file()}
            if n in ("ideal_port_boundary","application_scheduler","joint_environment",stage.APP)
            else {root.name:stage.sha(root)} for n,(root,_) in entries.items() if n in
            ("ideal_port_boundary","application_scheduler","joint_environment","joint_port_delivery",stage.APP)}

def assemble(work):
    receipt=v2.parent.parent.parent.parent.cut.receipt(PRIOR,PIN)
    for path,want in OLD.items():
        if stage.sha(path)!=want:
            raise ValueError("different private experiment predecessor "+path.name)
        data=json.loads(path.read_bytes())
        for name,digest in data.get("inputs_sha256",data.get("input_sha256",{})).items():
            if stage.sha(ROOT/name)!=digest:
                raise ValueError("changed private experiment input "+name)
    v2_work=work/"v2"
    v2_work.mkdir()
    _,family=v2.stage(v2_work)
    if v2.source_hashes(v2_work,family)!=receipt["verified_trees_sha256"]:
        raise ValueError("different V2 source closure")
    nodes=v2.closure(family)
    root,deps=nodes.pop("owned_application")
    legacy=stage.legacy(ROOT,work)
    nodes.update(legacy)
    nodes[stage.APP]=(stage.application(root,work/"joined"),(*deps,*legacy))
    counts={n:c for n,c in receipt["verified"].items() if n!="owned_application"}
    counts.update(ideal_port_boundary=707,application_scheduler=263,joint_environment=34,joint_port_delivery=2)
    counts[stage.APP]=receipt["verified"]["owned_application"]+6
    return receipt,nodes,counts

def controls(work,entries,verus):
    root,deps=entries[stage.APP]
    target=root.with_name(stage.ARTICLE.name)
    original=target.read_text()
    flags=v2.previous.returned.parent.tools.verify_flags(verus,work/"exports",stage.APP,deps)
    failed={}
    for label,method,old,new in CONTROLS:
        target.write_text(stage.once(original,old,new))
        try:
            rc,log=v2.previous.base.checked([*flags,"--verify-only-module","borrowed_ideal_receipt","--verify-function",method,root],work)
        finally:
            target.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",log,re.M)
        if (rc!=1 or not error or not re.search(r"--> [^\n]*borrowed_ideal_receipt\.rs:\d+:\d+",log)
            or not re.search(r"verification results:: 0 verified, [1-9]\d* errors?",log)
            or re.search(r"timeout|rlimit|timed? ?out|error\[E|internal compiler error",log,re.I)):
            raise ValueError("unexpected mutation result "+label+"\n"+log)
        failed[label]=error[1]
    return failed

def registry(path):
    pkgs=tomllib.loads(path.read_text())["package"]
    return {(p["name"],p["version"],p["source"],p["checksum"]) for p in pkgs if p.get("source","").startswith("registry+")}

def ordinary(work,entries):
    cargo=work/"ordinary"
    cargo.mkdir()
    nodes={n:(root,tuple(d for d in deps if d!="tokenizer_std_specs")) for n,(root,deps) in entries.items() if n!="tokenizer_std_specs"}
    vstd=ROOT/".tools/verus-source/source/vstd"
    for n,(root,deps) in nodes.items():
        pkg=cargo/n
        pkg.mkdir()
        text=f'[package]\nname="{n}"\nversion="0.1.0"\nedition="2021"\n[lib]\npath={json.dumps(str(root))}\n[dependencies]\n'
        text+='vstd={path='+json.dumps(str(vstd))+'}\n'
        text+=''.join(f'{d}={{path="../{d}"}}\n' for d in deps)
        if n=="confined_inference":
            text+='[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        (pkg/"Cargo.toml").write_text(text)
    (cargo/"Cargo.toml").write_text('[workspace]\nresolver="2"\nmembers='+json.dumps(list(nodes))+'\n')
    lock=ROOT/"tee/Cargo.lock"
    shutil.copyfile(lock,cargo/"Cargo.lock")
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    selected=registry(cargo/"Cargo.lock")
    if not selected or not selected<=registry(lock):
        raise ValueError("different compiler dependencies")
    cmd=["cargo","check","--offline","--locked","--release","--quiet","-p",stage.APP]
    result=subprocess.run(cmd,cwd=cargo,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if result.returncode:
        raise ValueError(result.stdout)
    return [list(p) for p in sorted(selected)]

def evidence(receipt,entries,counts,rejections,packages):
    sources={HERE.name+"/"+p.name:stage.sha(p) for p in (Path(__file__),*stage.INPUTS)}
    sources={"proof/"+p:h for p,h in sources.items()}
    sources.update({str(path.relative_to(ROOT)):stage.sha(path) for path in (PRIOR,*OLD,IDEAL/"joint_port_delivery.rs",
        IDEAL/"joint_environment.rs",IDEAL/"joint_routing.rs",ROOT/"tee/boundary/src/finite_oracle.rs",ROOT/"tee/Cargo.lock")})
    return {"verified":counts,"dependency_closure":{n:list(deps) for n,(_,deps) in entries.items()},
            "mutations":rejections,"ordinary_cargo_check_registry":packages,"archived_revision":stage.LEGACY,
            "original_private_port_evidence":stage.LEGACY_RECEIPT,"verified_v2_parent":PIN,
            "archived_scheduler_offer_sha256":stage.sha(entries["application_scheduler"][0].parent/"../../tee/boundary/src/offer.rs"),
            "joined_source_sha256":snapshot(entries),"source_sha256":sources,
            "tools_sha256":receipt["tools_sha256"],"rustc_sha256":receipt["rustc_sha256"]}

def replay(work):
    receipt,entries,expected=assemble(work)
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if stage.sha(rustc)!=receipt["rustc_sha256"] or any(stage.sha(verus.parent/n)!=h for n,h in receipt["tools_sha256"].items()):
        raise ValueError("different proof tools")
    original=snapshot(entries)
    counts=v2.previous.returned.verify(work,entries,verus,expected)
    rejected=controls(work,entries,verus)
    packages=ordinary(work,entries)
    if snapshot(entries)!=original:
        raise ValueError("source changed during checks")
    return evidence(receipt,entries,counts,rejected,packages)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",type=Path,help="retain the fresh verification tree")
    args=parser.parse_args()
    if args.work:
        args.work.mkdir()
        result=replay(args.work.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="private-ideal-port-") as temp:
            result=replay(Path(temp))
    print(json.dumps(result,sort_keys=True,indent=2))
