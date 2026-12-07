#!/usr/bin/env python3
"""Check the actual client approval prefix and the origin and address of every honest first flight."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import stage_approved_first as stage
from check_retained_wire import ROOT,base,command,epoch,source_tree

parent = stage.parent
HERE = parent.HERE
FIXTURE = HERE/"approved_first_vectors.rs"
EXPECTED = "two interleaved native handshakes and opened requests, 12 policy and evidence rejections, origin, budget, silence and fault schedules"
CONTROLS = {
    "client_prefix.rs": {
        "skip_policy_result": ("if result.is_err() { return None; }","if false { return None; }"),
        "skip_configuration_check": ("if !same_digest(&configuration, &offer.deployment[3])", "if false"),
    },
    "approval_book.rs": {
        "ignore_challenge": ("same_digest(&t.nonce,nonce) && policy::same_bytes", "policy::same_bytes"),
        "prefer_first_duplicate": ("return Pick::Ambiguous;", "return Pick::One(old);"),
    },
    "approved_first.rs": {
        "build_with_key_as_binding": ("c.build_initiator(&approval.key,&approval.binding)", "c.build_initiator(&approval.key,&approval.key)"),
        "enroll_on_context_zero": ("let ctx=self.table[index].context();", "let ctx=0usize;"),
        "ask_on_attempt_zero": ("self.run.traffic(id,Payload::First,None)", "self.run.traffic(0,Payload::First,None)"),
        "allow_unapproved_first": ("if matches!(p,Payload::First){return (None,None);}", ""),
    },
}


def native(work,entries,weights):
    cargo = work/"cargo"
    cargo.mkdir()
    boundary = entries["confined_boundary"][0].parent.parent
    (cargo/"boundary").symlink_to(boundary,target_is_directory=True)
    epoch.package(cargo,boundary)
    # Reuse the public deterministic coins and simulated report provider from
    # the pinned native packet experiment. The adapters and Noise code are real.
    original = parent.reg.wire.FIXTURE.read_text()
    prelude = original[original.index("struct Coins("):original.index("type Channel=")]
    fixture = cargo/"vectors.rs"
    fixture.write_text(prelude+FIXTURE.read_text())
    manifest = cargo/"Cargo.toml"
    root = stage.once(manifest.read_text(),str(epoch.VECTORS),str(fixture))
    paths = {"confined_boundary":cargo/"boundary"}
    def dependency(n):
        package = ',package="confined-boundary"' if n=="confined_boundary" else ""
        return f'{n}={{path={json.dumps(str(paths[n]))}{package}}}\n'
    for n,(path,deps) in entries.items():
        if n in ("tokenizer_std_specs","confined_boundary"):
            continue
        directory = cargo/n
        directory.mkdir()
        paths[n] = directory
        content = (f'[package]\nname="{n}"\nversion="0.1.0"\nedition="2021"\n[lib]\npath={json.dumps(str(path))}\n'
                   f'[dependencies]\nvstd={{path={json.dumps(str(ROOT/".tools/verus-source/source/vstd"))}}}\n')
        content += "".join(dependency(d) for d in deps if d!="tokenizer_std_specs")
        if n=="confined_inference":
            content+='[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        (directory/"Cargo.toml").write_text(content)
        root+=dependency(n)
    manifest.write_text(root)
    target = cargo/"target"
    command(["cargo","build","--offline","--release","--target-dir",target,"--bin","measured-handshake-vectors"],cargo)
    used = epoch.registry(cargo/"Cargo.lock")
    if not used or not used<=epoch.registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("fixture registry differs from the selected client lock")
    actual = command([target/"release/measured-handshake-vectors",weights],cargo).strip()
    if actual!=EXPECTED:
        raise ValueError("unexpected honest-client replay: "+actual)
    return actual,len(used)


def replay(work,weights):
    receipt,entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    if base.sha(rustc)!=receipt["rustc_sha256"] or any(base.sha(verus.parent/n)!=h for n,h in receipt["tools_sha256"].items()):
        raise ValueError("different selected tools")
    if base.sha(weights)!=receipt["public_checkpoint_sha256"]:
        raise ValueError("different checkpoint")
    path,deps = entries["approved_first"]
    counts = parent.verify(work,{n:v for n,v in entries.items() if n!="approved_first"},verus)
    ex=work/"exports"
    flags=[verus,"--no-cheating","--crate-type","lib","--rlimit","60","--num-threads","3","--triggers-mode","silent",
           "--crate-name","approved_first","--out-dir",ex,"-L",f"dependency={ex}",*parent.libraries(ex,deps,verify=True)]
    counts["approved_first"]=base.strict([*flags,"--compile","--export",ex/"approved_first.vir",path],work)
    for name,controls in CONTROLS.items():
        parent.reg.enrolled.reject(work,path.with_name(name),controls,[*flags,path],full_count=counts["approved_first"])
    hashes={n:base.sha(p) for n,(p,_) in entries.items()}
    folders={n:source_tree(entries[n][0].parent) for n in ("approved_first","run_custody","confined_boundary","external_continuation","public_external")}
    runtime,packages=native(work,entries,weights)
    files=[Path(__file__),Path(stage.__file__),stage.RECEIPT,FIXTURE,HERE/"approved_schedule.rs.in",
           HERE/"approval_book.rs",HERE/"approved_first.rs",ROOT/"tee/Cargo.lock",ROOT/"tee/src/channel.rs",ROOT/"tee/src/noise.rs",
           parent.reg.wire.FIXTURE,ROOT/"tee/boundary/src/client.rs",Path(epoch.__file__)]
    return {"verified":counts,"native_execution":runtime,"registry_packages":packages,"public_checkpoint_sha256":receipt["public_checkpoint_sha256"],
            "rejected_changes":sorted(k for controls in CONTROLS.values() for k in controls),"staged_source_sha256":hashes,
            "staged_trees_sha256":folders,"native_trees_sha256":{n:source_tree(ROOT/n) for n in ("tee/src","tee/vendor/snow")},"tools_sha256":receipt["tools_sha256"],"rustc_sha256":receipt["rustc_sha256"],
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in files}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",required=True,type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),sort_keys=True,indent=2))
