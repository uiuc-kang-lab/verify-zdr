#!/usr/bin/env python3
"""Qualify statically enrolled, witness-backed attacker-owned NK submissions."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import check_prelude as prelude

HERE = prelude.base.HERE
ROOT = prelude.base.ROOT
TEMPLATE = HERE / "owned.rs.in"
LINK = """
verus! {
impl<P:Primitives> Channel<P> {
    pub(crate) fn owner_link(&self)->(v:(Session,[u8;48],[u8;48]))
        ensures v.0==self.session(),self.transcript()==seq![v.1@,v.2@],
    {(self.session,self.first,self.second)}
}
}
"""
def one(text, old, new):
    if text.count(old)!=1:
        raise ValueError("changed owned path anchor: "+old)
    return text.replace(old,new)


def stage(work):
    original, measured, body_hash = prelude.stage(work)
    if not measured.endswith("\n}\n"):
        raise ValueError("changed measured module delimiter")
    (work/"src/effects.rs").write_text(original+"\n"+measured[:-2]+TEMPLATE.read_text()+"}\n")
    nk = work/"src/noise_nk.rs"
    nk.write_text(nk.read_text()+LINK)
    path=work/"src/composition.rs"
    source=path.read_text()
    cut=source[source.index("pub fn serve<T: Transport, H: Handler>"):source.index("/// Construct and encrypt")]
    lifted=one(cut,"pub fn serve<T:", "pub(crate) fn serve_registered<T:")
    lifted=one(lifted,"maximum_request: usize, maximum_response: usize)","maximum_request: usize, maximum_response: usize, expected:&[u8])")
    # Strengthen the authenticated witness in both branches. The actual sole
    # extra gate is immediately after production validation and before admission.
    lifted=one(lifted, "    ensures final(gate).valid()", """    ensures final(handler).calls()==old(handler).calls() || final(handler).calls().len()==old(handler).calls().len()+1,
        final(gate).valid()""")
    old="old(transport).incoming(ciphertext@) == Some(accepted)"
    if lifted.count(old)!=2:
        raise ValueError("changed call or successful output witness")
    lifted=lifted.replace(old,old+" && accepted==expected@")
    lifted=one(lifted,"    let ghost accepted = request@;","""    if !crate::policy::same_bytes(request,expected) {gate.fail();return Err(Failure::Protocol);}
    let ghost accepted = request@;""")
    path.write_text(source+"\nverus! {\n"+lifted+"}\n")
    return {"copied_production_exchange":prelude.hashlib.sha256(cut.encode()).hexdigest(),"copied_measured_prefix":body_hash}

def native(work, cargo):
    """Build via the same normal macro erasure as the service."""
    import tomllib
    boundary=work/"boundary"
    boundary.mkdir()
    stage(boundary)
    vstd=ROOT/".tools/verus-source/source/vstd"
    def cargo_package(name, lib, deps):
        path=work/name;path.mkdir(exist_ok=True)
        manifest=f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n[lib]\npath={json.dumps(str(lib))}\n[dependencies]\n'+deps
        (path/"Cargo.toml").write_text(manifest)
    cargo_package("confined-boundary",boundary/"src/lib.rs",
                  f'vstd={{path={json.dumps(str(vstd))},default-features=false}}\n')
    snow=f'{{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-curve25519","use-sha2","use-chacha20poly1305","use-getrandom"]}}'
    deps=f'confined-boundary={{path={json.dumps(str(work/"confined-boundary"))}}}\nsnow={snow}\nsha2="=0.10.9"\nzeroize={{version="=1.8.2",features=["alloc"]}}\n'
    cargo_package("confined-tee",ROOT/"tee/src/lib.rs",deps)
    manifest=work/"Cargo.toml"
    manifest.write_text('[package]\nname="owned-vectors"\nversion="0.1.0"\nedition="2021"\n[[bin]]\nname="owned-vectors"\npath='+json.dumps(str(HERE/"owned_vectors.rs"))+'\n[dependencies]\n'+deps+'confined-tee={path="confined-tee"}\n')
    lock=ROOT/"tee/Cargo.lock"
    shutil.copyfile(lock,work/"Cargo.lock")
    result=subprocess.run([cargo,"build","--release","-j1","--offline","--message-format=json",
                           "--manifest-path",manifest,"--target-dir",work/"target"],cwd=work,text=True,capture_output=True)
    if result.returncode:
        msgs=[json.loads(l)["message"]["rendered"] for l in result.stdout.splitlines() if l.startswith("{") and json.loads(l)["reason"]=="compiler-message" and json.loads(l)["message"]["level"]=="error"]
        raise ValueError("runtime compilation failed\n"+"\n".join(msgs)+result.stderr[-1800:])
    artifacts=[json.loads(l) for l in result.stdout.splitlines() if l.startswith("{")]
    binary,=[a["executable"] for a in artifacts if a["reason"]=="compiler-artifact" and a["target"]["name"]=="owned-vectors" and a["executable"]]
    def pkgs(p):
        return {(v["name"],v["version"],v["checksum"]) for v in tomllib.loads(p.read_text())["package"] if "checksum" in v}
    used=pkgs(work/"Cargo.lock")
    if not used or not used<=pkgs(lock):
        raise ValueError("runtime resolved packages absent from release lock")
    run=subprocess.run([binary],cwd=work,text=True,capture_output=True)
    if run.returncode:raise ValueError(run.stderr[-2200:])
    counts=json.loads(run.stdout)
    if counts!={"authorized_deliveries":15,"partial_or_failed_writes":8,"rejected_wire_or_reuse":14,
                "roster_rejections":3,"oversize_registrations_rejected":1}:
        raise ValueError("incomplete paired transport coverage: "+str(counts))
    lib,=[Path(f) for a in artifacts if a["reason"]=="compiler-artifact" and a["target"]["name"]=="confined_boundary"
          for f in a["filenames"] if f.endswith(".rlib")]
    directories=sorted({str(Path(f).parent) for a in artifacts if a["reason"]=="compiler-artifact" for f in a["filenames"]})
    flags=["rustc","--edition=2021","--crate-type","lib","--emit","metadata","--extern",f"confined_boundary={lib}"]
    for directory in directories:flags+=["-L",f"dependency={directory}"]
    prefix="use confined_boundary::{noise_nk::{Channel,Primitives},composition::Handler,effects::measured_prelude::{Established,owned::*}};\n"
    file=work/"outside.rs"
    file.write_text(prefix+"fn permitted() {let _=Roster::new(vec![true,false]);}\n")
    capture([*flags,file],work)
    cases={
        "mint_from_unclassified_established":("fn mint<C:Primitives>(s:Established<Channel<C>>){let _=s.transport;}","E0616"),
        "reclassify_honest":("fn alter(r:&mut Roster){r.members[0]=true;}","E0616"),
        "retag_owner":("fn retag<C:Primitives>(mut t:Ticket<C>){t.label.client=0;}","E0616"),
        "extract_responder":("fn raw<C:Primitives,H:Handler>(r:Ready<C,H>){let _=r.transport;}","E0616"),
        "exchange_producer":("fn replace<C:Primitives,H:Handler>(r:&mut Ready<C,H>,h:H){r.function=h;}","E0616"),
        "reuse_ticket":("fn twice<C:Primitives>(t:Ticket<C>){drop(t);drop(t);}","E0382"),
        "decrypt_arbitrary_reply":("fn arbitrary<C:Primitives>(r:Reply<C>){r.receive(&[0u8;16]);}","E0061"),
    }
    rejected={}
    for name,(body,code) in cases.items():
        file.write_text(prefix+body+"\n")
        status,log=capture([*flags,file],work,required=False)
        if not status or f"error[{code}]" not in log:raise ValueError("missing compiler rejection "+name+"\n"+log[-1400:])
        rejected[name]=code
    return counts|{"registry_packages_matched":len(used),"compiler_controls":rejected}


def capture(args, work, *, required=True):
    p=subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=1800)
    output=p.stdout+p.stderr
    if required and p.returncode:raise ValueError("command failed\n"+output[-5000:])
    return p.returncode,output


def strict(args,work):
    _,out=capture(args,work)
    match=re.search(r"^verification results:: (\d+) verified, 0 errors\s*$",out,re.M)
    if not match or "partial verification" in out:raise ValueError("incomplete strict verification\n"+out[-1500:])
    return int(match[1])


CONTROLS={
    "authorize_honest_member":("owned","enroll"," || !roster.members[owner]",""),
    "reuse_attempt_serial":("owned","enroll","roster.next+=1","roster.next+=0"),
    "ignore_owner":("owned","submit","r.label.client!=t.label.client || ",""),
    "ignore_attempt":("owned","submit"," || r.label.attempt!=t.label.attempt",""),
    "ignore_binding":("owned","submit"," || !crate::same_digest(&s.binding,&t.session.binding)",""),
    "skip_first_flight":("owned","submit"," || !crate::policy::same_bytes(&first,&t.first)",""),
    "skip_second_flight":("owned","submit"," || !crate::policy::same_bytes(&second,&t.second)",""),
    "accept_foreign_ciphertext":("owned","submit","|| !crate::policy::same_bytes(wire,&t.cipher)","|| false"),
    "drop_opened_plaintext_guard":("composition","serve_registered","if !crate::policy::same_bytes(request,expected)","if false"),
    "substitute_registered_id":("owned","register","send_request(&mut peer,&id,body","send_request(&mut peer,&[0u8;8],body"),
    "return_different_owner":("owned","receive","Some((self.label,decoded))","Some((Label{client:0,attempt:self.label.attempt},decoded))"),
    "publish_unverified_decryption":("owned","receive","if !crate::policy::same_bytes(&decoded,&self.plain)","if false"),
    "release_after_failed_write":("owned","relay","completed:if ok {Some(answer)}","completed:if !ok {Some(answer)}"),
    "authorize_different_model_request":("producer","permitted","r.producer().shape(),t.submitted(),buf,end,",
                                         "r.producer().shape(),t.submitted().skip(1),buf,end,"),
}


def mutation(work,verify,file,label,function,old,new):
    original=file.read_text()
    file.write_text(one(original,old,new))
    try:
        status,log=capture([*verify,"--verify-function",function],work,required=False)
    finally:
        file.write_text(original)
    diag=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
    if (not status or not diag or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
         or not re.search(re.escape(file.name)+r":\d+:\d+",log) or re.search(r"error\[E|timeout|timed? ?out|rlimit|resource limit|internal error",log,re.I)):
        raise ValueError("expected semantic rejection for "+label+"\n"+log[-3200:])
    return {"function":function,"diagnostic":diag[1]}


def proof(work,verus):
    selected=stage(work)
    exports=work/"imports";exports.mkdir()
    common=[verus,"--crate-type","lib","--num-threads","1","--rlimit","60","--triggers-mode","silent"]
    stdlib=ROOT/"proof/stdlib/src/lib.rs"
    # This particular crate declares the reviewed external stdlib contracts,
    # so its explicit premise set is loaded by the same production entry point.
    _,std_log=capture([*common,"--crate-name","tokenizer_std_specs","--export",exports/"std.vir",
                       "--compile","--out-dir",exports,stdlib],work)
    if "0 errors" not in std_log:raise ValueError("stdlib contract export did not finish")
    def imports(name,vir):
        return ["--import",f"{name}={exports}/{vir}.vir","--extern",f"{name}={exports}/lib{name}.rlib"]
    std=imports("tokenizer_std_specs","std")+["-L",f"dependency={exports}"]
    inp=[*common,"--crate-name","confined_inference","--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"',*std]
    inf=strict([*inp,"--no-cheating","--compile","--export",exports/"inference.vir","--out-dir",exports,ROOT/"src/lib.rs"],work)
    bound=[*common,"--crate-name","confined_boundary"]
    entry=work/"src/lib.rs"
    boundary=strict([*bound,"--no-cheating","--compile","--export",exports/"boundary.vir","--out-dir",exports,entry],work)
    producer=work/"producer"
    shutil.copytree(ROOT/"tee/producer/src",producer)
    prodfile=producer/"lib.rs"
    prodfile.write_text(prodfile.read_text()+"\n"+(HERE/"owned_model.rs.in").read_text())
    prod=[*common,"--crate-name","confined_producer",*std,*imports("confined_inference","inference"),*imports("confined_boundary","boundary")]
    model=strict([*prod,"--no-cheating",prodfile],work)
    errs={}
    for label,(group,fn,old,new) in CONTROLS.items():
        if group=="producer":cmd=[*prod,"--verify-only-module","owned_model",prodfile];path=prodfile
        else:
            mod="effects::measured_prelude::owned" if group=="owned" else "composition"
            cmd=[*bound,"--verify-only-module",mod,entry]
            path=work/"src"/("effects.rs" if group=="owned" else "composition.rs")
        errs[label]=mutation(work,cmd,path,label,fn,old,new)
    return {"strict":{"boundary":boundary,"inference":inf,"producer":model},"semantic_controls":errs,
            "reviewed_stdlib_contracts":str(stdlib.relative_to(ROOT)),**selected}

def repository_inputs():
    paths=[TEMPLATE,HERE/"owned_model.rs.in",HERE/"owned_vectors.rs",Path(__file__).resolve(),
           HERE/"check_prelude.py",HERE/"check.py",HERE/"prelude.rs.in",HERE/"prelude-evidence.json",
           ROOT/"proof/noise-packets/length-dummy-evidence.json",ROOT/"assurance/security-experiment.md",
           ROOT/"scripts/verify-stdlib.sh",ROOT/"scripts/bootstrap.sh",ROOT/"scripts/env.sh",
           ROOT/"tee/Cargo.lock",ROOT/"tee/Cargo.toml",ROOT/"tee/boundary/Cargo.toml",ROOT/"tee/producer/Cargo.toml",
           ROOT/"tee/vendor/snow/Cargo.toml",ROOT/"tee/vendor/snow/build.rs"]
    for directory in ("tee/boundary/src","tee/producer/src","tee/src","tee/vendor/snow/src","src","proof/stdlib/src"):
        paths.extend((ROOT/directory).rglob("*.rs"))
    paths.extend((ROOT/"models/tokenizer").glob("*.bin"))
    return {str(p.relative_to(ROOT)):prelude.base.sha(p) for p in sorted(paths)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase",required=True,choices=("proof","runtime"))
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS",ROOT/".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--cargo",default="cargo")
    args=parser.parse_args()
    before=repository_inputs()
    with tempfile.TemporaryDirectory() as d:
        result=proof(Path(d),args.verus.resolve()) if args.phase=="proof" else native(Path(d),args.cargo)
    if before!=repository_inputs():raise ValueError("verification inputs changed during the run")
    print(json.dumps(result,indent=2,sort_keys=True))
