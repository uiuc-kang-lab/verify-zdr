"""Join the archived addressed private Ledger and V2 receipt gate without changing a network operation."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tarfile

HERE=Path(__file__).resolve().parent
ARTICLE=HERE/"borrowed_ideal_receipt.rs"
LEGACY="65860d75826199859529713c9b27b6df34f147ee"
LEGACY_RECEIPT="583bd87690c63347f0b735146a5da324b87bcaea6d1a109c11ed01458d289250"
INPUTS=(Path(__file__),ARTICLE)
APP="joint_v2_application"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def once(text,needle,replacement):
    if text.count(needle)!=1 or needle==replacement:
        raise ValueError("different source anchor "+needle)
    return text.replace(needle,replacement)

def stage_archived(archive,work):
    """Execute the original receipt stager in a separate Python process and import namespace."""
    noise=archive/"proof"/"noise-packets"
    sys.path.insert(0,str(noise))
    import check_ideal_port_events as old
    if not shutil.which("patch"):
        import check_protected_receipt_work as flow
        import check_service_receipt_observation as service
        stock=flow.capture
        def patch(args,cwd,*rest,**kwargs):
            if args[0]=="patch" and list(args[1:-1])==["-p1","--fuzz=0","--batch","-i"]:
                return stock(["git","apply","--unsafe-paths","--whitespace=nowarn",args[-1]],cwd,*rest,**kwargs)
            return stock(args,cwd,*rest,**kwargs)
        flow.capture=service.capture=patch
    path=noise/"ideal_port_events_evidence.json"
    if sha(path)!=LEGACY_RECEIPT:
        raise ValueError("different archived private-port receipt")
    verified=json.loads(path.read_bytes())
    boundary,scheduler=old.stage(work)
    for root,name in ((boundary,"staged_boundary"),(scheduler,"staged_scheduler")):
        actual={str(f.relative_to(root.parent)):sha(f) for f in root.parent.rglob("*.rs")}
        if actual!=verified[name]:
            raise ValueError("different archived source tree "+name)
    # Distinct crate identities prevent accidental use of one experiment's
    # Handler or channel type as the other's. Source bodies are otherwise intact.
    for f in scheduler.parent.rglob("*.rs"):
        f.write_text(f.read_text().replace("confined_boundary","ideal_port_boundary"))
    source=scheduler.parent/"private_ports/ideal_port_events.rs"
    anchor="""            match out {
                None=>*final(self)==*old(self) && final(l).log()==old(l).log()"""
    source.write_text(once(source.read_text(),anchor,"""            out.is_some()==(old(self).phase()==Phase::Submitted && old(self).body().len()<=61440
                && old(l).base().matches(old(self).grant()) && old(l).base().view().at(old(self).grant().seat()).released()),
"""+anchor))
    (work/"roots.json").write_text(json.dumps([str(f.relative_to(work)) for f in (boundary,scheduler)]))

def environment(repo,work):
    # The original joint source imports two spec-only helpers. Scope those imports
    # to the verified build, preserving the executable schema in ordinary Rust.
    directory=work/"observation"/"proof/ideal-attestation"
    directory.mkdir(parents=True,exist_ok=True)
    finite=work/"observation"/"tee/boundary/src/finite_oracle.rs"
    finite.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(repo/"tee/boundary/src/finite_oracle.rs",finite)
    shutil.copyfile(repo/"proof/ideal-attestation/joint_routing.rs",directory/"joint_routing.rs")
    file=directory/"joint_environment.rs"
    src=(repo/"proof/ideal-attestation"/file.name).read_text()
    file.write_text(once(src,"use finite_oracle::{expectation, weight, Law};",
        "use finite_oracle::Law;\n#[cfg(verus_keep_ghost)] use finite_oracle::{expectation, weight};"))
    return file

def legacy(repo,work):
    archive=work/"archived"
    archive.mkdir()
    pack=work/"source.tar"
    subprocess.run(["git","-C",repo,"archive","--format=tar","-o",pack,LEGACY,"proof","tee"],check=True)
    with tarfile.open(pack) as stream:
        stream.extractall(archive,filter="data")
    pack.unlink()
    build=work/"legacy"
    build.mkdir()
    subprocess.run([sys.executable,"-B",__file__,archive,build],check=True)
    first,second=(build/p for p in json.loads((build/"roots.json").read_text()))
    original=repo/"proof/ideal-attestation/joint_port_delivery.rs"
    joint=work/original.name
    source=original.read_text().replace("confined_boundary","ideal_port_boundary")
    anchor="&& observed==ideal && ideal.len()==1"
    source=once(source,anchor,anchor+"""
                && old(account).phase()==Phase::Submitted && final(account).phase()==Phase::Completed
                && (final(ledger).log().last() matches Event::Complete(who,body,bytes,_,_,_,_) &&
                      who==g && body==old(account).body() && bytes==out.unwrap().record@)""")
    anchor="&&& (observed!=ideal)==mismatch"
    source=once(source,anchor,anchor+"""
            &&& out.is_some()==(old(account).phase()==Phase::Submitted && old(account).body().len()<=61440 &&
                old(ledger).base().matches(g) && old(ledger).base().view().at(g.seat()).released())""")
    joint.write_text(source)
    return {"ideal_port_boundary":(first,()),"application_scheduler":(second,("ideal_port_boundary",)),
            "joint_environment":(environment(repo,work),()),
            "joint_port_delivery":(joint,("ideal_port_boundary","application_scheduler","joint_environment"))}

def application(src,dst):
    shutil.copytree(src.parent,dst)
    root=dst/src.name
    source=root.read_text()
    anchor="    fn complete(&mut self,value:PrivateResult<H>)"
    source=once(source,anchor,"""    open spec fn completed(&self, next:&Self, value:PrivateResult<H>)->bool {true}
    fn complete(&mut self,value:PrivateResult<H>)
        requires value.order().valid() && value.flush().part()==Part::Done &&
            old(self).submitted().len()>0 && old(self).submitted().last()==(value.order().id(),value.order().request().skip(9)) &&
            value.order().home()==old(self).address(),""")
    anchor="final(self).delivered()==old(self).delivered().push(value.response().produced().bytes()),"
    source=once(source,anchor,anchor+"old(self).completed(final(self),value),")
    root.write_text(source+"\npub mod borrowed_ideal_receipt;\n")
    steps=dst/"application_steps.rs.in"
    anchor="&&& t.port().delivered()==s.port().delivered().push(value.response().produced().bytes())"
    s=once(steps.read_text(),anchor,"&&& s.port().completed(&t.port(),value)\n                "+anchor)
    anchor="result.0==result.1@.is_some(),forall|i:int|"
    s=once(s,anchor,"""result.0==result.1@.is_some(), final(self).seats().len()==old(self).seats().len(),
            result.0 ==> socket<old(self).seats().len(),
            result.0==(socket<old(self).seats().len() && (old(self).seats()[socket as int].account() matches Account::Active(w)
                && (w.receipt_write() matches Some(wr) && wr.part()==Part::Done))),forall|i:int|""")
    steps.write_text(s)
    shutil.copyfile(ARTICLE,dst/ARTICLE.name)
    return root

if __name__=="__main__":
    stage_archived(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
