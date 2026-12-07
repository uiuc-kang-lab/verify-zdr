"""Qualify a selected Noise provider with an offer guard against the actual approved order."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import provider_driver as parent

HERE = Path(__file__).resolve().parent
RECEIPT = "571c0c8ab870a6c5cd41ccc7363c7d3b3e02c5f5afd089fcf0fdaf7121ae4394"
sha = parent.provider_graph.grant.registered.sha
replace = parent.replace


def stage(work):
    record = HERE / "provider-driver-evidence.json"
    if sha(record) != RECEIPT:
        raise ValueError("different provider driver")
    old = json.loads(record.read_bytes())
    if any(sha(HERE / f) != h for f, h in old["source_sha256"].items()):
        raise ValueError("different driver source")
    entry, _ = parent.stage(work)
    if {f.name: sha(f) for f in work.glob("*.rs")} != old["staged_sha256"]:
        raise ValueError("different enrolled provider inputs")
    extras = ("offer_guard", "approved_provider")
    for name in extras:
        shutil.copyfile(HERE / (name + ".rs"), work / (name + ".rs"))
    with entry.open("a") as f:
        for n in extras:
            f.write(f"pub mod {n};\n")
    provider = work / "selected_provider.rs"
    t = provider.read_text()
    t = replace(t, "    &&& r matches Some(Reply::First(p))", """    &&& crate::offer_guard::guarded::<P>(match origin {Some(p)=>Some(p.session()),None=>None},(e,r))
    &&& r matches Some(Reply::First(p))""")
    t = replace(t, "setup:G,pair:Pair<P>,", "setup:G,key:[u8;32],binding:[u8;32],pair:Pair<P>,")
    t = replace(t, "&&& primitive_laws::<P>()", """&&& self.key==self.origin@.session().key && self.binding==self.origin@.session().binding
        &&& primitive_laws::<P>()""")
    t = replace(t, """(Input::Context,Address::Context(1),Fields::Issue(..))=>match self.setup.exchange(input) {
                Some(r @ Reply::Context(..))=>Some(r),_=>None,""", """(Input::Context,Address::Context(1),Fields::Issue(_,nonce))=>match self.setup.exchange(input) {
                Some(Reply::Context(cursor,issued_outputs::Issued::Ready(echo,w)))=>{
                    if crate::offer_guard::check(&mut self.digest,&self.key,&self.binding,nonce,&w) {
                        Some(Reply::Context(cursor,issued_outputs::Issued::Ready(echo,w)))
                    } else {None}
                }
                Some(r @ Reply::Context(_,issued_outputs::Issued::Refused))=>Some(r),_=>None,""")
    t = replace(t, """pub fn enroll(setup:G,opening:Opening<P>,digest:P)->(p:Option<Self>)
        requires opening.valid(),primitive_laws::<P>(),""", """pub fn enroll(setup:G,client:P,service:P,mut digest:P,seed:&[u8;32],binding:&[u8;32])->(p:Option<Self>)
        requires primitive_laws::<P>(),""")
    t = replace(t, "pair.session()==opening.initiator_session() && pair.client().transcript()[0]==opening.flight()",
                "pair.session().key@==P::public_model(seed@) && pair.session().binding==*binding")
    t = replace(t, "        let first=opening.packet();", """        let secret=digest.import(seed);
        let key=digest.public(&secret);
        let opening=Opening::start(client,service,seed,binding)?;
        assert(key =~= opening.initiator_session().key);
        let first=opening.packet();""")
    t = replace(t, "let engine=Engine{setup,pair,", "let engine=Engine{setup,key,binding:*binding,pair,")
    t = replace(t, "    pub proof fn flights(", """    pub proof fn guarded_offer(&self,i:int)
        requires 0<=i<self.sent().len(),
        ensures crate::offer_guard::guarded::<P>(match self.enrolled() {Some(p)=>Some(p.session()),None=>None},self.sent()[i]),
    {}
    pub proof fn flights(""")
    provider.write_text(t)
    pub = work / "provider_publication.rs"
    t = replace(pub.read_text(), "requires game.sent().len()==0,", "requires crate::approved_provider::common_digest::<C,P>(),game.sent().len()==0,")
    t = replace(t, "&&& o.ep().context==0", """&&& provider.enrolled().unwrap().session().key==o.approval().key
            &&& provider.enrolled().unwrap().session().binding==o.approval().binding
            &&& o.ep().context==0""")
    t = replace(t, "            provider_origin::chain(e,o);", """            crate::approved_provider::approved(e,o);
            provider_origin::chain(e,o);""")
    pub.write_text(t)
    return entry


def verify(work, graph):
    dep = parent.driver.fair.adaptive.retained.receiver
    record = HERE / "provider-graph-evidence.json"
    if sha(record) != parent.GRAPH_SHA:
        raise ValueError("different provider graph")
    receipt = json.loads(record.read_bytes())
    def check_graph():
        man = dep.stopped.previous.manifest
        exports = graph / "applications/exports"
        crates = [p.stem for p in exports.glob("*.vir")]
        if man(exports, crates) != receipt["application_exports_sha256"] or man(graph / "journals", (dep.stopped.previous.NAME,)) != receipt["journal_exports_sha256"]:
            raise ValueError("different compiler exports")
    check_graph()
    entry = stage(work)
    src = [Path(__file__), HERE/"offer_guard.rs", HERE/"approved_provider.rs"]
    pins = {p.name:sha(p) for p in src}
    staged = {f.name:sha(f) for f in work.glob("*.rs")}
    flags = parent.flags_for(graph, work)
    v = dep.game.issued.base
    bodies = v.strict([*flags,"--no-cheating","--compile",entry],work)
    changes = {
        "ignore_approved_static_key": ("offer_guard","check","same_digest(key,&o.key) && same_digest(expected,b.bytes())","same_digest(expected,b.bytes())"),
        "accept_foreign_binding": ("offer_guard","check","same_digest(key,&o.key) && same_digest(expected,b.bytes())","same_digest(key,&o.key)"),
        "drop_common_digest": ("approved_provider","approved","forall|v:Seq<u8>| (#[trigger] C::digest(v))@==P::sha(v)","true"),
        "skip_guard_at_context": ("selected_provider","Engine::select","if crate::offer_guard::check(&mut self.digest,&self.key,&self.binding,nonce,&w)","if true"),
    }
    for name,(module,method,a,b) in changes.items():
        file = work / (module+".rs")
        old = file.read_text()
        try:
            file.write_text(replace(old,a,b))
            rc,log = v.checked([*flags,"--verify-only-module",module,"--verify-function",method,entry],work)
        finally:
            file.write_text(old)
        if (rc != 1 or str(file)+":" not in log or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)",log)
                or re.search(r"resource limit|timed out|internal error|error\[E",log,re.I)):
            raise ValueError(name+"\n"+log[-2700:])
    check_graph()
    if staged!={f.name:sha(f) for f in work.glob("*.rs")} or pins!={p.name:sha(p) for p in src}:
        raise ValueError("changed approval qualification inputs")
    return {"provider_driver_sha256":RECEIPT,"provider_graph_sha256":parent.GRAPH_SHA,"verified_bodies":bodies,
            "source_sha256":pins,"staged_sha256":staged,"rejected_changes":sorted(changes)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work",type=Path,required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),args.graph_work.resolve()),sort_keys=True,indent=2))
