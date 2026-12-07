from hashlib import sha256
import importlib.util
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT_BLIND = "proof/packet-blind-work/evidence.json"
ROOT_EXPOSED = "proof/packet-exposed-integrity/evidence.json"
ROOT_DUMMY = "proof/noise-packets/length-dummy-evidence.json"
PARENTS = {ROOT_BLIND:"afc6910112d7648e58a4ea80b6b72a0ee5ed48139715c6adfa7bf92b74cfaf53",
           ROOT_EXPOSED:"8ead72efe1ccc38d692d5cb4cfe035c02305a015b964c9802baade553efa564b",
           ROOT_DUMMY:"170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150"}
def digest(path):return sha256(path.read_bytes()).hexdigest()
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj);return obj
def cut(s,a,b):
    assert s.count(a)==1 and s.count(b)==1,(a,b)
    return s[s.index(a):s.index(b,s.index(a))]
def old(root):
    parent=root/"proof/packet-blind-work"
    sys.path.insert(0,str(parent))
    return load("uniform_parent_stage",parent/"stage_work.py")
def guarded(work,root):
    a=old(root).guarded(work,root)
    path=a.with_name("query_driver.rs")
    base=path.read_text()
    limit="#[verifier::rlimit(20)]\n    pub proof fn next(self,cmd:Command,q:Seq<Call>)"
    assert base.count(limit)==1
    # The original scheduler theorem has heavy finite-table quantifiers. Widen
    # only its solver resource allowance in the new exported crate.
    path.write_text(base.replace(limit,limit.replace("(20)","(100)"))+"\n"+(HERE/"projection.rs").read_text())
    dummy=(root/"proof/noise-packets/length_dummy.rs").read_text()
    source=(root/"tee/boundary/src/packet_game.rs").read_text()
    bits=cut(source,"pub open spec fn zero(bytes:","pub proof fn request_challenges")
    # Exclude the standalone doc comment introducing the next proof.
    bits=bits[:bits.rindex("}")+1]
    codecs=[cut(dummy,"#[derive(Clone,Copy,PartialEq,Eq)]","pub proof fn envelopes("),
            cut(dummy,"pub fn from_length(","pub fn send<P:"),
            cut(dummy,"pub enum SourceCommand","/// Both arms are reachable")]
    a.write_text(a.read_text()+"\npub mod source_dummy {use vstd::prelude::*;\n"
                 +"pub mod packet{use vstd::prelude::*; verus!{"+bits+"}}\nverus! {"
                 +"\n".join(codecs)+"}}\n")
    for name in ("guard","lengths","prefix"):
        p=HERE/(name+".rs")
        if p.is_file():
            a.write_text(a.read_text()+"\n"+p.read_text())
    return a
def scheduler(work,root):
    a=old(root).scheduler(work,root)
    body=a.read_text();anchor="pub mod blind_sizes {"
    assert body.count(anchor)==1
    orig,article=body.split(anchor)
    pairs=[("In::ReceiveResponse(v)|In::ReceiveRequest(v)=>Some(v@),\n        _=>None,",
            "In::ReceiveResponse(v)|In::ReceiveRequest(v)|In::Request(v,_)|In::Response(v,_)=>Some(v@),"),
           ("Input::ResponderReceive=>application_frame::record_length(Phase::Request,n as int),",
            "Input::ResponderReceive=>application_frame::record_length(Phase::Request,n as int),\n"
            "        Input::InitiatorSend=>application_lane::send_length(true,n),\n        Input::ResponderSend=>application_lane::send_length(false,n),"),
           ("ch==Input::ResponderReceive ==> 25<=n<=16417 {}","ch==Input::ResponderReceive ==> 25<=n<=16417,\n"
            "        ch==Input::InitiatorSend ==> 9<=n<=16401, ch==Input::ResponderSend ==> 10<=n<=61450 {}")]
    for before,after in pairs:
        assert article.count(before)==1,before
        article=article.replace(before,after)
    a.write_text(orig+anchor+article+"\n"+(HERE/"source_join.rs").read_text());return a
