"""Keep a roster-bound client's response capability at the peer after a physical request send."""
from pathlib import Path
import stage_certified_socket as base

HERE=Path(__file__).resolve().parent
CLIENT=HERE/'separate_client.rs.in'
READER=HERE/'separate_peer_transport.rs.in'
INPUTS=(Path(__file__),CLIENT,READER)
once=base.joined.once

def attach_boundary(root):
    e=root.with_name('effects.rs')
    s=e.read_text()
    for a,b in (
        ("pub struct SourcePeer<'run,K:nk::Primitives>{peer:Peer<K>,brand:","pub struct SourcePeer<'run,K:nk::Primitives>{peer:Peer<K>,response:u32,brand:"),
        ("    pub fn into_peer(self)->(p:Peer<K>)","    pub closed spec fn response_limit(&self)->u32{self.response}\n    pub fn into_peer(self)->(p:Peer<K>)"),
        ("        let (queued,peer)=self.allocate(owner,epoch,k,handler,challenge)?;","        let response=epoch.response;\n        let (queued,peer)=self.allocate(owner,epoch,k,handler,challenge)?;"),
        ("SourcePeer{peer,brand:core::marker::PhantomData}","SourcePeer{peer,response,brand:core::marker::PhantomData}"),
        ("&& q.challenge()==challenge,\n    {\n        let response=epoch.response;", "&& q.challenge()==challenge && p.response_limit()==epoch.limits().1,\n    {\n        let response=epoch.response;"),
        ("ctx:usize,pending:Pending<K>,brand:SourceBrand<'run>","ctx:usize,pending:Pending<K>,response:u32,brand:SourceBrand<'run>"),
        ("ctx:usize,label:Label,session:Session,first:[u8;48],second:[u8;48],channel:nk::Channel<K>,request:u32,origin:","ctx:usize,label:Label,session:Session,first:[u8;48],second:[u8;48],channel:nk::Channel<K>,request:u32,response:u32,origin:"),
        ("    pub closed spec fn start(&self)->Pending<K>{self.pending}","    pub closed spec fn response_limit(&self)->u32{self.response}\n    pub closed spec fn start(&self)->Pending<K>{self.pending}"),
        ("    pub closed spec fn address(&self)->(usize,Label){(self.ctx,self.label)}\n    pub closed spec fn link", "    pub closed spec fn response_limit(&self)->u32{self.response}\n    pub closed spec fn address(&self)->(usize,Label){(self.ctx,self.label)}\n    pub closed spec fn link"),
        ("c.limit()==p.limit()\n            &&& p.binding().key", "c.limit()==p.limit() && c.response_limit()==self.response_limit()\n            &&& p.binding().key"),
        ("channel,request:p.request,origin};","channel,request:p.request,response:self.response,origin};"),
        ("i.start().limit()==peer.limit(),","i.start().limit()==peer.limit() && i.response_limit()==peer.response_limit(),"),
        ("Some(ExternalInitiator{ctx:seat.ctx,pending,brand:","Some(ExternalInitiator{ctx:seat.ctx,pending,response:peer.response,brand:"),
    ):s=once(s,a,b)
    e.write_text(s)
    base.add(e,"pub open spec fn assigned_packet<",CLIENT.read_text())

    # A generic transport opts into this ghost law only if its real seal preserves the receive relation.
    path=root.with_name('composition.rs')
    s=once(path.read_text(),"    spec fn incoming(&self, ciphertext:", "    open spec fn independent_receiver(&self)->bool {false}\n    spec fn incoming(&self, ciphertext:")
    law='old(self).independent_receiver() ==> forall|c:Seq<u8>| #[trigger] final(self).incoming(c)==old(self).incoming(c)'
    a='    fn seal(&mut self, plaintext: &[u8], ciphertext: &mut [u8]) -> (result: Result<usize, Failure>)\n        ensures '
    s=once(s,a,a+law+',\n            ')
    a='    record: &mut [u8], ciphertext: &mut [u8], maximum: usize) -> (result: Result<usize, Failure>)\n    ensures '
    s=once(s,a,a+law.replace('self','transport')+',\n        ')
    path.write_text(s)
    path=root.with_name('noise_nk.rs')
    a='impl<P:Primitives> Transport for Channel<P> {'
    path.write_text(once(path.read_text(),a,a+'\n    open spec fn independent_receiver(&self)->bool {true}'))


def attach(entries):
    attach_boundary(entries['confined_boundary'][0])
    stack=entries['issued_outputs'][0].parent
    p=stack/'registered_peer_reader.rs'
    a='c.limit()==p.start().limit()'
    p.write_text(once(p.read_text(),a,a+' && c.response_limit()==p.response_limit()'))
    p=stack/'peer_transport.rs'
    a='&&& c.ready() && c.originated() && c.address()==p.address()'
    p.write_text(once(p.read_text(),a,a+' && c.response_limit()==p.response_limit()'))
    base.add(p,'    pub fn complete(',READER.read_text())

MODULE = "effects::measured_prelude::owned"
CONTROLS = (
    ("copy_request_bound_as_registered_response_bound", "confined_boundary", "effects.rs", MODULE, "SourceLoan::allocate_external",
     "let response=epoch.response;\n        let (queued,peer)", "let response=epoch.request;\n        let (queued,peer)"),
    ("continue_client_after_failed_request_flush", "confined_boundary", "effects.rs", MODULE, "ExternalClient::send_registered",
     "if written.is_err(){return ClientWrite", "if false{return ClientWrite"),
    ("return_private_record_after_failed_receipt_flush", "confined_boundary", "effects.rs", MODULE, "LocalResponse::receive",
     "let delivered=if written.is_ok()", "let delivered=if true"),
    ("accept_response_with_unrelated_request_id", "confined_boundary", "effects.rs", MODULE, "LocalResponse::receive",
     "self.channel,incoming,&self.id,&mut plain,max", "self.channel,incoming,&[0u8;8],&mut plain,max"),
    ("send_receipt_for_unrelated_ciphertext", "confined_boundary", "effects.rs", MODULE, "LocalResponse::receive",
     "let digest=T::sha256(incoming);", "let digest=T::sha256(&[]);"),
)
