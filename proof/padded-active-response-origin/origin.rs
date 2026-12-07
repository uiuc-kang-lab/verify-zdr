//! Source-derived padded endpoint events and the stopped initiator-receives query.
use alloc::vec::Vec;
use confined_boundary::{composition::{self,Handler,Transport},effects::{self,Io,Hash},handshake::Endpoint,
    noise_nk::{Channel,Primitives}};
use crate::{client::{PaddedAwaiting,ReadResult},issued,packet_events as cv,coverage as cov};
use vstd::prelude::*;
verus! {
// The first two components are the private recipient (attempt,context); the third is its socket.
pub open spec fn encoded_len(p:Seq<u8>)->int{256*(p[2] as int)+p[3] as int}
pub type Owner=(usize,usize,usize);
pub struct Prepared<P:Primitives> { pending:issued::Pending<P>,record:Vec<u8> }
impl<P:Primitives> Prepared<P> {
    pub closed spec fn state(&self)->issued::Pending<P>{self.pending}
    pub closed spec fn bytes(&self)->Seq<u8>{self.record@}
}
pub fn prepare<P:Primitives,H:Handler>(ready:issued::Ready<P>,h:&mut H,request_wire:&[u8],scratch:&mut[u8],
    request:&mut[u8],response:&mut[u8])->(out:Option<Prepared<P>>)
    requires old(h).ready(),
    ensures out matches Some(s) ==> {
        let e=final(h).calls().last();
        &&& s.state().valid() && final(h).calls()==old(h).calls().push(e) && old(h).allowed(e.0,e.1,e.2)
        &&& s.state().transport().session()==ready.transport().session()
        &&& s.state().transport().transcript()==ready.transport().transcript()
        &&& s.state().transport().endpoint()==ready.transport().endpoint()
        &&& composition::response_for(s.state().opened_record(),e.1,e.2,s.bytes(),ready.response_limit() as usize)
        &&& s.state().opened_record().skip(9)==e.0
    },
{
    let (pending,n)=ready.process(h,request_wire,scratch,request,response)?;
    let mut record=Vec::new();record.extend_from_slice(&response[..n]);
    proof {assert(record@ =~= response@.take(n as int));
        assert(pending.opened_record().skip(9) =~= pending.opened_record().subrange(9,pending.opened_record().len() as int));}
    Some(Prepared{pending,record})
}
pub open spec fn paired<P:Primitives,Q:Primitives>(c:PaddedAwaiting<P>,s:Prepared<Q>)->bool {
    let a=c.transport();let b=s.state().transport();
    &&& c.valid() && s.state().valid() && a.endpoint()==Endpoint::Client && b.endpoint()==Endpoint::Server
    &&& a.session()==b.session() && a.transcript()==b.transcript() && a.transcript().len()==2
    &&& a.send_key()==b.receive_key() && a.receive_key()==b.send_key()
    &&& c.approval().max_response==s.state().response_limit()
}
pub struct ClientSlot<P:Primitives,I:Io>{owner:Owner,c:PaddedAwaiting<P>,io:I}
pub struct ServiceSlot<P:Primitives,I:Io>{owner:Owner,s:Prepared<P>,io:I}
impl<P:Primitives,I:Io> ClientSlot<P,I>{
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn client(&self)->PaddedAwaiting<P>{self.c}
}
impl<P:Primitives,I:Io> ServiceSlot<P,I>{
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn service(&self)->Prepared<P>{self.s}
}
pub fn bind<P:Primitives,Q:Primitives,I:Io,J:Io>(a:Owner,c:PaddedAwaiting<P>,s:Prepared<Q>,client_io:I,service_io:J)
    ->(out:(ClientSlot<P,I>,ServiceSlot<Q,J>))
    requires paired(c,s),
    ensures out.0.client()==c && out.1.service()==s && out.0.addr()==a && out.1.addr()==a,
{(ClientSlot{owner:a,c,io:client_io},ServiceSlot{owner:a,s,io:service_io})}

pub open spec fn fields<P:Primitives>(ch:Channel<P>,c:Seq<u8>,p:Seq<u8>,client:bool)->cv::Fields {
    crate::projection::fields(ch,crate::projection::Record{key:if client{ch.receive_key()}else{ch.send_key()},
        ciphertext:c,plaintext:p},client)
}
pub proof fn paired_projection<P:Primitives,Q:Primitives>(c:PaddedAwaiting<P>,s:Prepared<Q>,cipher:Seq<u8>,plain:Seq<u8>)
    requires paired(c,s),
    ensures fields(c.transport(),cipher,plain,true)==fields(s.state().transport(),cipher,plain,false),
{}
pub struct Sent {owner:Owner, tuple:Ghost<cv::Fields>,record:Ghost<Seq<u8>>}
impl Sent {
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn fields(&self)->cv::Fields{self.tuple@}
    pub closed spec fn bytes(&self)->Seq<u8>{self.record@}
}
pub fn publish<P:Primitives,I:Io>(slot:ServiceSlot<P,I>,scratch:&mut[u8],wire:&mut[u8])->(out:Option<Sent>)
    requires slot.service().state().valid(),
    ensures out matches Some(s) ==> {
        let p=slot.service().state();let c=final(wire)@.skip(4);let m=s.fields().plaintext;
        &&& s.addr()==slot.addr() && s.bytes()==slot.service().bytes()
        &&& s.fields()==fields(p.transport(),c,m,false)
        &&& encoded_len(m)==s.bytes().len() && m.subrange(4,4+s.bytes().len() as int)==s.bytes()
        &&& c==P::seal_model(p.transport().send_key(),0,Seq::empty(),m)
    },
{
    let ServiceSlot{owner,s,mut io}=slot;
    let ghost p=s.pending;let ghost record=s.record@;
    let mut operand=Ghost(Seq::empty());
    if !issued::observed_send_response(s.pending,&s.record,scratch,wire,&mut operand){return None;}
    let ghost c=wire@.skip(4);let ghost m=operand@;
    if effects::write_frame(&mut io,&wire[4..],wire.len()-4).is_err(){return None;}
    Some(Sent{owner,tuple:Ghost(fields(p.transport(),c,m,false)),record:Ghost(record)})
}
pub struct Released {owner:Owner,bytes:Vec<u8>,tuple:Ghost<cv::Fields>}
impl Released {
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn record(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn fields(&self)->cv::Fields{self.tuple@}
    pub fn into_private(self)->(out:((usize,usize),Vec<u8>))
        ensures out.0==(self.addr().0,self.addr().1) && out.1@==self.record(),
    {((self.owner.0,self.owner.1),self.bytes)}
}
pub fn receive<P:Primitives,I:Io,D:Hash>(slot:ClientSlot<P,I>,a:Owner,wire:&mut[u8],scratch:&mut[u8],
    dest:&mut[u8])->(out:Option<Released>)
    requires slot.client().valid(),
    ensures out matches Some(r) ==> {
        let ch=slot.client().transport();let c=final(wire)@.skip(4);let raw=r.fields().plaintext;
        &&& r.addr()==a && a==slot.addr() && r.fields()==fields(ch,c,raw,true)
        &&& P::open_model(ch.receive_key(),0,Seq::empty(),c)==Some(raw)
        &&& encoded_len(raw)==r.record().len() && r.record()==raw.subrange(4,4+r.record().len() as int)
        &&& confined_boundary::records::response_valid(r.record(),slot.client().request_id(),slot.client().approval().max_response as usize)
    },
{
    if a.0!=slot.owner.0 || a.1!=slot.owner.1 || a.2!=slot.owner.2{return None;}
    let ClientSlot{owner,c,mut io}=slot;let ghost ch=c.transport();
    let ReadResult::Delivered(_status,n)=c.read_and_deliver::<I,D>(&mut io,wire,scratch,dest) else{return None;};
    let mut bytes=Vec::new();bytes.extend_from_slice(&dest[..n]);
    proof{assert(bytes@ =~= dest@.take(n as int));}
    let ghost cipher=wire@.skip(4);
    let ghost raw=P::open_model(ch.receive_key(),0,seq![],cipher).unwrap();
    Some(Released{owner,bytes,tuple:Ghost(fields(ch,cipher,raw,true))})
}

pub enum Occurrence { Issued(Sent), Other(cv::Event) }
pub open spec fn send(s:Sent)->cv::Event {cv::Event{site:cv::Site::SendR,fields:s.fields(),receipt:None}}
pub open spec fn opened(r:Released)->cv::Event {cv::Event{site:cv::Site::ReceiveI,fields:r.fields(),receipt:None}}
pub open spec fn event(o:Occurrence)->cv::Event {match o{Occurrence::Issued(s)=>send(s),Occurrence::Other(e)=>e}}
pub open spec fn prefix(h:Seq<Occurrence>)->Seq<cv::Event>{Seq::new(h.len(),|i:int|event(h[i]))}
pub open spec fn authorized(h:Seq<Occurrence>,r:Released,i:int)->bool{
    0<=i<h.len() && (h[i] matches Occurrence::Issued(s) && s.addr()==r.addr() && s.fields()==r.fields())
}
pub proof fn same_record(s:Sent,r:Released)
    requires s.fields()==r.fields(),encoded_len(s.fields().plaintext)==s.bytes().len(),
        s.fields().plaintext.subrange(4,4+s.bytes().len() as int)==s.bytes(),
        encoded_len(r.fields().plaintext)==r.record().len(),
        r.fields().plaintext.subrange(4,4+r.record().len() as int)==r.record(),
    ensures s.bytes()==r.record(),
{}
pub open spec fn matching(e:cv::Event,r:Released)->bool{e.site==cv::Site::SendR && e.fields==r.fields()}
pub open spec fn alternative(h:Seq<Occurrence>,r:Released,i:int)->bool{
    0<=i<h.len() && matching(event(h[i]),r) && !authorized(h,r,i)
}
pub open spec fn row(h:Seq<Occurrence>,r:Released,suffix:Seq<cv::Event>)->cov::Release{
    cov::Release{events:prefix(h).push(opened(r))+suffix,wrong:!(exists|i:int|#[trigger] authorized(h,r,i)),
        elsewhere:(exists|i:int|#[trigger] alternative(h,r,i)) ||
            (exists|i:int|0<=i<suffix.len() && matching(#[trigger] suffix[i],r))}
}
pub proof fn attribution(h:Seq<Occurrence>,r:Released,suffix:Seq<cv::Event>,fd:cov::Digest)
    ensures cov::sound(row(h,r,suffix),fd),
        (exists|i:int|#[trigger] authorized(h,r,i)) || (exists|i:int|#[trigger] alternative(h,r,i))
            || !cv::counts(cv::Query::InitiatorReceives,prefix(h).push(opened(r)),fd),
{
    let q=cv::Query::InitiatorReceives;let cut=prefix(h).push(opened(r));let full=cut+suffix;
    assert(cut[h.len() as int]==opened(r));assert(full[h.len() as int]==opened(r));
    if cv::counts(q,cut,fd){
        let j=cv::whole(q,cut,h.len() as int,fd);assert(j<h.len());
        assert(cut[j]==event(h[j]));assert(authorized(h,r,j)||alternative(h,r,j));
    }
    if cv::counts(q,full,fd){
        let j=cv::whole(q,full,h.len() as int,fd);
        if j<h.len(){assert(full[j]==event(h[j]));assert(authorized(h,r,j)||alternative(h,r,j));}
        else{assert(j>h.len());assert(full[j]==suffix[j-cut.len()]);assert(matching(suffix[j-cut.len()],r));}
    }
}
// Key ownership is independent of the accepted ciphertext and the selected private record.
pub open spec fn isolated(h:Seq<Occurrence>,owner:Owner,response_key:Seq<u8>)->bool{
    forall|i:int|0<=i<h.len() && (#[trigger] event(h[i])).site==cv::Site::SendR
        && event(h[i]).fields.t2==response_key ==> (h[i] matches Occurrence::Issued(s) && s.addr()==owner)
}
pub proof fn isolated_origin(h:Seq<Occurrence>,r:Released,fd:cov::Digest)
    requires isolated(h,r.addr(),r.fields().t2),
    ensures (exists|i:int|#[trigger] authorized(h,r,i)) ||
        !cv::counts(cv::Query::InitiatorReceives,prefix(h).push(opened(r)),fd),
{
    attribution(h,r,seq![],fd);
    assert forall|i:int| !#[trigger] alternative(h,r,i) by {
        if alternative(h,r,i){assert(event(h[i]).site==cv::Site::SendR);}
    }
}
// A run with a single nominated service publication can only explain that exact ciphertext.
pub proof fn changed_frame(s:Sent,r:Released,fd:cov::Digest)
    requires s.fields().ciphertext!=r.fields().ciphertext,
    ensures !cv::counts(cv::Query::InitiatorReceives,seq![send(s),opened(r)],fd),
{
    let es=seq![send(s),opened(r)];
    if cv::counts(cv::Query::InitiatorReceives,es,fd){
        let j=cv::whole(cv::Query::InitiatorReceives,es,1,fd);assert(j==0);
    }
}
// Even identical bytes have distinct accepted occurrences in the injective game query.
pub proof fn repeated_accept(s:Sent,r:Released,fd:cov::Digest)
    requires s.fields()==r.fields(),
    ensures !cv::counts(cv::Query::InitiatorReceives,seq![send(s),opened(r),opened(r)],fd),
{
    reveal_with_fuel(cv::number,5);
    let q=cv::Query::InitiatorReceives;let a=seq![send(s)];let b=a.push(opened(r));let es=b.push(opened(r));
    assert(es =~= seq![send(s),opened(r),opened(r)]);
    assert(es.drop_last() =~= b);assert(b.drop_last() =~= a);assert(a.drop_last() =~= Seq::empty());
    assert(es[2]==opened(r));assert(b.last()==opened(r));assert(a.last()==send(s));
    assert(cv::number(q,a,r.fields(),false)==1);assert(cv::number(q,a,r.fields(),true)==0);
    assert(cv::number(q,b,r.fields(),false)==1);assert(cv::number(q,b,r.fields(),true)==1);
    assert(cv::number(q,es,r.fields(),false)==1);assert(cv::number(q,es,r.fields(),true)==2);
}
pub struct Trial{pub prior:Seq<Occurrence>,pub release:Released,pub suffix:Seq<cv::Event>}
pub open spec fn trial(t:Trial)->cov::Release{row(t.prior,t.release,t.suffix)}
pub proof fn weighted(ns:Seq<cov::Native>,gs:Seq<cov::Game>,f:cov::Flow,fd:cov::Digest,ci:nat,cr:nat,
    obs:spec_fn(int,int)->Trial)
    requires cov::game_total(gs)>0,cov::admissible(ns,gs,f),
        forall|i:int,j:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0
            && 0<=j<ns[i].calls.len() ==> #[trigger] ns[i].calls[j]==trial(obs(i,j)),
        cov::failures(gs,cv::Query::InitiatorReceives,fd)<=ci,cov::failures(gs,cv::Query::ResponderReceives,fd)<=cr,
    ensures ({let v=cov::sum(ns.len(),|i:int|cov::selected(ns[i]));let bad=cov::sum(ns.len(),|i:int|cov::erroneous(ns[i]));
        bad<=cov::limited(v,cov::residual(ns,gs,f)+cov::game_cap(cov::game_total(gs),ci,cr,cov::intersection(gs,fd))*cov::native_total(ns),cov::game_total(gs))<=v}),
{
    assert forall|i:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0
        implies cov::sound_native(#[trigger] ns[i],fd) by {
        assert forall|j:int|0<=j<ns[i].calls.len() implies cov::sound(#[trigger] ns[i].calls[j],fd) by {
            let t=obs(i,j);attribution(t.prior,t.release,t.suffix,fd);
        }
    }
    cov::finish(ns,gs,f,fd,ci,cr);
}

}
