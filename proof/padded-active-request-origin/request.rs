//! Source observations of the approved request and the actual issued handler.
use confined_boundary::{composition::{Handler,Transport},effects::{self,Io},noise_nk::{Channel,Primitives},packet_game};
use crate::{client::{Established,PaddedAwaiting},issued,packet_events as cv,coverage as cov,origin::{Owner,encoded_len}};
use vstd::prelude::*;
verus! {
pub struct Sent {owner:Owner,tuple:Ghost<cv::Fields>,record:Ghost<Seq<u8>>}
pub struct Released {owner:Owner,tuple:Ghost<cv::Fields>,record:Ghost<Seq<u8>>}
impl Sent {
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn fields(&self)->cv::Fields{self.tuple@}
    pub closed spec fn bytes(&self)->Seq<u8>{self.record@}
}
impl Released {
    pub closed spec fn addr(&self)->Owner{self.owner}
    pub closed spec fn fields(&self)->cv::Fields{self.tuple@}
    pub closed spec fn record(&self)->Seq<u8>{self.record@}
}
pub open spec fn fields<P:Primitives>(ch:Channel<P>,c:Seq<u8>,p:Seq<u8>,client:bool)->cv::Fields{
    crate::projection::fields(ch,crate::projection::Record{key:if client{ch.send_key()}else{ch.receive_key()},ciphertext:c,plaintext:p},client)
}
pub open spec fn layout(f:cv::Fields,r:Seq<u8>)->bool{
    encoded_len(f.plaintext)==r.len() && f.plaintext.subrange(4,4+r.len() as int)==r
}
pub fn publish<P:Primitives,I:Io>(owner:Owner,client:Established<Channel<P>>,io:&mut I,id:&[u8;8],body:&[u8],
    original:&mut[u8],scratch:&mut[u8],wire:&mut[u8])->(out:Option<(PaddedAwaiting<P>,Sent)>)
    requires client.valid(),
    ensures out matches Some((c,s)) ==> {
        let p=c.transport().sent()[0];let cipher=final(wire)@.skip(4);
        &&& s.addr()==owner && c.valid() && c.approval()==client.approval()
        &&& s.bytes()==packet_game::request(id@,body@) && c.request_record()==s.bytes()
        &&& s.fields()==fields(client.transport(),cipher,p,true) && layout(s.fields(),s.bytes())
        &&& cipher==P::seal_model(client.transport().send_key(),0,seq![],p)
        &&& final(wire)@==packet_game::packet_frame(cipher)
        &&& final(io).observed()==old(io).observed()+effects::frame(cipher)
    }
{
    let ghost ch=client.transport();
    let c=client.padded_send(id,body,original,scratch,wire)?;
    let ghost cipher=wire@.skip(4);
    if effects::write_frame(io,&wire[4..],wire.len()-4).is_err(){return None;}
    let s=Sent{owner,tuple:Ghost(fields(ch,cipher,c.transport().sent()[0],true)),record:Ghost(c.request_record())};
    Some((c,s))
}
pub fn invoke<P:Primitives,H:Handler>(owner:Owner,ready:issued::Ready<P>,h:&mut H,wire:&[u8],
    scratch:&mut[u8],request:&mut[u8],response:&mut[u8])->(out:Option<(issued::Pending<P>,usize,Released)>)
    requires old(h).ready(),
    ensures out.is_none() ==> final(h).calls()==old(h).calls(),
        out matches Some((pending,n,r)) ==> {
            let e=final(h).calls().last();let p=pending.transport().received().last();let cipher=wire@.skip(4);
            &&& r.addr()==owner && pending.opened_record()==r.record() && pending.valid()
            &&& crate::records::request_valid(r.record(),ready.request_limit() as usize)
            &&& wire.len()==ready.request_limit()+33
            &&& final(h).calls()==old(h).calls().push(e) && old(h).allowed(e.0,e.1,e.2)
            &&& e.0==r.record().skip(9)
            &&& confined_boundary::composition::response_for(r.record(),e.1,e.2,final(response)@.take(n as int),ready.response_limit() as usize)
            &&& r.fields()==fields(ready.transport(),cipher,p,false) && layout(r.fields(),r.record())
            &&& wire@==packet_game::packet_frame(cipher)
            &&& P::open_model(ready.transport().receive_key(),0,seq![],cipher)==Some(p)
        }
{
    let ghost ch=ready.transport();
    let (pending,n)=ready.process(h,wire,scratch,request,response)?;
    let ghost m=pending.opened_record();
    proof {assert(m.skip(9) =~= m.subrange(9,m.len() as int));}
    let r=Released{owner,tuple:Ghost(fields(ch,wire@.skip(4),pending.transport().received().last(),false)),record:Ghost(m)};
    Some((pending,n,r))
}
// The seat's registration and source publication are physical correspondence inputs.
pub proof fn matched_admission(s:Sent,r:Released,seat:Owner,record:Seq<u8>,stored:Seq<u8>,presented:Seq<u8>,body:Seq<u8>)
    requires s.addr()==seat, r.addr()==s.addr(), s.fields()==r.fields(),
        layout(s.fields(),s.bytes()),layout(r.fields(),r.record()),
        stored==packet_game::packet_frame(s.fields().ciphertext),presented==packet_game::packet_frame(r.fields().ciphertext),
        record==s.bytes(),body==r.record().skip(9),
    ensures r.addr()==seat, presented==stored, record==r.record(), body==record.skip(9),
{}
// A registration can contain earlier approved sends. Only the retained occurrence
// may discharge this activation; any other matching index is an explicit exception.
pub proof fn at_seat(h:Seq<Occurrence>,i:int,s:Sent,r:Released,fd:cov::Digest)
    requires 0<=i<h.len(),h[i] matches Occurrence::Approved(t) && t==s,s.addr()==r.addr(),
        layout(s.fields(),s.bytes()),layout(r.fields(),r.record()),
    ensures (s.fields()==r.fields() && s.bytes()==r.record() && s.bytes().skip(9)==r.record().skip(9)) ||
        (exists|j:int|0<=j<h.len() && j!=i && matching(#[trigger] event(h[j]),r)) ||
        !cv::counts(cv::Query::ResponderReceives,prefix(h).push(opened(r)),fd),
{
    attribution(h,r,seq![],fd);
    if cv::counts(cv::Query::ResponderReceives,prefix(h).push(opened(r)),fd){
        let j=cv::whole(cv::Query::ResponderReceives,prefix(h).push(opened(r)),h.len() as int,fd);
        assert(prefix(h).push(opened(r))[h.len() as int]==opened(r));
        assert(j<h.len() && prefix(h).push(opened(r))[j]==event(h[j]));
        assert(matching(event(h[j]),r));
        if j==i{same_record(s,r);}
    }
}

// Preserve every event; nominate exactly one approved source in this release row.
pub open spec fn nominate(h:Seq<Occurrence>,i:int)->Seq<Occurrence>{
    Seq::new(h.len(),|j:int|if j==i{h[j]}else{Occurrence::Other(event(h[j]))})
}
pub proof fn counted_seat(h:Seq<Occurrence>,i:int,s:Sent,r:Released,suffix:Seq<cv::Event>,fd:cov::Digest)
    requires 0<=i<h.len(),h[i] matches Occurrence::Approved(t) && t==s,s.addr()==r.addr(),
    ensures prefix(nominate(h,i))==prefix(h),
        row(nominate(h,i),r,suffix).wrong==(s.fields()!=r.fields()),
        row(nominate(h,i),r,suffix).elsewhere==((exists|j:int|0<=j<h.len() && j!=i && matching(#[trigger] event(h[j]),r)) ||
            (exists|j:int|0<=j<suffix.len() && matching(#[trigger] suffix[j],r))),
        cov::sound(row(nominate(h,i),r,suffix),fd),
{
    let n=nominate(h,i);
    assert forall|j:int|0<=j<h.len() implies #[trigger] event(n[j])==event(h[j]) by {}
    assert(prefix(n) =~= prefix(h));
    assert forall|j:int| #[trigger] authorized(n,r,j)==(j==i && s.fields()==r.fields()) by {}
    assert forall|j:int| #[trigger] alternative(n,r,j)==(0<=j<h.len() && j!=i && matching(event(h[j]),r)) by {}
    if s.fields()==r.fields(){assert(authorized(n,r,i));}
    if exists|j:int|0<=j<h.len() && j!=i && matching(#[trigger] event(h[j]),r){
        let j=choose|j:int|0<=j<h.len() && j!=i && matching(#[trigger] event(h[j]),r);
        assert(alternative(n,r,j));
    }
    if exists|j:int|#[trigger] alternative(n,r,j){
        let j=choose|j:int|#[trigger] alternative(n,r,j);
        assert(j!=i && matching(event(h[j]),r));
    }
    attribution(n,r,suffix,fd);
}

}
