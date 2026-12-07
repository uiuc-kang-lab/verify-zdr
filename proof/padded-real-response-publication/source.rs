//! Relate a reached native handler invocation and its flushed response to the original packet arm.
use vstd::prelude::*;
use confined_boundary::{composition::{Handler,Transport},effects::{self,Io},noise_nk::Primitives};
use endpoint_origin::{issued,origin::Owner,request_origin as request};
use roster::{selected::Send,wire_source};
use crate::{actors,addressed,interleaved as app,joint,timed};
verus! {
pub struct Published {
    owner: Owner, opened: request::Released, result: Ghost<app::ResultRecord>, key: Ghost<Seq<u8>>, frame: Ghost<Seq<u8>>,
}
impl Published {
    pub closed spec fn owner(&self)->Owner {self.owner}
    pub closed spec fn opened(&self)->request::Released {self.opened}
    pub closed spec fn result(&self)->app::ResultRecord {self.result@}
    pub closed spec fn frame(&self)->Seq<u8> {self.frame@}
    pub closed spec fn key(&self)->Seq<u8> {self.key@}
}
pub open spec fn canonical(p:Seq<u8>,record:Seq<u8>)->bool {
    p.len()==61454 && p[0]==0 && p[1]==0 && 256*(p[2] as int)+p[3] as int==record.len()
        && p.subrange(4,4+record.len() as int)==record
        && forall|j:int|4+record.len()<=j<p.len() ==> #[trigger] p[j]==0
}
proof fn unique(p:Seq<u8>,s:Send,req:Seq<u8>,r:app::ResultRecord)
    requires canonical(p,r.record),app::response_ok(req,r),s==r.operand,10<=r.record.len()<=61450,
    ensures p==s.operand(true),
{
    let q=s.operand(true);
    assert(p[2]==q[2] && p[3]==q[3]);
    assert(p =~= q) by {
        assert forall|j:int|0<=j<p.len() implies #[trigger] p[j]==q[j] by {
            if 4<=j<4+r.record.len(){assert(p[j]==r.record[j-4]);assert(q[j]==r.record[j-4]);}
        }
    }
}
// The response is sent before building the comparison witness. A successful write using
// a non-stock request identifier has its own return, outside the stock zero-ID game.
pub enum Outcome {Stopped,OtherIdentifier,Stock(Published)}
pub fn run<P:Primitives,H:Handler,I:Io>(owner:Owner,service:issued::Ready<P>,handler:&mut H,io:&mut I,
    input:&[u8],rx:&mut[u8],request_buf:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(out:Outcome)
    requires old(handler).ready(),service.request_limit()==16392,service.response_limit()==61440,
    ensures out matches Outcome::Stock(p) ==> {
        let r=p.result();let req=p.opened().record();let event=final(handler).calls().last();
        let ciphertext=P::seal_model(p.key(),0,seq![],r.operand.operand(true));
        &&& p.owner()==owner && p.opened().addr()==owner && p.key()==service.transport().send_key() && p.frame()==final(wire)@
        &&& request::layout(p.opened().fields(),req)
        &&& final(handler).calls()==old(handler).calls().push(event) && old(handler).allowed(event.0,event.1,event.2)
        &&& event==(req.skip(9),r.produced,r.completion) && app::response_ok(req,r)
        &&& req.subrange(1,9)==roster::stock::zero_id()
        &&& input@==confined_boundary::packet_game::packet_frame(p.opened().fields().ciphertext)
        &&& final(wire)@==effects::frame(ciphertext) && final(io).observed()==old(io).observed()+final(wire)@
    },
{
    let Some((pending,n,opened))=request::invoke(owner,service,handler,input,rx,request_buf,response) else{return Outcome::Stopped;};
    let record=&response[..n];let ghost key=pending.transport().send_key();let ghost event=handler.calls().last();
    let mut operand=Ghost(Seq::<u8>::empty());
    if !issued::observed_send_response(pending,record,tx,wire,&mut operand){return Outcome::Stopped;}
    if effects::write_frame(io,&wire[4..],wire.len()-4).is_err(){return Outcome::Stopped;}
    for j in 1usize..9
        invariant record.len()>=10,forall|k:int|1<=k<j ==> #[trigger] record@[k]==0,
    {if record[j]!=0{return Outcome::OtherIdentifier;}}
    proof {assert(record@.subrange(1,9) =~= roster::stock::zero_id());assert(record@.subrange(1,9)==opened.record().subrange(1,9));}
    let candidate=app::prepare_response(record,Ghost(opened.record()),Ghost(event.1),Ghost(event.2));
    let ghost r=app::ResultRecord{produced:event.1,completion:event.2,record:record@,operand:candidate};
    proof {unique(operand@,candidate,opened.record(),r);}
    Outcome::Stock(Published{owner,opened,result:Ghost(r),key:Ghost(key),frame:Ghost(wire@)})
}

pub proof fn installed<P:Primitives,D:effects::Hash,B,C>(p:Published,z:app::Setup<B,C>,u:app::State<B,C>,
    input:joint::Bytes,signal:joint::Bytes,act:timed::Action<actors::Command>,channels:Seq<crate::machine::Channel>,
    i:nat,h:Seq<request::Occurrence>,j:int,s:request::Sent,fd:endpoint_origin::coverage::Digest)
    requires app::turn(z,u)==Some((input,signal,act)),i<u.seats.len(),i<z.idx.len(),i<channels.len(),
        act !is Halt,!(act matches timed::Action::Ordinary(crate::schedule::Action::NextLaunch)),
        u.seats[i as int].phase is Response,z.idx[i as int].socket==i,
        p.owner()==(z.idx[i as int].attempt,z.idx[i as int].context,z.idx[i as int].socket),
        s.addr()==p.owner(),p.opened().addr()==p.owner(),
        0<=j<h.len(),h[j] matches request::Occurrence::Approved(x) && x==s,
        request::layout(s.fields(),s.bytes()),request::layout(p.opened().fields(),p.opened().record()),
        u.seats[i as int].request==Some(s.bytes()),u.seats[i as int].view.traffic.is_some(),
        u.seats[i as int].view.traffic.unwrap().0==Some(confined_boundary::packet_game::packet_frame(s.fields().ciphertext)),
        (z.route)(app::phases(u),joint::host_history(u.history),act)==app::Job::Response(i,
            Some(confined_boundary::packet_game::packet_frame(p.opened().fields().ciphertext))),
        ({let k=addressed::key(z.idx[i as int]);!u.app.queue.0.0.used.contains(k) && !u.app.queue.0.0.awaiting_receipt.contains_key(k)
            && !u.app.queue.0.0.parked.contains_key(k) && !u.app.queue.1.contains_key(k)}),
        (z.handler)(z.idx[i as int],p.opened().record().skip(9))==Some(p.result()),app::response_ok(p.opened().record(),p.result()),
        channels[i as int].bit,channels[i as int].state.keys matches Some(keys) && keys.1==p.key(),
        P::seal_model(p.key(),0,seq![],p.result().operand.operand(true))==wire_source::seal(p.key(),p.result().operand.operand(true)),
        p.frame()==effects::frame(P::seal_model(p.key(),0,seq![],p.result().operand.operand(true))),
    ensures ({
        let driver=app::driver::<D,B,C>(z);
        let before=crate::machine::State{local:u,phases:app::phases(u)};
        let end=crate::machine::step(channels,driver,before,(driver.choose)(u).unwrap()).local;
        let k=addressed::key(z.idx[i as int]);
        ||| ((driver.choose)(u)==Some(crate::machine::Command::Submit(i,crate::machine::Direction::Response,Some(p.result().operand)))
            && end.seats[i as int].view.traffic.unwrap().1==Some(p.frame())
            && end.app.queue.0.0.awaiting_receipt==u.app.queue.0.0.awaiting_receipt.insert(k,
                crate::queue_game::Parked{owner:k,record:p.result().record})
            && forall|n:int|0<=n<u.seats.len() && n!=i ==> #[trigger] end.seats[n]==u.seats[n])
        ||| (exists|k:int|0<=k<h.len() && k!=j && request::matching(#[trigger] request::event(h[k]),p.opened()))
        ||| !endpoint_origin::packet_events::counts(endpoint_origin::packet_events::Query::ResponderReceives,
            request::prefix(h).push(request::opened(p.opened())),fd)
    }),
{
    crate::admission::response(z,u,input,act,i,h,j,s,p.opened(),p.result(),fd);
    if app::plan(z,u,input,act)==app::Plan::Response(i,Some(p.result())){
        app::publication(z,u,i,Some(p.frame()),p.result());
    }
}
}
