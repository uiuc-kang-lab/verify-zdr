// Retrospective product on the registered owner, public header and honest client.
use super::*;
use super::{selected_delivery_observation as real,model_answer_agreement as model};
use crate::{ideal_private_completion as ideal,scheduled_ideal_release as schedule};
use schedule::online::Ticket;
use confined_boundary::{offer,effects::{self,Error,Hash,Io}};
use confined_boundary::effects::dummy_client;
use event_scheduler::PrivateResponse;

verus! {
proof fn same_word(a:u32,b:u32)
    requires offer::word_bytes(a)==offer::word_bytes(b),
    ensures a==b,
{
    let x=offer::word_bytes(a);let y=offer::word_bytes(b);
    assert(x[0]==y[0] && x[1]==y[1] && x[2]==y[2] && x[3]==y[3]);
    assert(a==b) by(bit_vector)
        requires ((a>>24) as u8)==((b>>24) as u8), ((a>>16) as u8)==((b>>16) as u8),
            ((a>>8) as u8)==((b>>8) as u8),a as u8==b as u8;
}

// The compared ciphertext comes from the addressed source's actual ResponderSend.
pub open spec fn public_match(t:Ticket,g:Grant,cipher:Seq<u8>)->bool {
    t.owner()==g.address() && cipher.len()<=u32::MAX &&
        t.header()==offer::word_bytes(cipher.len() as u32)
}

proof fn matching_receipt<C:Noise,H:Hash>(ready:dummy_client::Ready<C>,prior:Seq<u8>,after:Seq<u8>,
    received:Seq<u8>,rec:Seq<u8>)
    requires after==prior+received, dummy_client::admitted::<C,H>(ready,prior,after,rec),
    ensures rec==H::digest(received.skip(4))@,
{
    let (ct,_)=choose|ct:Seq<u8>,plain:Seq<u8>| after==prior+effects::frame(ct)
        && 26<=ct.len()<=ready.approval().max_response+26
        && #[trigger] dummy_client::opened_on(ready,ct,plain) && plain.len()+16==ct.len()
        && confined_boundary::records::response_valid(plain,confined_boundary::length_dummy::synthetic_id(),ready.approval().max_response as usize)
        && rec==H::digest(ct)@;
    assert((prior+received).skip(prior.len() as int) =~= received);
    assert((prior+effects::frame(ct)).skip(prior.len() as int) =~= effects::frame(ct));
    assert(received==effects::frame(ct));
    assert(received.skip(4) =~= ct);
}

pub fn collect<'r,'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection,
    Y:Noise,I:Io,H:Hash>(
    port:&Client<'b>,reg:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,io:&mut I,request:ideal::Length<'a>,held:schedule::Private<'r,'a,L,IK>,
    Ghost(context):Ghost<Option<Ticket>>,
)->(out:(Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<Pinned<'m,'p,L,C,F,K>>>))
    where G::Reply:SecondReply,
    requires old(reg).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        held.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(reg).valid(),out.2@.valid(),out.2@.grant==port.binding(),out.2@.response==out.0,
        real::classified_at(old(reg),final(reg),out.2@,held.pending().claim().source),
        ({
            let step=out.2@;let peer=ideal::observed(out.1);let claim=held.pending().claim();
            let real_send=old(reg).ledger().base().view().entries()[step.grant.seat() as int].live().rsend;
            &&& out.1 matches Ok(Some(a)) ==> a==held.pending().answer()
            &&& (out.1 is Ok) ==> final(io).flushed().len()==old(io).flushed().len()+2 && final(io).flushed().last()==final(io).observed()
            &&& (out.1 matches Ok(None)) ==> wire.address()!=held.seat().owner() || request.value()!=held.pending().length()
            &&& out.0.is_none() && !(out.1 matches Ok(Some(_))) ==> step.actual()==peer
            &&& out.0.is_some() != (out.1 matches Ok(Some(_))) ==> step.actual()!=peer
            &&& step.unmatched() ==> shared::delivery_failure(old(reg),step.grant)
            &&& context matches Some(t) ==> t.valid() && t.complete() && wire.address()==t.owner()
                && (out.1 is Ok) && final(io).received()==old(io).received()+t.emitted() ==>
                    final(io).observed()==(old(io).observed()+effects::frame(dummy_client::ciphertext(wire.channel(),request.value() as nat)))
                        +effects::frame(H::digest(t.emitted().skip(4))@)
            &&& shared::relayed_owner(old(reg),step.grant) ==> (step.classified matches Some(Delivered::Qualified(p))
                    && real_send.is_some() && p.record@.len()+16==real_send.unwrap().wire.len())
            &&& (step.classified matches Some(Delivered::Qualified(_))) && (out.1 matches Ok(Some(_)))
                && model::aligned(step.after.last(),claim,held.seat().owner()) ==>
                    model::compared(step.after.last(),claim,step.actual(),peer,held.witness())
            &&& context matches Some(t) ==> t.valid() && shared::relayed_owner(old(reg),step.grant)
                && public_match(t,step.grant,real_send.unwrap().wire) ==> {
                    &&& out.0.is_some() && out.0.unwrap().record@.len()==t.body()+10
                    &&& (out.1 matches Ok(Some(_))) && model::aligned(step.after.last(),claim,held.seat().owner())
                        && (step.after.last() matches Event::Complete(_,_,_,h,_,end,_) && model::status(end)==model::status(claim.end)
                            && (model::status(end)!=0 || h.source().loaded().bytes()==claim.source)) ==>
                                t.body()==held.held() && step.actual()==peer
                    &&& (out.1 matches Ok(Some(_))) && model::aligned(step.after.last(),claim,held.seat().owner())
                        && (t.body()!=held.held() || step.actual()!=peer) ==>
                            (step.after.last() matches Event::Complete(_,_,_,h,_,end,_) &&
                                (model::status(end)!=model::status(claim.end) || (model::status(end)==0 && collision::<L>(h.source().loaded().bytes(),claim.source))))
                }
        }),
{
    let ghost saved=held;
    let ghost pending=held.pending();
    proof {held.witness_value();}
    let (source,Ghost(step))=real::deliver(port,reg,Ghost(pending.claim().source));
    let target=match wire.exchange(io,request) {
        Ok(flushed)=>Ok(held.finish(flushed)),
        Err(e)=>Err(e),
    };
    let ghost snapshot=target;
    proof {
        let peer=ideal::observed(target);
        if let (Some(Delivered::Qualified(_)),Ok(Some(_)))=(step.classified,snapshot) {
            let event=step.after.last();
            if model::aligned(event,pending.claim(),saved.seat().owner()) {
                model::records_agree(reg.rows()[step.grant.seat() as int],event,&pending,step.actual(),peer,saved.witness());
            }
        }
        if source.is_none() && !(target matches Ok(Some(_))) {assert(step.actual() =~= peer);}
        if let Some(t)=context {
            if target.is_ok() && t.complete() && io.received()==old(io).received()+t.emitted() {
                let rec=choose|rec:Seq<u8>| rec.len()==32 && dummy_client::admitted::<Y,H>(wire.channel(),old(io).received(),io.received(),rec)
                    && io.observed()==(old(io).observed()+effects::frame(dummy_client::ciphertext(wire.channel(),request.value() as nat)))+#[trigger] effects::frame(rec);
                matching_receipt::<Y,H>(wire.channel(),old(io).received(),io.received(),t.emitted(),rec);
            }
            if t.valid() && shared::relayed_owner(old(reg),step.grant) {
                let send=old(reg).ledger().base().view().entries()[step.grant.seat() as int].live().rsend.unwrap();
                if public_match(t,step.grant,send.wire) {
                    same_word((t.body()+26) as u32,send.wire.len() as u32);
                    assert(source.unwrap().record@.len()==t.body()+10);
                }
            }
        }
    }
    (source,target,Ghost(step))
}
}

use scheduled_source as clock;
use clock::flight_sessions::{TrafficOracle as PublicTraffic,first_read_pool::flight_stream::flight_history::PublicProjection as PublicView};
use clock::application_lane::{Digest as PublicDigest,Side as PublicSide};

verus! {
pub enum ResultAtCut<'r,'a,L:Loader,IK:ideal::Selection,Y:Noise,H:Hash,Z:Noise,A:Handler>{
    Waiting(schedule::Peer<'r,Z>,ideal::Wire<'a,Y,H>,ideal::Length<'a>,schedule::Private<'r,'a,L,IK>),
    Finished(Result<(),Error>,Ghost<Ticket>,Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<A>>),
}

pub fn resume<'r,'b,'m,'p,'a,Q:PublicTraffic,V:PublicView,B:PublicDigest,Z:Noise,J:Io,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,L:Loader,C:client::Primitives,F:FnMut()->bool,
    K:Selection,IK:ideal::Selection,Y:Noise,I:Io,H:Hash>(
    scheduler:&mut schedule::Source<'r,Q,V,B>,board:&mut schedule::Board<'r>,seat:schedule::Seat<'r>,
    delivery:clock::application_frame::Transfer<usize>,responder:schedule::Peer<'r,Z>,server:&mut J,
    port:&Client<'b>,registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,client:&mut I,request:ideal::Length<'a>,held:schedule::Private<'r,'a,L,IK>,
)->(out:(clock::Outcome,ResultAtCut<'r,'a,L,IK,Y,H,Z,Pinned<'m,'p,L,C,F,K>>))
    where G::Reply:SecondReply,Q::Reply:clock::SecondReply,
    requires old(scheduler).core().valid(),schedule::fits(old(board).rows(),seat),
        old(registry).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        held.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(scheduler).core().valid(),schedule::fits(final(board).rows(),seat),final(registry).valid(),
        match out.1 {
            ResultAtCut::Waiting(p,w,q,h)=>p==responder && w==wire && q==request && h==held &&
                *final(registry)==*old(registry) && *final(client)==*old(client) && *final(server)==*old(server),
            ResultAtCut::Finished(ack,ticket,actual,target,projection)=>{
                let t=ticket@;let step=projection@;
                let send=old(registry).ledger().base().view().entries()[step.grant.seat() as int].live().rsend;
                let observed=ideal::observed(target);let claim=held.pending().claim();
                &&& t.valid() && t.owner()==seat.owner() && t.complete()==ack.is_ok()
                &&& old(scheduler).core().prefix(PublicSide::Server,seat.owner().1).len()<4
                &&& t.header()==final(scheduler).core().prefix(PublicSide::Server,seat.owner().1)
                &&& out.0 matches clock::Outcome::Bytes(b) && b.len()>0 && t.header()==old(scheduler).core().prefix(PublicSide::Server,seat.owner().1)+b@
                &&& t.complete() ==> responder.seat()==seat && t.emitted()==confined_boundary::effects::measured_prelude::dummy_epoch::response(responder.ready(),t.body() as nat)
                    && final(server).observed()==old(server).observed()+t.emitted()
                &&& step.valid() && step.grant==port.binding() && step.response==actual
                &&& step.unmatched() ==> shared::delivery_failure(old(registry),step.grant)
                &&& actual.is_some() != (target matches Ok(Some(_))) ==> step.actual()!=observed
                &&& target matches Ok(Some(a)) ==> a==held.pending().answer()
                    && final(client).flushed().len()==old(client).flushed().len()+2 && final(client).flushed().last()==final(client).observed()
                &&& t.complete() && wire.address()==seat.owner() && target.is_ok()
                    && final(client).received()==old(client).received()+t.emitted() ==>
                    final(client).observed()==(old(client).observed()+effects::frame(dummy_client::ciphertext(wire.channel(),request.value() as nat)))
                        +effects::frame(H::digest(t.emitted().skip(4))@)
                &&& shared::relayed_owner(old(registry),step.grant) && public_match(t,step.grant,send.unwrap().wire) ==> {
                    &&& step.classified matches Some(Delivered::Qualified(p)) && p.record@.len()==t.body()+10
                    &&& (target matches Ok(Some(_))) && model::aligned(step.after.last(),claim,held.seat().owner()) ==> {
                        &&& model::compared(step.after.last(),claim,step.actual(),observed,held.witness())
                        &&& (t.body()!=held.held() || step.actual()!=observed) ==>
                            (step.after.last() matches Event::Complete(_,_,_,h,_,end,_) &&
                              (model::status(end)!=model::status(claim.end) || (model::status(end)==0 && collision::<L>(h.source().loaded().bytes(),claim.source))))
                    }
                }
            },
        },
{
    let (written,dispatch)=schedule::online::advance(scheduler,board,seat,delivery,responder,server);
    match dispatch {
        schedule::online::Dispatch::Waiting(peer)=>(written,ResultAtCut::Waiting(peer,wire,request,held)),
        schedule::online::Dispatch::Sent(ack,proof_ticket)=>{
            let ghost ticket=proof_ticket@;
            let (source,target,step)=collect(port,registry,wire,client,request,held,Ghost(Some(ticket)));
            (written,ResultAtCut::Finished(ack,Ghost(ticket),source,target,step))
        },
    }
}
}
