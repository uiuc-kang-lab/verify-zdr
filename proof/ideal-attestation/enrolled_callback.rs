// Join the two independently polled endpoints to their private delivery capabilities.
use super::*;
use super::recorded_producer_agreement as measured;
use super::selected_delivery_observation as real;
use crate::ideal_private_completion as ideal;
use crate::enrolled_callback_port as port;
use confined_inference::generation_verified as gv;
use confined_boundary::effects::{Hash,Io,Error};
use event_scheduler::PrivateResponse;
use joint_environment::PrivateReply;

verus! {
pub open spec fn common_enrollment<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    e:Event<Pinned<'m,'p,L,C,F,K>>,claim:ideal::Claim)->bool{
    match e{
        Event::Complete(g,_,_,h,..)=>claim.enrollment matches Some((addr,id,_))
            && addr==g.address() && id==g.request_id() && h.source().enrollment()==claim.enrollment,
        _=>false,
    }
}

pub open spec fn coupled<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    e:Event<Pinned<'m,'p,L,C,F,K>>,claim:ideal::Claim,p:Seq<bool>,seen:Seq<bool>,left:Seq<PrivateReply>,right:Seq<PrivateReply>,
    size:ideal::ResponseLength)->bool{
    match e{
        Event::Complete(_,body,record,h,out,end,_)=>{
            let source=h.source().loaded().bytes();
            let natural=port::baseline(bf16_weights(source),h.source().shape(),body,out.len());
            let d=gv::cut(p,0,natural);let first=gv::first_stop(p,0,natural.1);
            ||| collision::<L>(source,claim.source)
            ||| {
                &&& left==right && record.len()==10+size.value() && end==claim.end
                &&& seen==claim.decisions && seen==port::booleans(port::raw(p,d.1))
                &&& crate::actual_status(end)==port::ordinary(d.0)
                &&& port::sufficient(p,natural.1)==(seen.len()<=p.len())
                &&& port::sufficient(p,natural.1)==(d.0!=gv::Verdict::Unavailable)
                &&& port::sufficient(p,natural.1) ==> forall|i:nat| i<seen.len() ==> (#[trigger] gv::at(p,i)).is_some()
                &&& first.is_none() ==> d==natural && seen.len()==natural.1 && gv::clear_polls(seen)
                &&& first matches Some(k) ==> seen.len()==k+1 && seen.last()
                    && (if k<p.len(){d.0==gv::Verdict::Cancelled && gv::at(p,k)==Some(true)}
                        else{k==p.len() && d.0==gv::Verdict::Unavailable && gv::at(p,k).is_none()})
            }
        },_=>false,
    }
}

pub fn deliver<'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection,Y:Noise,I:Io,H:Hash>(
    client:&Client<'b>,registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,io:&mut I,length:ideal::Length<'a>,pending:ideal::Pending<'a,L,IK>
)->(out:(Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<Pinned<'m,'p,L,C,F,K>>>,Ghost<ideal::ResponseLength>))
    where G::Reply:SecondReply,
    requires old(registry).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        pending.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(registry).valid(),out.2@.valid(),out.2@.response==out.0,
        real::classified_at(old(registry),final(registry),out.2@,pending.claim().source),
        ({
            let step=out.2@;let event=step.after.last();
            let w=old(registry).ledger().witness(step.grant);
            (step.classified matches Some(Delivered::Qualified(_))) && (out.1 matches Ok(Some(_)))
                && measured::common_inputs(event,pending.claim(),pending.answer().address)
                && common_enrollment(event,pending.claim()) ==>
                    w.is_some() && coupled(event,pending.claim(),pending.claim().enrollment.unwrap().2,w.unwrap().decisions(),step.actual(),ideal::observed(out.1),out.3@)
        }),
{
    let ghost start=*registry;let ghost held=pending;
    let result=measured::deliver(client,registry,wire,io,length,pending);
    proof {
        let step=result.2@;let event=step.after.last();let claim=held.claim();
        let observation=start.ledger().witness(step.grant).unwrap();
        if (step.classified matches Some(Delivered::Qualified(_))) && (result.1 matches Ok(Some(_)))
            && measured::common_inputs(event,claim,held.answer().address) && common_enrollment(event,claim) {
            if let Event::Complete(g,body,record,h,out,end,_)=event {
                let model=h.source();let bytes=model.loaded().bytes();let seen=observation.decisions();
                if bytes==claim.source {
                    assert(observation.valid() && observation.source()==h && observation.input()==body && observation.output()==out && observation.completion()==end);
                    assert(model.bound());
                    assert(claim.request.skip(9) =~= body) by {assert(g.request_id().len()==8);}
                    let p=claim.enrollment.unwrap().2;
                    let base=port::baseline(bf16_weights(bytes),model.shape(),body,out.len());
                    port::cut_producer(bf16_weights(bytes),model.shape(),body,out.len(),p);
                    port::supply(p,base);port::relation(p,base);
                    gv::first_stop_bounds(p,0,base.1);
                    assert(seen==claim.decisions);
                    assert(measured::record_or_collision(event,claim,step.actual(),ideal::observed(result.1),result.3@));
                }
            }
        }
    }
    result
}

// For any ordinary FnMut, the environment can discharge a local permission for
// every actual call. The two execution lengths and the completion classes are derived.
pub fn authorized<'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection,Y:Noise,I:Io,H:Hash>(
    client:&Client<'b>,registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,io:&mut I,length:ideal::Length<'a>,pending:ideal::Pending<'a,L,IK>,Ghost(supply):Ghost<port::Profile>
)->(out:(Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<Pinned<'m,'p,L,C,F,K>>>,Ghost<ideal::ResponseLength>))
    where G::Reply:SecondReply,
    requires old(registry).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        pending.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(registry).valid(),out.2@.valid(),out.2@.response==out.0,
        real::classified_at(old(registry),final(registry),out.2@,pending.claim().source),
        ({
            let step=out.2@;let event=step.after.last();let w=old(registry).ledger().witness(step.grant);
            (step.classified matches Some(Delivered::Qualified(_))) && (out.1 matches Ok(Some(_)))
                && measured::common_inputs(event,pending.claim(),pending.answer().address)
                && supply.0==step.grant.address() && supply.1==step.grant.request_id()
                && port::locally_authorized(supply.2,w.unwrap().decisions())
                && port::locally_authorized(supply.2,pending.claim().decisions) ==>
                    coupled(event,pending.claim(),supply.2,w.unwrap().decisions(),step.actual(),ideal::observed(out.1),out.3@)
        }),
{
    let ghost start=*registry;let ghost held=pending;
    let result=measured::deliver(client,registry,wire,io,length,pending);
    proof {
        let step=result.2@;let event=step.after.last();let claim=held.claim();
        let w=start.ledger().witness(step.grant).unwrap();let seen=w.decisions();
        if (step.classified matches Some(Delivered::Qualified(_))) && (result.1 matches Ok(Some(_)))
            && measured::common_inputs(event,claim,held.answer().address)
            && port::locally_authorized(supply.2,seen) && port::locally_authorized(supply.2,claim.decisions) {
            if let Event::Complete(g,body,_,h,out,end,_)=event {
                let model=h.source();let bytes=model.loaded().bytes();
                if bytes==claim.source {
                    assert(w.valid() && w.source()==h && w.input()==body && w.output()==out && w.completion()==end);
                    assert(model.bound());
                    assert(claim.request.skip(9) =~= body) by {assert(g.request_id().len()==8);}
                    let base=port::baseline(bf16_weights(bytes),model.shape(),body,out.len());
                    port::cut_producer(bf16_weights(bytes),model.shape(),body,out.len(),supply.2);
                    port::unique(supply.2,base,seen);port::unique(supply.2,base,claim.decisions);
                    port::supply(supply.2,base);port::relation(supply.2,base);gv::first_stop_bounds(supply.2,0,base.1);
                    assert(measured::record_or_collision(event,claim,step.actual(),ideal::observed(result.1),result.3@));
                    let d=gv::cut(supply.2,0,base);
                    assert(crate::actual_status(end)==port::ordinary(d.0));
                    assert(coupled(event,claim,supply.2,seen,step.actual(),ideal::observed(result.1),result.3@));
                }
            }
        }
    }
    result
}

// An enrollment may instead authorize each next decision from the prior prefix.
pub fn adaptive<'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection,Y:Noise,I:Io,H:Hash>(
    client:&Client<'b>,registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,io:&mut I,length:ideal::Length<'a>,pending:ideal::Pending<'a,L,IK>,Ghost(supply):Ghost<((usize,usize),Seq<u8>,port::Policy)>
)->(out:(Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<Pinned<'m,'p,L,C,F,K>>>,Ghost<ideal::ResponseLength>))
    where G::Reply:SecondReply,
    requires old(registry).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        pending.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(registry).valid(),out.2@.valid(),out.2@.response==out.0,
        real::classified_at(old(registry),final(registry),out.2@,pending.claim().source),
        ({
            let step=out.2@;let event=step.after.last();let w=old(registry).ledger().witness(step.grant);
            (step.classified matches Some(Delivered::Qualified(_))) && (out.1 matches Ok(Some(_)))
                && measured::common_inputs(event,pending.claim(),pending.answer().address)
                && supply.0==step.grant.address() && supply.1==step.grant.request_id()
                && port::follows_policy(supply.2,w.unwrap().decisions())
                && port::follows_policy(supply.2,pending.claim().decisions) ==>
                    ({let other=pending.claim().source;
                        event matches Event::Complete(_,_,_,h,..) && (collision::<L>(h.source().loaded().bytes(),other)
                            || (w.unwrap().decisions()==pending.claim().decisions && measured::record_or_collision(event,pending.claim(),step.actual(),ideal::observed(out.1),out.3@)))})
        }),
{
    let ghost start=*registry;let ghost held=pending;
    let result=measured::deliver(client,registry,wire,io,length,pending);
    proof {
        let step=result.2@;let event=step.after.last();let claim=held.claim();
        let w=start.ledger().witness(step.grant).unwrap();let seen=w.decisions();
        if (step.classified matches Some(Delivered::Qualified(_))) && (result.1 matches Ok(Some(_)))
            && measured::common_inputs(event,claim,held.answer().address)
            && port::follows_policy(supply.2,seen) && port::follows_policy(supply.2,claim.decisions) {
            if let Event::Complete(g,body,_,h,out,end,_)=event {
                let model=h.source();let bytes=model.loaded().bytes();
                if bytes==claim.source {
                    assert(w.valid() && w.source()==h && w.input()==body && w.output()==out && w.completion()==end);
                    assert(model.bound());
                    assert(claim.request.skip(9) =~= body) by {assert(g.request_id().len()==8);}
                    let base=port::baseline(bf16_weights(bytes),model.shape(),body,out.len());
                    port::adaptive(base.1,supply.2,seen,claim.decisions);
                    assert(measured::record_or_collision(event,claim,step.actual(),ideal::observed(result.1),result.3@));
                }
            }
        }
    }
    result
}
}
