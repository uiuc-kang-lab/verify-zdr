// The compared tapes are obtained from the live producer invocations.
use super::*;
use super::model_answer_agreement as pair;
use crate::ideal_private_completion as ideal;
use super::selected_delivery_observation as real;
use confined_boundary::effects::{Hash,Io,Error};
use event_scheduler::PrivateResponse;
use joint_environment::PrivateReply;

verus! {

pub open spec fn common_inputs<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    e:Event<Pinned<'m,'p,L,C,F,K>>,claim:ideal::Claim,address:(usize,usize))->bool {
    match e {
        Event::Complete(g,body,_,h,out,_,_)=>{
            &&& address==g.address() && seq![1u8]+g.request_id()+body==claim.request
            &&& h.source().shape()==claim.shape && out.len()==claim.generated.len()
        },
        _=>false,
    }
}

pub open spec fn record_or_collision<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    e:Event<Pinned<'m,'p,L,C,F,K>>,claim:ideal::Claim,left:Seq<PrivateReply>,right:Seq<PrivateReply>,
    size:ideal::ResponseLength)->bool {
    match e {
        Event::Complete(_,_,record,h,_,end,_)=>{
            ||| left==right && end==claim.end && record.len()==10+size.value()
            ||| collision::<L>(h.source().loaded().bytes(),claim.source)
        },
        _=>false,
    }
}

pub fn deliver<'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection,Y:Noise,I:Io,H:Hash>(
    port:&Client<'b>,registry:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    wire:ideal::Wire<'a,Y,H>,io:&mut I,length:ideal::Length<'a>,pending:ideal::Pending<'a,L,IK>
)->(out:(Option<PrivateResponse>,Result<Option<ideal::Answer>,Error>,Ghost<real::Step<Pinned<'m,'p,L,C,F,K>>>,Ghost<ideal::ResponseLength>))
    where G::Reply:SecondReply,
    requires old(registry).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        pending.valid(),wire.channel().valid(),K::DIGEST==IK::DIGEST,
    ensures final(registry).valid(),out.2@.valid(),out.2@.response==out.0,
        10+out.3@.value()==pending.answer().record@.len(),
        real::classified_at(old(registry),final(registry),out.2@,pending.claim().source),
        ({
            let step=out.2@;let e=step.after.last();
            let observed=old(registry).ledger().witness(step.grant);
            &&& (step.classified matches Some(Delivered::Qualified(_))) ==> observed.is_some()
            &&& (step.classified matches Some(Delivered::Qualified(_))) && (out.1 matches Ok(Some(_)))
                && common_inputs(e,pending.claim(),pending.answer().address)
                && observed.unwrap().decisions()==pending.claim().decisions ==>
                    record_or_collision(e,pending.claim(),step.actual(),ideal::observed(out.1),out.3@)
        }),
{
    let ghost held=pending;let ghost start=*registry;
    let result=pair::paired(port,registry,wire,io,length,pending);
    proof {
        let step=result.2@;let e=step.after.last();let obs=start.ledger().witness(step.grant);
        if (step.classified matches Some(Delivered::Qualified(_))) && (result.1 matches Ok(Some(_)))
            && common_inputs(e,held.claim(),held.answer().address) && obs.unwrap().decisions()==held.claim().decisions {
            if let Event::Complete(g,body,record,h,out,end,_)=e {
                let model=h.source();let src=model.loaded().bytes();let w=obs.unwrap();let claim=held.claim();
                if src==claim.source {
                    assert(w.valid() && w.source()==h && w.input()==body && w.output()==out && w.completion()==end);
                    assert(model.bound());
                    assert(claim.request.skip(9) =~= body) by {assert(g.request_id().len()==8);}
                    assert(crate::actual_status(end)==crate::actual_status(claim.end));
                    match (end,claim.end) {
                        (Completion::Complete(a),Completion::Complete(b))=>{assert(a==b);},
                        _=>{},
                    }
                    assert(end==claim.end);
                    assert(pair::aligned(e,claim,held.answer().address));
                    assert(pair::compared(e,claim,step.actual(),ideal::observed(result.1),result.3@));
                }
            }
        }
    }
    result
}
}
