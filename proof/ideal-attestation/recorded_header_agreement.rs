// The callback witness identifies the same qualified invocation as the public-header product.
use super::*;
use super::{model_answer_agreement as model, paired_length_release as header,
    recorded_producer_agreement as recorded, selected_delivery_observation as real};
use crate::{ideal_private_completion as ideal, scheduled_ideal_release as schedule};
use confined_boundary::effects::Error;
use confined_inference::generation_verified::clear_polls;
use schedule::online::Ticket;

verus! {
pub open spec fn returned_together<'m,'p,L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    step:real::Step<Pinned<'m,'p,L,C,F,K>>,claim:ideal::Claim,target:ideal::Answer,held:nat)->bool {
    match step.after.last() {
        Event::Complete(g,_,record,_,_,end,_)=>{
            &&& end==claim.end && step.response.is_some() && step.response.unwrap().record@==record
            &&& target.address==g.address() && target.record@==record && record.len()==held+10
            &&& step.actual()==seq![target.private()]
        },
        _=>false,
    }
}

pub open spec fn joined<'r,'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection>(
    before:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,step:real::Step<Pinned<'m,'p,L,C,F,K>>,
    target:Result<Option<ideal::Answer>,Error>,held:schedule::Private<'r,'a,L,IK>,ticket:Option<Ticket>
)->bool where G::Reply:SecondReply {
    let obs=before.ledger().witness(step.grant);
    let claim=held.pending().claim();
    let e=step.after.last();
    &&& (step.classified matches Some(Delivered::Qualified(_))) ==> obs.is_some()
    &&& (step.classified matches Some(Delivered::Qualified(_))) && (target matches Ok(Some(_)))
        && recorded::common_inputs(e,claim,held.seat().owner()) ==> {
            let seen=obs.unwrap().decisions();
            let same=clear_polls(seen)==clear_polls(claim.decisions);
            let both_cancelled=!clear_polls(seen) && !clear_polls(claim.decisions);
            let exact=returned_together(step,claim,target.unwrap().unwrap(),held.held());
            let conflict=e matches Event::Complete(_,_,_,h,_,_,_) && collision::<L>(h.source().loaded().bytes(),claim.source);
            &&& same ==> exact || conflict
            &&& both_cancelled ==> exact && claim.end==Completion::Cancelled && held.held()==0
            &&& seen==claim.decisions && !conflict ==> exact
            &&& ticket matches Some(t) ==> t.valid() && shared::relayed_owner(before,step.grant)
                && header::public_match(t,step.grant,before.ledger().base().view().entries()[step.grant.seat() as int].live().rsend.unwrap().wire) ==> {
                    &&& t.body()+10==step.response.unwrap().record@.len()
                    &&& same && !conflict ==> exact && t.body()==held.held()
                    &&& both_cancelled ==> exact && t.body()==0 && held.held()==0
                    &&& t.body()!=held.held() || !exact ==> !same || conflict
                }
        }
}

pub proof fn compare<'r,'b,'m,'p,'a,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,IK:ideal::Selection>(
    before:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,after:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    step:real::Step<Pinned<'m,'p,L,C,F,K>>,target:Result<Option<ideal::Answer>,Error>,
    held:schedule::Private<'r,'a,L,IK>,ticket:Option<Ticket>
) where G::Reply:SecondReply,
    requires step.valid(),held.valid(),held.witness().value()==held.held(),K::DIGEST==IK::DIGEST,
        real::classified_at(before,after,step,held.pending().claim().source),
        (target matches Ok(Some(a)) ==> a==held.pending().answer()),
        (step.classified matches Some(Delivered::Qualified(_))) && (target matches Ok(Some(_)))
            && model::aligned(step.after.last(),held.pending().claim(),held.seat().owner()) ==>
                model::compared(step.after.last(),held.pending().claim(),step.actual(),ideal::observed(target),held.witness()),
        ticket matches Some(t) ==> t.valid() && shared::relayed_owner(before,step.grant)
            && header::public_match(t,step.grant,before.ledger().base().view().entries()[step.grant.seat() as int].live().rsend.unwrap().wire)
            ==> step.response.is_some() && step.response.unwrap().record@.len()==t.body()+10,
    ensures joined(before,step,target,held,ticket),
{
    let claim=held.pending().claim();
    let e=step.after.last();let obs=before.ledger().witness(step.grant);
    if let (Some(Delivered::Qualified(_)),Ok(Some(a)))=(step.classified,target) {
        if recorded::common_inputs(e,claim,held.seat().owner()) {
            assert(shared::recorded_for(before,step.grant,e));
            let w=obs.unwrap();
            if let Event::Complete(g,body,record,h,out,end,_)=e {
                let actual=h.source().loaded().bytes();
                let seen=w.decisions();
                assert(w.valid() && w.source()==h && w.input()==body && w.output()==out && w.completion()==end);
                assert(h.source().bound());
                assert(claim.request.skip(9) =~= body) by {assert(g.request_id().len()==8);}
                assert(model::aligned(e,claim,held.seat().owner()));
                if clear_polls(seen)==clear_polls(claim.decisions) && (actual==claim.source || !clear_polls(seen)) {
                    assert(crate::actual_status(end)==crate::actual_status(claim.end));
                    if let (Completion::Complete(n),Completion::Complete(m))=(end,claim.end) {assert(n==m);}
                    assert(end==claim.end);
                    if !clear_polls(seen) {assert(end==Completion::Cancelled);}
                    assert(step.actual()==ideal::observed(target));
                    assert(a.record@==record);
                    if !clear_polls(seen) {
                        assert(a.record@[9]==2);
                        assert(a.record@.len()==10);
                    }
                    assert(returned_together(step,claim,a,held.held()));
                }
            }
        }
    }
}
}
