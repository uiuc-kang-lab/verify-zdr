// One selected-registry call, observed through the existing joint environment.
use super::*;
extern crate alloc;
use self::alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use crate::joint_port_delivery::{answer, completion_delta, returned};
use event_scheduler::PrivateResponse;
use joint_environment::{Bytes, PrivateReply, Reply, Round};

verus! {

pub struct Step<A:Handler> {
    pub grant:Grant,
    pub before:Seq<Event<A>>,
    pub after:Seq<Event<A>>,
    pub response:Option<PrivateResponse>,
    pub classified:Option<Delivered>,
}

impl<A:Handler> Step<A> {
    pub open spec fn actual(self)->Seq<PrivateReply> {
        returned(self.grant,self.response)
    }
    pub open spec fn authorized(self)->Seq<PrivateReply> {
        completion_delta(shared::for_grant(self.before,self.grant),shared::for_grant(self.after,self.grant))
    }
    pub open spec fn unmatched(self)->bool {
        self.classified matches Some(Delivered::Unmatched(_))
    }
    pub open spec fn valid(self)->bool {
        &&& self.authorized()==completion_delta(self.before,self.after)
        &&& (self.actual()!=self.authorized())==self.unmatched()
        &&& match self.classified {
            None=>self.before==self.after && self.response.is_none() && self.authorized().len()==0,
            Some(Delivered::Unmatched(p))=>self.before==self.after && self.response==Some(p)
                && self.authorized().len()==0 && self.actual()==answer(self.grant,p.record@),
            Some(Delivered::Qualified(p))=>self.response==Some(p)
                && self.actual()==self.authorized() && self.authorized()==answer(self.grant,p.record@)
                && self.after==self.before.push(self.after.last())
                && (self.after.last() matches Event::Complete(g,_,bytes,..) && g==self.grant && bytes==p.record@),
        }
        &&& self.response matches Some(p) ==> self.actual().len()==1
                && self.actual()[0].address==self.grant.address() && self.actual()[0].reply==Reply::Record(p.record@)
    }
}

proof fn appended<A:Handler>(before:Seq<Event<A>>,after:Seq<Event<A>>,g:Grant,record:Bytes)
    requires after==before.push(after.last()),shared::for_grant(before,g).len()==2,
        shared::for_grant(after,g).len()==3,
        (shared::for_grant(after,g)[2] matches Event::Complete(gg,_,bytes,..) && gg==g && bytes==record),
    ensures shared::for_grant(after,g)[2]==after.last(),
        completion_delta(before,after)==answer(g,record),
        completion_delta(shared::for_grant(before,g),shared::for_grant(after,g))==answer(g,record),
{
    let e=after.last();let a=shared::for_grant(before,g);let b=shared::for_grant(after,g);
    before.lemma_filter_push(e,|v:Event<A>| v.grant()==g);
    assert(b==a.push(e));
    assert(before.is_prefix_of(after)) by {
        assert forall|i:int| 0<=i<before.len() implies #[trigger] after[i]==before[i] by {}
    }
    assert(a.is_prefix_of(b)) by {
        assert forall|i:int| 0<=i<a.len() implies #[trigger] b[i]==a[i] by {}
    }
}


// Store the exact private state on both sides of a finite call so that an
// interleaved later delivery cannot move the source or model explanation.
pub open spec fn classified_at<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    before:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,after:&Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,
    step:Step<Pinned<'m,'p,L,C,F,K>>,selected:Bytes,
)->bool where G::Reply:SecondReply {
    let g=step.grant;let k=g.seat() as int;let row=after.rows()[k];
    &&& step.before==before.log() && step.after==after.log()
    &&& step.response.is_some()==shared::deliverable(before,g)
    &&& step.response matches Some(p) ==> shared::released_record(before,g,p)
    &&& step.unmatched() ==> shared::delivery_failure(before,g) && row.phase()==AccountPhase::ValidatedOnly
    &&& step.classified matches Some(Delivered::Qualified(p)) ==> explains(row,step.after.last(),selected)
        && row.completed()==Some(p.record@) && row.submitted()==before.rows()[k].submitted()
    &&& step.classified.is_none() ==> after.rows()==before.rows()
}

pub fn deliver<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    port:&Client<'b>,r:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,Ghost(selected):Ghost<Bytes>,
)->(result:(Option<PrivateResponse>,Ghost<Step<Pinned<'m,'p,L,C,F,K>>>)) where G::Reply:SecondReply,
    requires old(r).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        L::hash_model(selected)==K::DIGEST,
    ensures final(r).valid(),result.1@.valid(),result.1@.grant==port.binding(),result.1@.response==result.0,
        classified_at(old(r),final(r),result.1@,selected),

{
    let ghost before=r.log();
    let ghost g=port.binding();
    let outcome=selected_private_delivery::deliver(port,r,Ghost(selected));
    let ghost classified=outcome;
    let value=match outcome {
        None=>None,
        Some(Delivered::Unmatched(p))=>Some(p),
        Some(Delivered::Qualified(p))=>{
            proof {
                old(r).owner_history(g.seat());
                assert(shared::for_grant(before,g).len()==2);
                appended(before,r.log(),g,p.record@);
            }
            Some(p)
        },
    };
    let ghost step=Step{grant:g,before,after:r.log(),response:value,classified};
    (value,Ghost(step))
}

// Both observations use the *same* call sequence. Each public row carries
// the environment's explicit signal and public feedback for that position.
pub open spec fn rounds<A:Handler,P>(steps:Seq<Step<A>>,feedback:Seq<(Bytes,P)>,actual:bool)->Seq<Round<P>> {
    Seq::new(steps.len(),|i:int| Round {
        signal:feedback[i].0,public:feedback[i].1,
        private:if actual {steps[i].actual()} else {steps[i].authorized()}
    })
}

pub open spec fn equal_feedback_result<A:Handler,P>(steps:Seq<Step<A>>,left:Seq<(Bytes,P)>,right:Seq<(Bytes,P)>)->bool {
        let a=rounds(steps,left,true);let b=rounds(steps,right,false);
        &&& joint_environment::host_history(a)==joint_environment::host_history(b)
        &&& forall|i:int| 0<=i<steps.len() ==> (#[trigger] a[i]!=b[i])==steps[i].unmatched()
        &&& (a!=b)==(exists|i:int| 0<=i<steps.len() && #[trigger] steps[i].unmatched())
}

pub proof fn finite_observation<A:Handler,P>(steps:Seq<Step<A>>,left:Seq<(Bytes,P)>,right:Seq<(Bytes,P)>)
    requires steps.len()==left.len(),left==right,
        forall|i:int| 0<=i<steps.len() ==> #[trigger] steps[i].valid(),
    ensures equal_feedback_result(steps,left,right),
{
    let a=rounds(steps,left,true);let b=rounds(steps,right,false);
    joint_environment::host_prefix_equal(a,b);
    assert forall|i:int| 0<=i<steps.len() implies (#[trigger] a[i]!=b[i])==steps[i].unmatched() by {
        assert(steps[i].valid());
    }
    if exists|i:int| 0<=i<steps.len() && #[trigger] steps[i].unmatched() {
        let i=choose|i:int| 0<=i<steps.len() && #[trigger] steps[i].unmatched();
        assert(a[i]!=b[i]);
        assert(a!=b);
    } else {
        assert(a =~= b);
    }
}

// A real finite list of capability invocations; callers can repeat or
// interleave port references. Ghost snapshots record each individual call.
pub fn deliveries<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection,W>(
    ports:&[&Client<'b>],r:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,Ghost(selected):Ghost<Bytes>,
    Ghost(feedback):Ghost<Seq<(Bytes,W)>>,
)->(result:(Vec<Option<PrivateResponse>>,Ghost<Seq<Step<Pinned<'m,'p,L,C,F,K>>>>,
    Ghost<Seq<Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>>>)) where G::Reply:SecondReply,
    requires old(r).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        L::hash_model(selected)==K::DIGEST,feedback.len()==ports.len(),
    ensures final(r).valid(),equal_feedback_result(result.1@,feedback,feedback),result.0.len()==ports.len(),result.1@.len()==ports.len(),
        result.2@.len()==ports.len()+1, result.2@[0]==*old(r), result.2@.last()==*final(r),
        ports.len()==0 ==> old(r).log()==final(r).log(),
        ports.len()>0 ==> result.1@[0].before==old(r).log() && result.1@.last().after==final(r).log(),
        forall|j:int| 0<=j<ports.len() ==> ({
            let step=#[trigger] result.1@[j];
            &&& classified_at(&result.2@[j],&result.2@[j+1],step,selected)
            &&& step.valid() && step.grant==ports[j].binding() && step.response==result.0@[j]
            &&& j>0 ==> step.before==result.1@[j-1].after
        }),
{
    let mut values=Vec::new();
    let ghost mut steps:Seq<Step<Pinned<'m,'p,L,C,F,K>>>=Seq::empty();
    let ghost mut states=seq![*r];
    let mut i=0;
    while i<ports.len()
        invariant r.valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
            L::hash_model(selected)==K::DIGEST, i<=ports.len(),values.len()==i,steps.len()==i,
            states.len()==i+1, states[0]==*old(r),states.last()==*r,
            i==0 ==> old(r).log()==r.log(),
            i>0 ==> steps[0].before==old(r).log() && steps.last().after==r.log(),
            forall|j:int| 0<=j<i ==> ({
                let s:Step<Pinned<'m,'p,L,C,F,K>>=#[trigger] steps[j];
                &&& classified_at(&states[j],&states[j+1],s,selected)
                &&& s.valid() && s.grant==ports[j].binding() && s.response==values@[j]
                &&& j>0 ==> s.before==steps[j-1].after
            }),
        decreases ports.len()-i,
    {
        let (value,Ghost(step))=deliver(ports[i],r,Ghost(selected));
        values.push(value);
        proof { steps=steps.push(step); states=states.push(*r); }
        i+=1;
    }
    proof {
        assert forall|j:int| 0<=j<steps.len() implies #[trigger] steps[j].valid() by {}
        finite_observation(steps,feedback,feedback);
    }
    (values,Ghost(steps),Ghost(states))
}
}
