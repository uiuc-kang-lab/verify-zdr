//! One preinstalled sizing policy for a registered response handoff. A delivered
//! public cancellation or error determines zero; an independent fresh word
//! selects from the same public fallback table at every other addressed handoff.
use crate::{full_record,weighted};
use committed_application::{self as committed,handoff_poll as observed};
use committed::registered_poll::Stamp;
use confined_boundary::client::Primitives;
#[cfg(verus_keep_ghost)]
use confined_boundary::effects;
use handoff_calibration::response_deadline_record::{DecisionRecord,committed_round};
use issued_outputs::RawPort;
use owned_application as real;
use real::causal_sizing::{decide,Decision};
use run_custody::ApplicationRoute;
use vstd::prelude::*;
use wire_origin::Log;

verus! {

/// A fresh draw on the fallback path. Its distribution and independence from
/// the already observed watch prefix belong to the enclosing experiment.
pub trait Words {
    spec fn history(&self)->Seq<u16>;
    fn draw(&mut self)->(word:u16)
        ensures final(self).history()==old(self).history().push(word);
}

pub type Binding = (committed::Order,Log,Stamp,observed::Disclosure);

pub struct Proposal<'p,'s> {
    policy:&'p weighted::Policy<'s>,
    socket:usize,
    zero:Option<Decision>,
    binding:Ghost<Option<Binding>>,
}

impl<'p,'s> Proposal<'p,'s> {
    pub closed spec fn policy(&self)->&'p weighted::Policy<'s> {self.policy}
    pub closed spec fn socket(&self)->usize {self.socket}
    pub closed spec fn binding(&self)->Option<Binding> {self.binding@}
    pub open spec fn disclosed(&self)->bool {self.binding().is_some()}
    pub closed spec fn ready(&self)->bool {
        &&& self.zero.is_some()==self.disclosed()
        &&& self.zero matches Some(d) ==> d.socket()==self.socket() && d.body()==Some(0u32)
        &&& self.binding() matches Some((order,prefix,stamp,mode)) ==> (
            order.valid() && order.socket()==self.socket() && order.cut().is_prefix_of(prefix)
            && stamp.valid() && stamp.route.context==order.ep().context && observed::exposed(mode,stamp.result))
    }
    pub open spec fn attached(&self,order:committed::Order,log:Log)->bool {
        self.binding() matches Some((o,prefix,_,_)) ==> o==order && prefix.is_prefix_of(log)
    }
    pub open spec fn proposed(&self,word:u16)->u32 {
        if self.disclosed() {0} else {self.policy().support().lengths()[self.policy().chosen(word) as int]}
    }
}

/// The caller supplies its registered watch if one is available. A missing
/// watch, another socket, or an undisclosed/unqualified return selects fallback.
/// This operation has no access to the word source, session or pending answer.
pub fn begin<'p,'s,'b>(policy:&'p weighted::Policy<'s>,watch:Option<&observed::Watch<'b>>,socket:usize)
    ->(p:Proposal<'p,'s>)
    requires watch matches Some(w) ==> w.valid(),
    ensures p.ready(),p.policy()==policy,p.socket()==socket,
        p.disclosed()==(watch matches Some(w) && observed::vote(w.history(),socket)==Some(0u32)),
        watch matches Some(w) ==> (p.disclosed() ==> p.binding()==Some((
            w.registered().0,w.registered().1,w.history().1.unwrap(),w.disclosure()))),
{
    if let Some(w)=watch {
        let d=decide(w,socket);
        if d.selected().is_some() {
            let ghost b=(w.registered().0,w.registered().1,w.history().1.unwrap(),w.disclosure());
            return Proposal{policy,socket,zero:Some(d),binding:Ghost(Some(b))};
        }
    }
    Proposal{policy,socket,zero:None,binding:Ghost(None)}
}

/// For a covered source watch the same registered callback sequence also
/// proves the true selected handler contributed no response body. The two
/// worlds supply their own watch, registration and callback provenance.
pub proof fn true_zero<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<real::selected_producer::Selected<'a,X,F>>>(
    app:&real::Sessions<'p,C,G,R,real::selected_producer::Selected<'a,X,F>,P>,
    watch:&real::handoff_poll::Watch<'b>,s:usize,
)
    requires app.valid(),app.pending(s).is_some(),real::handoff_poll::vote(watch.history(),s)==Some(0u32),
        real::handoff_poll::same_calls(watch,app.seats()[s as int].account()->Active_0.order(),&app.pending(s).unwrap(),app.log()),
    ensures app.pending(s).unwrap().completion()==confined_boundary::Completion::Cancelled
        && app.pending(s).unwrap().bytes().len()==10,
{
    real::handoff_poll::at_handoff(app,s,watch);
}

pub fn submit<'r,'p,'s,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>,W:Words>(
    proposal:Proposal<'p,'s>,app:&mut committed::Sessions<'r,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,enabled:bool,poll:Option<usize>,words:&mut W,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<DecisionRecord<K>>,Ghost<Option<u16>>))
    requires proposal.ready(),old(app).valid(),old(journal).valid::<C>(),old(app).pending(proposal.socket()).is_some(),
        ({
            let order=old(app).seats()[proposal.socket() as int].account()->Active_0.order();
            &&& order.ep().response==proposal.policy().cap() && proposal.attached(order,old(app).log())
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let r=out.3@;let c=r.cut();let drawn=out.4@;
        &&& r.valid::<C>() && r.order()==old(app).seats()[proposal.socket() as int].account()->Active_0.order()
        &&& r.decision().socket()==proposal.socket() && r.result()==out.0 && out.0.is_some()==enabled
        &&& r.before()==old(journal).rows() && final(journal).rows()==r.before().push(c)
        &&& c.count==Some(4usize) && c.socket==proposal.socket() && c.poll==poll
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2
        &&& c.initial_header()==(out.0==Some(committed::Outcome::Published))
        &&& drawn.is_none()==proposal.disclosed() && r.decision().body().is_some()
        &&& proposal.disclosed() ==> (r.decision().body()==Some(0u32) && final(words).history()==old(words).history())
        &&& drawn matches Some(w) ==> (r.decision().body()==Some(proposal.proposed(w))
            && final(words).history()==old(words).history().push(w))
        &&& c.bytes==if c.initial_header(){full_record::header(r.decision().body().unwrap())}else{Seq::empty()}
    }),
{
    if let Some(d)=proposal.zero {
        let (result,bytes,delivered,Ghost(r))=committed_round(app,journal,enabled,&d,4,poll);
        proof {
            let c=r.cut();
            if c.initial_header() {
                c.header_bytes::<C>();
                let w=c.work.unwrap();let reply=w.response().unwrap();
                assert(reply.valid(w.order(),w.grant().unwrap()));
                assert(w.order().prediction().response_body==0);
                assert(w.order().response_packet().len()==10 && reply.ciphertext().len()==26);
                assert(w.response_write().unwrap().wire()==effects::frame(reply.ciphertext()));
                assert((full_record::header(0)+reply.ciphertext()).take(4) =~= full_record::header(0));
            } else {assert(c.bytes =~= Seq::<u8>::empty());}
        }
        (result,bytes,delivered,Ghost(r),Ghost(None))
    } else {
        let word=words.draw();
        let (result,bytes,delivered,record)=weighted::committed_sample(app,journal,proposal.socket,enabled,poll,proposal.policy,word);
        (result,bytes,delivered,record,Ghost(Some(word)))
    }
}

/// Count policy selections before any packet acceptance or returned bytes. A
/// disclosed branch contributes only zero, even if the fallback omits rank 0.
pub open spec fn offers(p:&Proposal,body:u32,end:nat)->nat
    recommends end<=weighted::WORDS,
    decreases end,
{
    if end==0 {0} else {
        let i=(end-1) as nat;
        offers(p,body,i)+if p.proposed(i as u16)==body {1nat}else{0nat}
    }
}

proof fn prefix(p:&Proposal,rank:usize,end:nat)
    requires p.ready(),p.policy().support().valid(),weighted::eligible(p.policy().support(),p.policy().cap(),p.policy().tickets()),
        rank<p.policy().support().eligible(p.policy().cap()),end<=weighted::WORDS,
    ensures ({
        let body=p.policy().support().lengths()[rank as int];
        &&& offers(p,body,end)==if p.disclosed() {
            if body==0 {end}else{0nat}
        } else {weighted::draws(p.policy().tickets(),rank,end)}
    }),
    decreases end,
{
    let q=p.policy();let support=q.support();let cap=q.cap();
    if end>0 {
        let i=(end-1) as nat;
        prefix(p,rank,i);
        support.eligible_bounds(cap);
        if !p.disclosed() {
            let j=q.chosen(i as u16);
            assert(j<support.eligible(cap));
            if j<rank {assert(support.lengths()[j as int]<support.lengths()[rank as int]);}
            if j>rank {assert(support.lengths()[rank as int]<support.lengths()[j as int]);}
        }
    }
}

/// With a uniform sizing word independent of this already frozen proposal,
/// divide the fallback count by 65,536. Publication and delivery are later.
pub proof fn counts(p:&Proposal,rank:usize)
    requires p.ready(),p.policy().support().valid(),weighted::eligible(p.policy().support(),p.policy().cap(),p.policy().tickets()),
        rank<p.policy().support().eligible(p.policy().cap()),
    ensures ({
        let q=p.policy();let body=q.support().lengths()[rank as int];let ts=q.tickets();let n=ts.len();
        &&& offers(p,body,65536)==if p.disclosed(){if body==0 {65536nat}else{0nat}}else{
            (65536nat/n)*weighted::occurrences(ts,rank,n)+weighted::occurrences(ts,rank,65536nat%n)
        }
    }),
{
    prefix(p,rank,65536);
    weighted::cycles(p.policy().tickets(),rank,65536);
}

/// Setup is fixed before choosing the environment. Two runs with the same
/// public table and disclosure branch have the same rule for every word.
pub proof fn same_rule(a:&Proposal,b:&Proposal)
    requires a.policy()==b.policy(),a.disclosed()==b.disclosed(),
    ensures forall|w:u16| #[trigger] a.proposed(w)==b.proposed(w),
{}

/// When the immutable fallback came from calibrated::install, its
/// previously declared public histogram gives the exact fallback count.
/// Accuracy of that histogram for a reached population is a separate premise.
pub proof fn from_histogram(p:&Proposal,histogram:Seq<u32>,rank:usize)
    requires p.ready(),p.policy().support().valid(),weighted::eligible(p.policy().support(),p.policy().cap(),p.policy().tickets()),
        rank<p.policy().support().eligible(p.policy().cap()),rank<histogram.len(),
        p.policy().tickets().len()==65536,
        weighted::occurrences(p.policy().tickets(),rank,65536)==crate::calibrated::slots(histogram,rank as nat),
    ensures ({
        let body=p.policy().support().lengths()[rank as int];
        &&& offers(p,body,65536)==if p.disclosed(){if body==0 {65536nat}else{0nat}}else{
            crate::calibrated::slots(histogram,rank as nat)
        }
    }),
{
    counts(p,rank);
    assert(65536nat/65536==1 && 65536nat%65536==0) by(compute);
}

}
