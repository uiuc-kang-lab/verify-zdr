use vstd::prelude::*;
use vstd::set_lib::{lemma_len_subset,lemma_len_union};
use crate::{application,composition::Transport,coverage::{self,Row},finite_oracle as dist,
    issuer::{Issuance,IssueEvent,Issuer,Operation,Return},mass,nitro_client::{Authority,Initiator},
    observer::{self,Nonce,keys,approved},offer,setup,tickets::{self,Candidate}};

verus! {

pub struct Attempt<T:Transport>{
    pub archive:Seq<Issuance>, pub row:Row, pub matched:Option<Candidate<T>>,
}
pub struct Path<T:Transport>{
    pub attempts:Seq<Attempt<T>>, pub anchor:Seq<IssueEvent>, pub tip:Seq<IssueEvent>,
}

pub open spec fn document(e:IssueEvent,slot:Option<usize>)->Option<Nonce>{
    match e.operation {
        Operation::Document(Some(d)) if 0<d.len() && d.len()<=offer::MAX_EVIDENCE
            && (slot is None || slot==Some(e.claim.context)) => Some(e.claim.challenge),
        _=>None,
    }
}

pub open spec fn window(anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>)->Seq<IssueEvent>{
    if coverage::prefix(anchor,tip) {tip.skip(anchor.len() as int)} else {Seq::empty()}
}

pub open spec fn aligned(x:Row,anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>)->bool{
    coverage::prefix(anchor,x.at_draw) && coverage::prefix(x.at_test,tip)
}

// None admits all authenticated issuer returns. A named slot admits only the
// current retained witness for that slot on the matched protected run.
pub open spec fn covered<I:Issuer,A:Authority,N:Initiator,T:Transport>(a:Attempt<T>,
    anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>,slot:Option<usize>)->bool{
    &&& coverage::admissible::<I,A,N>(a.archive,a.row)
    &&& aligned(a.row,anchor,tip)
    &&& match slot {
        None=>mass::online::<I,A,N>(a.archive,a.row)==1,
        Some(s)=>tickets::bucket::<I,A,N,T>(a.archive,a.row,a.matched) is Retained
            && a.matched.unwrap().run.cap().slot==s,
    }
}

proof fn trans(a:Seq<IssueEvent>,b:Seq<IssueEvent>,c:Seq<IssueEvent>)
    requires coverage::prefix(a,b),coverage::prefix(b,c), ensures coverage::prefix(a,c),
{assert(c.take(a.len() as int) =~= b.take(a.len() as int));}

pub proof fn event_at_cut<I:Issuer,A:Authority>(r:Return,x:Row,anchor:Seq<IssueEvent>,
    tip:Seq<IssueEvent>,slot:Option<usize>)
    requires coverage::bound::<I,A>(r,x.test),coverage::prefix(x.at_draw,r.before),
        coverage::prefix(r.after,x.at_test),aligned(x,anchor,tip),
        slot is None || slot==Some(r.issue.offered.claim.context),
    ensures ({
        let events=window(anchor,tip);let pos=r.before.len()+1-anchor.len();
        &&& 0<=pos<events.len()
        &&& document(events[pos],slot)==Some(x.test.nonce)
    }),
{
    let o=r.issue.offered;let i=r.before.len() as int+1;
    assert(r.observed::<I,A>());
    assert(o.claim.challenge =~= x.test.nonce);
    assert(r.after[i]==(IssueEvent{claim:o.claim,operation:Operation::Document(Some(o.bytes@.skip(176)))}));
    trans(r.after,x.at_test,tip);trans(anchor,x.at_draw,r.before);
    assert(tip[i]==r.after[i]);
    assert(coverage::prefix(r.before,r.after)) by {assert(r.after.take(r.before.len() as int) =~= r.before);}
    trans(anchor,r.before,r.after);trans(anchor,r.after,tip);
}

proof fn attributed<I:Issuer,A:Authority,N:Initiator,T:Transport>(a:Attempt<T>,
    anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>,slot:Option<usize>)
    requires covered::<I,A,N,T>(a,anchor,tip,slot),
    ensures keys(window(anchor,tip),|e:IssueEvent|document(e,slot)).contains(a.row.test.nonce),
{
    let x=a.row;
    let r=if slot is None {
        let j=coverage::bound_witness::<I,A,N>(a.archive,x);
        x.returned[j]
    } else {
        let m=a.matched.unwrap();
        tickets::ownership::<I,A,N,T>(a.archive,x,a.matched);
        let cap=m.run.cap();
        assert(application::assigned::<I,A,T>(application::Source::LocalRetained,m.earlier,x,m.run));
        assert(x.returned.last()==cap.ret.unwrap());
        assert(coverage::prefix(x.at_draw,x.returned.last().before));
        assert(coverage::prefix(x.returned.last().after,x.at_test));
        cap.ret.unwrap()
    };
    event_at_cut::<I,A>(r,x,anchor,tip,slot);
    observer::marked(window(anchor,tip),|e:IssueEvent|document(e,slot),r.before.len()+1-anchor.len());
}

pub open spec fn residual<I:Issuer,A:Authority,N:Initiator,T:Transport>(a:Attempt<T>,
    anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>,slot:Option<usize>)->Option<Nonce>{
    if covered::<I,A,N,T>(a,anchor,tip,slot) {None} else {approved(a.row.test)}
}

pub open spec fn words<T:Transport>(xs:Seq<Attempt<T>>)->Seq<setup::Trial>{
    xs.map(|_,a:Attempt<T>|a.row.test)
}

pub proof fn path_cover<I:Issuer,A:Authority,N:Initiator,T:Transport>(xs:Seq<Attempt<T>>,
    anchor:Seq<IssueEvent>,tip:Seq<IssueEvent>,slot:Option<usize>)
    ensures keys(words(xs),|t:setup::Trial|approved(t)).subset_of(
        keys(window(anchor,tip),|e:IssueEvent|document(e,slot)).union(
        keys(xs,|a:Attempt<T>|residual::<I,A,N,T>(a,anchor,tip,slot)))),
    decreases xs.len(),
{
    if xs.len()>0 {
        let a=xs.last();let prev=xs.drop_last();
        path_cover::<I,A,N,T>(prev,anchor,tip,slot);
        assert(words(xs).drop_last() =~= words(prev));
        assert(words(xs).last()==a.row.test);
        if covered::<I,A,N,T>(a,anchor,tip,slot) {attributed::<I,A,N,T>(a,anchor,tip,slot);}
    }
}

pub open spec fn hit(xs:Seq<setup::Trial>,k:nat)->nat {
    if keys(xs,|t:setup::Trial|approved(t)).len()>k {1} else {0}
}
pub open spec fn spill<I:Issuer,A:Authority,N:Initiator,T:Transport>(p:Path<T>,
    slot:Option<usize>,q:nat,s:nat)->nat{
    let docs=keys(window(p.anchor,p.tip),|e:IssueEvent|document(e,slot));
    let spare=keys(p.attempts,|a:Attempt<T>|residual::<I,A,N,T>(a,p.anchor,p.tip,slot));
    if docs.len()>q || spare.len()>s {1} else {0}
}

pub proof fn run_bound<I:Issuer,A:Authority,N:Initiator,T:Transport>(p:Path<T>,slot:Option<usize>,q:nat,s:nat)
    ensures hit(words(p.attempts),q+s)<=spill::<I,A,N,T>(p,slot,q,s),
{
    let docs=keys(window(p.anchor,p.tip),|e:IssueEvent|document(e,slot));
    let spare=keys(p.attempts,|a:Attempt<T>|residual::<I,A,N,T>(a,p.anchor,p.tip,slot));
    path_cover::<I,A,N,T>(p.attempts,p.anchor,p.tip,slot);
    lemma_len_subset(keys(words(p.attempts),|t:setup::Trial|approved(t)),docs.union(spare));lemma_len_union(docs,spare);
}

proof fn weighted<I:Issuer,A:Authority,N:Initiator,T:Transport>(xs:dist::Law<Path<T>>,
    slot:Option<usize>,q:nat,s:nat)
    ensures dist::expectation(xs,|p:Path<T>|hit(words(p.attempts),q+s))
        <=dist::expectation(xs,|p:Path<T>|spill::<I,A,N,T>(p,slot,q,s)),
    decreases xs.len(),
{
    let f=|p:Path<T>|hit(words(p.attempts),q+s);
    let g=|p:Path<T>|spill::<I,A,N,T>(p,slot,q,s);
    if xs.len()>0 {
        let prev=xs.drop_last();let (p,w)=xs.last();
        weighted::<I,A,N,T>(prev,slot,q,s);
        run_bound::<I,A,N,T>(p,slot,q,s);
        assert(w*f(p)<=w*g(p)) by(nonlinear_arith) requires f(p)<=g(p), w>=0nat;
        assert(dist::expectation(xs,f)==dist::expectation(prev,f)+w*f(p));
        assert(dist::expectation(xs,g)==dist::expectation(prev,g)+w*g(p));
    }
}

pub open spec fn excess(x:nat,y:nat)->nat{if x>y {(x-y) as nat} else {0}}
pub proof fn public_threshold_gap<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    source:dist::Law<Seq<setup::Trial>>, ideal:dist::Law<Path<T>>,slot:Option<usize>,q:nat,s:nat)
    requires dist::weight(source)>0,dist::weight(ideal)>0, q+s<=usize::MAX,
    ensures ({
        let r=dist::weight(source);let i=dist::weight(ideal);
        let a=dist::expectation(source,|ts:Seq<setup::Trial>|hit(ts,q+s));
        let b=dist::expectation(ideal,|p:Path<T>|hit(words(p.attempts),q+s));
        let c=dist::expectation(ideal,|p:Path<T>|spill::<I,A,N,T>(p,slot,q,s));
        &&& b<=c
        &&& excess(a*i,c*r)<=if a*i>=b*r {(a*i-b*r) as nat} else {(b*r-a*i) as nat}
    }),
{
    weighted::<I,A,N,T>(ideal,slot,q,s);
    let b=dist::expectation(ideal,|p:Path<T>|hit(words(p.attempts),q+s));
    let c=dist::expectation(ideal,|p:Path<T>|spill::<I,A,N,T>(p,slot,q,s));
    vstd::arithmetic::mul::lemma_mul_inequality(b as int,c as int,dist::weight(source) as int);
}
}
