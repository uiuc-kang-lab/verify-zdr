pub mod represented_setup {
use super::*;
use causal_coin_tree::{fair,Tape};
use device_prefix::{normalized,projects,Own};
use device_prefix::endpoints::{End,Prefix};
use multi_context as setup;
use packet_environment::PacketPort;
use packet_reduction::Seed;
use query_driver::Snapshot;
use reached_application::Side;
use retained_packet_driver::Start;
use sequential_driver::{Draw,Reached};
use setup_population::{self as pop,Plan};
use setup_population_application::{self as actual,Mark,Record};
use unconditioned_runtime::Gate;
use trial_sampling::copies;
use represented_rows as rows;
verus!{

pub struct Signature<V,G>{
    pub attempts:Seq<setup::PublicAttempt>,pub end:setup::End,pub history:Seq<V>,pub handoff:bool,
    pub residual:Option<(Snapshot,Seed<G>)>,
}
pub open spec fn signature<V,G>(attempts:Seq<setup::PublicAttempt>,end:setup::End,z:Start<Seq<V>,G>,
    gate:spec_fn(Seq<V>)->bool,strict:bool)->Signature<V,G>{
    Signature{attempts,end,history:z.0,handoff:gate(z.0),residual:if strict || gate(z.0){Some((z.1,z.2))}else{None}}
}
pub open spec fn acquired<V,G>(r:Record<V,G>,gate:spec_fn(Seq<V>)->bool,strict:bool)->Signature<V,G>{
    signature(r.history.attempts,r.history.end,r.start,gate,strict)
}
pub open spec fn measured<S,V,I,M,U,A,B,F,G>(e:End<S,V>,p:Prefix<S,V,I>,s:Side<S,V,M,U,A,B,F,G>,
    decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End,strict:bool)->Signature<V,G>{
    let a=Seq::new(e.1.len(),|i:int|decode(e.1.take(i),e.1[i]));
    signature(a,reason(e.1),s.start(e),p.handoff,strict)
}
impl<V,G> Signature<V,G>{
    pub open spec fn mark(self,k:nat)->Mark<V>{
        if k<self.attempts.len(){Mark::Attempt(self.attempts[k as int])}else{Mark::End(self.end,self.history,self.handoff)}
    }
    pub open spec fn prefix(self,depth:nat)->Seq<Mark<V>>{
        let n=if depth<=self.attempts.len(){depth}else{self.attempts.len()+1};
        Seq::new(n,|i:int|self.mark(i as nat))
    }
    pub open spec fn compatible(self,other:Self)->bool{self.history==other.history && self.residual==other.residual}
    pub open spec fn sized(self,rounds:nat)->bool{
        !self.handoff || (self.residual is Some && self.residual.unwrap().1.words.len()>=rounds)
    }
}
pub proof fn source_projections<S,V,I,M,U,A,B,F,G>(p:Prefix<S,V,I>,s:Side<S,V,M,U,A,B,F,G>,r:Record<V,G>,e:End<S,V>,
    decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End,strict:bool,k:nat)
    ensures acquired(r,p.handoff,strict).mark(k)==actual::acquired(r,k,p.handoff),
        measured(e,p,s,decode,reason,strict).mark(k)==actual::measured(e,k,decode,reason,p.handoff),
        acquired(r,p.handoff,strict).compatible(measured(e,p,s,decode,reason,strict))
            ==actual::compatible(r.start,s.start(e),p.handoff,strict),
{
    if k<e.1.len(){assert((Seq::new(e.1.len(),|i:int|decode(e.1.take(i),e.1[i])))[k as int]==decode(e.1.take(k as int),e.1[k as int]));}
}
pub open spec fn tally<S,V,I,M,U,A,B,F,G>(s:Side<S,V,M,U,A,B,F,G>,p:Prefix<S,V,I>,flip:bool,key:Signature<V,G>)->nat{
    let coins=fair(s.h.bits());let ev=s.event(p,flip);
    match key.residual{
        Some((d,g))=>expectation(coins,|t:Tape|ev(((key.history,d,g),t))),
        None=>if flip!=(s.stopped())(key.history){weight(coins)}else{0nat},
    }
}
pub proof fn factors<S,V,I,M,U,A,B,F,G>(s:Side<S,V,M,U,A,B,F,G>,p:Prefix<S,V,I>,flip:bool,
    attempts:Seq<setup::PublicAttempt>,end:setup::End,z:Start<Seq<V>,G>,strict:bool)
    ensures tally(s,p,flip,signature(attempts,end,z,p.handoff,strict))==
        expectation(fair(s.h.bits()),|t:Tape|s.event(p,flip)((z,t))),
{
    if !strict && !(p.handoff)(z.0){
        let f=|t:Tape|s.event(p,flip)((z,t));
        finite_oracle::constant(fair(s.h.bits()),f,if flip!=(s.stopped())(z.0){1nat}else{0nat});
    }
}
pub proof fn bounded<S,V,I,M,U,A,B,F,G>(s:Side<S,V,M,U,A,B,F,G>,p:Prefix<S,V,I>,flip:bool,key:Signature<V,G>)
    ensures tally(s,p,flip,key)<=weight(fair(s.h.bits())),
{
    if let Some((d,g))=key.residual{
        let coins=fair(s.h.bits());let ev=s.event(p,flip);let f=|t:Tape|ev(((key.history,d,g),t));
        pop::mass_value(coins,f,1);pop::interpretation(coins,f);
    }
}
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Witness<V,P:PacketPort>{
    pub runs:Seq<Reached<V,P>>,pub left:Law<Signature<V,P::State>>,pub right:Law<Signature<V,P::State>>,
    pub plan:Plan<Signature<V,P::State>,Signature<V,P::State>,Mark<V>>,
    pub decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,pub reason:spec_fn(Seq<V>)->setup::End,pub strict:bool,pub scale:nat,
}
pub type Endpoint<V,G>=(Seq<V>,Option<(Snapshot,Seed<G>)>);
pub open spec fn endpoint<V,G>(key:Signature<V,G>)->Endpoint<V,G>{(key.history,key.residual)}
pub open spec fn decoded<V,G>(key:Endpoint<V,G>,gate:spec_fn(Seq<V>)->bool,
    decoder:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End)->Signature<V,G>{
    let h=key.0;
    Signature{attempts:Seq::new(h.len(),|i:int|decoder(h.take(i),h[i])),end:reason(h),history:h,handoff:gate(h),residual:key.1}
}
pub open spec fn represents<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>)->bool{
    let from_run=|r:Record<V,P::State>|acquired(r,p.handoff,w.strict);
    let from_device=|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict);
    &&& actual::captures::<V,F,P,R,D>(xs,w.runs)
    &&& rows::histogram(pushforward(actual::records(xs,w.runs),from_run),w.left)
    &&& rows::histogram(pushforward(p.actual(own),|e:End<S,V>|endpoint(from_device(e))),
                        pushforward(w.right,|k:Signature<V,P::State>|endpoint(k)))
    &&& forall|i:int|0<=i<w.right.len() && (#[trigger]w.right[i]).1>0 ==>
        w.right[i].0==decoded(endpoint(w.right[i].0),p.handoff,w.decode,w.reason)
}
pub proof fn right_law<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>)
    requires represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs),
    ensures rows::histogram(pushforward(p.actual(own),|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict)),w.right),
{
    let raw=p.actual(own);let src=|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict);
    let key=|e:End<S,V>|endpoint(src(e));let read=|a:Signature<V,P::State>|endpoint(a);
    let restore=|k:Endpoint<V,P::State>|decoded(k,p.handoff,w.decode,w.reason);
    assert forall|i:int|0<=i<raw.len() && (#[trigger]raw[i]).1>0 implies src(raw[i].0)==restore(key(raw[i].0)) by{
        let e=raw[i].0;assert(src(e).attempts =~= restore(key(e)).attempts);
    }
    rows::reconstruct(raw,w.right,key,src,read,restore);
}
pub proof fn joint_prefix<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,depth:nat,
    test:spec_fn(Seq<Mark<V>>,Seq<V>,Option<(Snapshot,Seed<P::State>)>)->nat)
    requires represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs),
    ensures ({
        let eval=|k:Signature<V,P::State>|test(k.prefix(depth),k.history,k.residual);
        let l=|r:Record<V,P::State>|eval(acquired(r,p.handoff,w.strict));
        let rr=|e:End<S,V>|eval(measured(e,p,s,w.decode,w.reason,w.strict));
        &&& expectation(w.left,eval)==expectation(actual::records(xs,w.runs),l)
        &&& expectation(w.right,eval)==expectation(p.actual(own),rr)
    }),
{
    right_law::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs);
    let f=|k:Signature<V,P::State>|test(k.prefix(depth),k.history,k.residual);
    let src=|r:Record<V,P::State>|acquired(r,p.handoff,w.strict);
    let dev=|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict);
    rows::projected(actual::records(xs,w.runs),src,w.left,f);rows::projected(p.actual(own),dev,w.right,f);
    assert((|r:Record<V,P::State>|f(acquired(r,p.handoff,w.strict))) =~= (|r:Record<V,P::State>|f(src(r))));
    assert((|e:End<S,V>|f(measured(e,p,s,w.decode,w.reason,w.strict))) =~= (|e:End<S,V>|f(dev(e))));
}
pub proof fn closed_example<V,G>(a:Seq<setup::PublicAttempt>,end:setup::End,h:Seq<V>,x:(Snapshot,Seed<G>),y:(Snapshot,Seed<G>),
    gate:spec_fn(Seq<V>)->bool)
    requires !gate(h),x!=y,
    ensures signature(a,end,(h,x.0,x.1),gate,false)==signature(a,end,(h,y.0,y.1),gate,false),
        signature(a,end,(h,x.0,x.1),gate,true)!=signature(a,end,(h,y.0,y.1),gate,true),
        ({
            let left=signature(a,end,(h,x.0,x.1),gate,false);let right=signature(a,end,(h,y.0,y.1),gate,false);
            rows::histogram(seq![(left,1nat),(right,2nat),(left,3nat),(right,0nat)],seq![(right,1nat),(left,4nat),(right,1nat)])
        }),
{
    let left=signature(a,end,(h,x.0,x.1),gate,false);let right=signature(a,end,(h,y.0,y.1),gate,false);
    rows::split_merge(left,right,right);
}
pub open spec fn linked<V,G>(c:Plan<Signature<V,G>,Signature<V,G>,Mark<V>>)->bool{
    &&& c.left==(|a:Signature<V,G>,k:nat|a.mark(k)) && c.right==(|b:Signature<V,G>,k:nat|b.mark(k))
    &&& c.halt==(|m:Mark<V>|m is End)
    &&& c.equal==(|a:Signature<V,G>,b:Signature<V,G>|a.compatible(b))
}
pub open spec fn word_check<V,P:PacketPort>(w:Witness<V,P>,n:nat)->bool{
    forall|i:int|0<=i<w.left.len() && (#[trigger]w.left[i]).1>0 ==> w.left[i].0.sized(n)
}
pub open spec fn sufficient<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,side:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,budget:nat)->bool{
    let x=copies(w.left,w.scale);let y=copies(w.right,w.scale);let n=1+D::limit() as nat;let h=Seq::empty();
    &&& w.scale>0 && represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,side,xs) && linked(w.plan) && w.plan.valid(h,n,x,y)
    &&& (w.plan.loss(h,n,x,y,true)+w.plan.loss(h,n,x,y,false))*weight(fair(side.h.bits()))<=w.scale*budget
}
// The logged row and the original draw share the same start, with no reindexing
// assumption on either compressed representation.
proof fn log_push<X,V,P:PacketPort>(xs:Law<X>,runs:Seq<Reached<V,P>>,proj:spec_fn(X)->Start<Seq<V>,P::State>,f:spec_fn(Start<Seq<V>,P::State>)->nat)
    requires runs.len()==xs.len(),forall|i:int|0<=i<xs.len() ==> (#[trigger]runs[i]).row().start==proj(xs[i].0),
    ensures expectation(actual::records(xs,runs),|r:Record<V,P::State>|f(r.start))==expectation(xs,|x:X|f(proj(x))),
        weight(actual::records(xs,runs))==weight(xs),
{
    let z=actual::records(xs,runs);let a=|r:Record<V,P::State>|f(r.start);let b=|x:X|f(proj(x));
    pop::interpretation(z,a);pop::interpretation(xs,b);
    pop::ext(xs.len(),|i:int|z[i].1*a(z[i].0),|i:int|xs[i].1*b(xs[i].0));
    pop::ext(xs.len(),|i:int|z[i].1,|i:int|xs[i].1);
}
pub proof fn capacity<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,side:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>)
    requires represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,side,xs),word_check(w,side.h.rounds),
    ensures forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && (p.handoff)(D::project(xs[i].0).start.0) ==>
        D::project(xs[i].0).start.2.words.len()>=side.h.rounds,
{
    let rs=actual::records(xs,w.runs);let proj=|t:D::Entropy|D::project(t).start;let key=|r:Record<V,P::State>|acquired(r,p.handoff,w.strict);
    let fail=|k:Signature<V,P::State>|if k.sized(side.h.rounds){0nat}else{1nat};
    let bad=|z:Start<Seq<V>,P::State>|if (p.handoff)(z.0) && z.2.words.len()<side.h.rounds{1nat}else{0nat};
    rows::empty_event(w.left,fail);rows::projected(rs,key,w.left,fail);
    assert forall|r:Record<V,P::State>|#[trigger]fail(key(r))==bad(r.start) by{}
    finite_oracle::agree(rs,|r:Record<V,P::State>|fail(key(r)),|r:Record<V,P::State>|bad(r.start));
    log_push(xs,w.runs,proj,bad);rows::empty_event(xs,|t:D::Entropy|bad(proj(t)));
}
pub proof fn observed<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,flip:bool)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),s.tied(),represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs),
    ensures ({
        let f=|k:Signature<V,P::State>|tally(s,p,flip,k);let q=weight(fair(s.h.bits()));
        let proj=|t:D::Entropy|D::project(t).start;
        &&& expectation(w.left,f)==s.votes(p,xs,proj,flip)
        &&& expectation(w.right,f)==if flip{(p.total()*q-s.full(p,own)) as nat}else{s.full(p,own)}
        &&& weight(w.left)==weight(xs) && weight(w.right)==p.total()
    }),
{
    right_law::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs);
    let rs=actual::records(xs,w.runs);let ys=p.actual(own);let coins=fair(s.h.bits());
    let src=|r:Record<V,P::State>|acquired(r,p.handoff,w.strict);
    let dev=|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict);
    let f=|k:Signature<V,P::State>|tally(s,p,flip,k);
    let at=|z:Start<Seq<V>,P::State>|expectation(coins,|t:Tape|s.event(p,flip)((z,t)));
    let proj=|t:D::Entropy|D::project(t).start;let other=|e:End<S,V>|s.start(e);
    rows::projected(rs,src,w.left,f);rows::projected(ys,dev,w.right,f);
    assert forall|r:Record<V,P::State>|#[trigger]f(src(r))==at(r.start) by{factors(s,p,flip,r.history.attempts,r.history.end,r.start,w.strict);}
    assert forall|e:End<S,V>|#[trigger]f(dev(e))==at(other(e)) by{
        factors(s,p,flip,dev(e).attempts,(w.reason)(e.1),s.start(e),w.strict);
    }
    finite_oracle::agree(rs,|r:Record<V,P::State>|f(src(r)),|r:Record<V,P::State>|at(r.start));
    finite_oracle::agree(ys,|e:End<S,V>|f(dev(e)),|e:End<S,V>|at(other(e)));
    log_push(xs,w.runs,proj,at);
    assert((|x:D::Entropy|at(proj(x))) =~= (|x:D::Entropy|expectation(coins,|t:Tape|s.event(p,flip)((proj(x),t)))));
    assert((|e:End<S,V>|at(other(e))) =~= (|e:End<S,V>|expectation(coins,|t:Tape|s.event(p,flip)((other(e),t)))));
    s.tally(p,own,arm,ys,other);p.actual_weight(own,arm);
    assert(expectation(w.right,f)==s.votes(p,ys,other,flip));
}
proof fn scaled_weight<X>(xs:Law<X>,scale:nat) ensures weight(copies(xs,scale))==scale*weight(xs){
    let u=|_:X|1nat;pop::rescale(xs,scale,u);finite_oracle::constant(xs,u,1);finite_oracle::constant(copies(xs,scale),u,1);
}
pub proof fn compare<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,budget:nat,flip:bool)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),s.tied(),sufficient::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs,budget),
    ensures ({
        let q=weight(fair(s.h.bits()));let a=s.votes(p,xs,|t:D::Entropy|D::project(t).start,flip);
        let b=if flip{(p.total()*q-s.full(p,own)) as nat}else{s.full(p,own)};
        &&& a<=b+budget && b<=a+budget && weight(xs)==p.total()
    }),
{
    observed::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,arm,s,xs,flip);
    let n=1+D::limit() as nat;let h=Seq::empty();let q=weight(fair(s.h.bits()));
    let f=|k:Signature<V,P::State>|tally(s,p,flip,k);let x=copies(w.left,w.scale);let y=copies(w.right,w.scale);
    assert forall|k:Signature<V,P::State>|#[trigger]f(k)<=q by{bounded(s,p,flip,k);}
    assert forall|a:Signature<V,P::State>,b:Signature<V,P::State>|#[trigger](w.plan.equal)(a,b) implies f(a)==f(b) by{}
    pop::bracket(w.plan,n,x,y,f,f,q);pop::rescale(w.left,w.scale,f);pop::rescale(w.right,w.scale,f);
    let a=expectation(w.left,f);let b=expectation(w.right,f);
    let delta=(w.plan.loss(h,n,x,y,true)+w.plan.loss(h,n,x,y,false))*q;
    assert(a<=b+budget && b<=a+budget) by(nonlinear_arith) requires w.scale>0,w.scale*a<=w.scale*b+delta,w.scale*b<=w.scale*a+delta,delta<=w.scale*budget;
    scaled_weight(w.left,w.scale);scaled_weight(w.right,w.scale);
    assert(weight(w.left)==weight(w.right)) by(nonlinear_arith) requires w.scale>0,w.scale*weight(w.left)==w.scale*weight(w.right);
}
pub proof fn transfer_arm<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,budget:nat)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),s.tied(),sufficient::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs,budget),
    ensures ({
        let proj=|t:D::Entropy|D::project(t).start;let f=s.full(p,own);let v=s.votes(p,xs,proj,false);
        &&& v<=f+budget && f<=v+budget && v+s.votes(p,xs,proj,true)==p.total()*weight(fair(s.h.bits()))
    }),
{
    compare::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,arm,s,xs,budget,false);
    let proj=|t:D::Entropy|D::project(t).start;let coins=fair(s.h.bits());let q=weight(coins);
    let ev=s.event(p,false);let rev=s.event(p,true);
    let fwd=|t:D::Entropy|expectation(coins,|r:Tape|ev((proj(t),r)));
    let back=|t:D::Entropy|expectation(coins,|r:Tape|rev((proj(t),r)));
    assert forall|t:D::Entropy|#[trigger]fwd(t)+back(t)==q by{
        let a=|r:Tape|ev((proj(t),r));let b=|r:Tape|rev((proj(t),r));
        device_prefix::endpoints::add(coins,a,b);finite_oracle::constant(coins,|r:Tape|a(r)+b(r),1);
    }
    device_prefix::endpoints::add(xs,fwd,back);finite_oracle::constant(xs,|t:D::Entropy|fwd(t)+back(t),q);
}
pub proof fn exact<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>)
    requires w.strict,w.scale>0,represents::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs),linked(w.plan),
        ({let x=copies(w.left,w.scale);let y=copies(w.right,w.scale);let h=Seq::empty();let n=1+D::limit() as nat;
            w.plan.valid(h,n,x,y) && w.plan.loss(h,n,x,y,true)+w.plan.loss(h,n,x,y,false)==0}),
    ensures s.aligned(p,own,xs,|x:D::Entropy|D::project(x).start),
{
    right_law::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,s,xs);
    let rs=actual::records(xs,w.runs);let ys=p.actual(own);let proj=|t:D::Entropy|D::project(t).start;let other=|e:End<S,V>|s.start(e);
    let src=|r:Record<V,P::State>|acquired(r,p.handoff,w.strict);let dev=|e:End<S,V>|measured(e,p,s,w.decode,w.reason,w.strict);
    assert forall|f:spec_fn(Start<Seq<V>,P::State>)->nat|#[trigger]expectation(pushforward(xs,proj),f)==expectation(pushforward(ys,other),f) by{
        let g=|k:Signature<V,P::State>|match k.residual{Some((d,r))=>f((k.history,d,r)),None=>0nat};
        let x=copies(w.left,w.scale);let y=copies(w.right,w.scale);let n=1+D::limit() as nat;
        assert forall|a:Signature<V,P::State>,b:Signature<V,P::State>|#[trigger](w.plan.equal)(a,b) implies g(a)==g(b) by{}
        pop::exact(w.plan,n,x,y,g,g);pop::rescale(w.left,w.scale,g);pop::rescale(w.right,w.scale,g);
        assert(expectation(w.left,g)==expectation(w.right,g)) by(nonlinear_arith) requires
            w.scale>0,w.scale*expectation(w.left,g)==w.scale*expectation(w.right,g);
        rows::projected(rs,src,w.left,g);rows::projected(ys,dev,w.right,g);
        finite_oracle::agree(rs,|r:Record<V,P::State>|g(src(r)),|r:Record<V,P::State>|f(r.start));
        finite_oracle::agree(ys,|e:End<S,V>|g(dev(e)),|e:End<S,V>|f(other(e)));
        log_push(xs,w.runs,proj,f);weighted_push(xs,proj,f);weighted_push(ys,other,f);
    }
}
}
}
