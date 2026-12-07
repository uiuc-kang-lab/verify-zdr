// Public attempts from the actual sequential driver, including its terminal decision.
pub mod setup_population_application {
use super::*;
use causal_coin_tree::{fair,Tape};
use device_prefix::{normalized,projects,Own};
use device_prefix::endpoints::{End,Prefix};
use multi_context as setup;
use packet_environment::PacketPort;
use reached_application::Side;
use retained_packet_driver::Start;
use sequential_driver::{self as sequence,Draw,PublicHistory,Reached};
use setup_population::{self as pop,Plan};
use unconditioned_runtime::Gate;
use trial_sampling::copies;

verus! {
pub enum Mark<V>{Attempt(setup::PublicAttempt),End(setup::End,Seq<V>,bool)}
pub struct Record<V,G>{pub history:PublicHistory,pub start:Start<Seq<V>,G>}

pub open spec fn weighted_tickets<X>(xs:Seq<X>,ws:Seq<nat>)->Law<X>{Seq::new(xs.len(),|i:int|(xs[i],ws[i]))}

// Replay every ticket once with its real Draw. Keeping its whole reached object
// avoids postulating a logging function of entropy for under-specified adapters.
pub fn collect<V,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(tickets:&[D::Entropy])->(out:Vec<Reached<V,P>>)
    ensures out.len()==tickets.len(),
        forall|ws:Seq<nat>|ws.len()==tickets.len() ==> #[trigger]captures::<V,F,P,R,D>(weighted_tickets(tickets@,ws),out@),
        forall|i:int|0<=i<tickets.len() ==> (#[trigger]out@[i]).row()==D::project(tickets@[i]) &&
            out@[i].follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),R::config().e,R::config().c) &&
            setup::sourced::<D::Authority>(out@[i].record().attempts@),
{
    let mut out:Vec<Reached<V,P>>=Vec::new();let mut i=0;
    while i<tickets.len() invariant i<=tickets.len(),out.len()==i,
        forall|j:int|0<=j<i ==> (#[trigger]out@[j]).row()==D::project(tickets@[j]) &&
            out@[j].follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),R::config().e,R::config().c) &&
            setup::sourced::<D::Authority>(out@[j].record().attempts@),
        decreases tickets.len()-i,
    {let reached=D::draw(&tickets[i]);out.push(reached);i+=1;}
    proof{
        assert forall|ws:Seq<nat>|ws.len()==tickets.len() implies #[trigger]captures::<V,F,P,R,D>(weighted_tickets(tickets@,ws),out@) by{
            let xs=weighted_tickets(tickets@,ws);
            assert forall|j:int|0<=j<xs.len() implies (#[trigger]out@[j]).row()==D::project(xs[j].0) &&
                out@[j].follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),R::config().e,R::config().c) &&
                setup::sourced::<D::Authority>(out@[j].record().attempts@) by{assert(xs[j].0==tickets@[j]);}
        }
    }
    out
}
pub open spec fn records<X,V,P:PacketPort>(xs:Law<X>,runs:Seq<Reached<V,P>>)->Law<Record<V,P::State>>{
    Seq::new(xs.len(),|i:int|{
        let r=runs[i];(Record{history:sequence::visible(&r.record()),start:r.row().start},xs[i].1)
    })
}
pub open spec fn captures<V,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(xs:Law<D::Entropy>,runs:Seq<Reached<V,P>>)->bool{
    &&& runs.len()==xs.len()
    &&& forall|i:int|0<=i<xs.len() ==> (#[trigger]runs[i]).row()==D::project(xs[i].0) &&
        runs[i].follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),R::config().e,R::config().c) &&
        setup::sourced::<D::Authority>(runs[i].record().attempts@)
}
pub open spec fn acquired<V,G>(r:Record<V,G>,k:nat,gate:spec_fn(Seq<V>)->bool)->Mark<V>{
    if k<r.history.attempts.len(){Mark::Attempt(r.history.attempts[k as int])}
    else{Mark::End(r.history.end,r.start.0,gate(r.start.0))}
}
// One observed V denotes one completed attempt. Decoding a step can read only
// that event and its preceding public history, never later events or protected S.
pub open spec fn measured<S,V>(e:End<S,V>,k:nat,decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,
    reason:spec_fn(Seq<V>)->setup::End,gate:spec_fn(Seq<V>)->bool)->Mark<V>{
    if k<e.1.len(){Mark::Attempt(decode(e.1.take(k as int),e.1[k as int]))}
    else{Mark::End(reason(e.1),e.1,gate(e.1))}
}
pub open spec fn compatible<V,G>(a:Start<Seq<V>,G>,b:Start<Seq<V>,G>,gate:spec_fn(Seq<V>)->bool,strict:bool)->bool{
    a.0==b.0 && (strict || gate(a.0) ==> a==b)
}
pub open spec fn linked<S,V,I,M,U,A,B,F,G>(
    c:Plan<Record<V,G>,End<S,V>,Mark<V>>,p:Prefix<S,V,I>,side:Side<S,V,M,U,A,B,F,G>,
    decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End,strict:bool)->bool{
    &&& c.left==(|r:Record<V,G>,k:nat|acquired(r,k,p.handoff))
    &&& c.right==(|e:End<S,V>,k:nat|measured(e,k,decode,reason,p.handoff))
    &&& c.halt==(|m:Mark<V>|m is End)
    &&& c.equal==(|r:Record<V,G>,e:End<S,V>|compatible(r.start,side.start(e),p.handoff,strict))
}
proof fn projected<X,V,P:PacketPort>(xs:Law<X>,runs:Seq<Reached<V,P>>,proj:spec_fn(X)->Start<Seq<V>,P::State>,f:spec_fn(Start<Seq<V>,P::State>)->nat)
    requires runs.len()==xs.len(),forall|i:int|0<=i<xs.len() ==> (#[trigger]runs[i]).row().start==proj(xs[i].0),
    ensures expectation(records(xs,runs),|r:Record<V,P::State>|f(r.start))==expectation(xs,|v:X|f(proj(v))),
{
    let rows=records(xs,runs);let a=|r:Record<V,P::State>|f(r.start);let b=|v:X|f(proj(v));
    pop::interpretation(rows,a);pop::interpretation(xs,b);
    pop::ext(xs.len(),|i:int|rows[i].1*a(rows[i].0),|i:int|xs[i].1*b(xs[i].0));
}
pub proof fn equal_law<S,V,I,M,U,A,B,F,G,P:PacketPort<State=G>,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    scale:nat,p:Prefix<S,V,I>,own:Own<S,I,V>,side:Side<S,V,M,U,A,B,F,G>,xs:Law<D::Entropy>,runs:Seq<Reached<V,P>>,
    c:Plan<Record<V,G>,End<S,V>,Mark<V>>,decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End)
    requires scale>0,captures::<V,F,P,R,D>(xs,runs),linked(c,p,side,decode,reason,true),
        c.valid(Seq::empty(),1+D::limit() as nat,copies(records(xs,runs),scale),copies(p.actual(own),scale)),
        c.loss(Seq::empty(),1+D::limit() as nat,copies(records(xs,runs),scale),copies(p.actual(own),scale),true)+
        c.loss(Seq::empty(),1+D::limit() as nat,copies(records(xs,runs),scale),copies(p.actual(own),scale),false)==0,
    ensures side.aligned(p,own,xs,|x:D::Entropy|D::project(x).start),
{
    let x=records(xs,runs);let y=p.actual(own);let proj=|t:D::Entropy|D::project(t).start;let other=|e:End<S,V>|side.start(e);
    assert forall|f:spec_fn(Start<Seq<V>,G>)->nat|#[trigger]expectation(pushforward(xs,proj),f)==expectation(pushforward(y,other),f) by{
        let a=|u:Record<V,G>|f(u.start);let b=|e:End<S,V>|f(other(e));
        pop::exact(c,1+D::limit() as nat,copies(x,scale),copies(y,scale),a,b);
        pop::rescale(x,scale,a);pop::rescale(y,scale,b);
        assert(expectation(x,a)==expectation(y,b)) by(nonlinear_arith) requires scale>0, scale*expectation(x,a)==scale*expectation(y,b);
        projected(xs,runs,proj,f);weighted_push(xs,proj,f);weighted_push(y,other,f);
    }
}
pub proof fn votes<S,V,I,M,U,A,B,F,G,P:PacketPort<State=G>,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    scale:nat,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,side:Side<S,V,M,U,A,B,F,G>,xs:Law<D::Entropy>,runs:Seq<Reached<V,P>>,
    c:Plan<Record<V,G>,End<S,V>,Mark<V>>,decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,reason:spec_fn(Seq<V>)->setup::End,flip:bool)
    requires scale>0,normalized(p.kernel,p.width),projects(p.kernel,own,arm),side.tied(),
        captures::<V,F,P,R,D>(xs,runs),linked(c,p,side,decode,reason,false),
        c.valid(Seq::empty(),1+D::limit() as nat,copies(records(xs,runs),scale),copies(p.actual(own),scale)),
    ensures ({
        let n=1+D::limit() as nat;let x=records(xs,runs);let y=p.actual(own);let q=weight(fair(side.h.bits()));
        let delta=(c.loss(Seq::empty(),n,copies(x,scale),copies(y,scale),true)+c.loss(Seq::empty(),n,copies(x,scale),copies(y,scale),false))*q;
        let vote=side.votes(p,xs,|t:D::Entropy|D::project(t).start,flip);let full=side.full(p,own);
        let target=if flip{(p.total()*q-full) as nat}else{full};
        &&& scale*target<=scale*vote+delta && scale*vote<=scale*target+delta
    }),
{
    let x=records(xs,runs);let y=p.actual(own);let coins=fair(side.h.bits());let q=weight(coins);
    let event=side.event(p,flip);let proj=|t:D::Entropy|D::project(t).start;let other=|e:End<S,V>|side.start(e);
    let f=|s:Start<Seq<V>,G>|expectation(coins,|t:Tape|event((s,t)));
    assert forall|s:Start<Seq<V>,G>|#[trigger]f(s)<=q by{
        let g=|t:Tape|event((s,t));pop::mass_value(coins,g,1);pop::interpretation(coins,g);
    }
    let a=|r:Record<V,G>|f(r.start);let b=|e:End<S,V>|f(other(e));
    assert forall|r:Record<V,G>,e:End<S,V>|#[trigger](c.equal)(r,e) implies a(r)==b(e) by{
        let s=r.start;let z=other(e);
        assert forall|t:Tape|#[trigger]event((s,t))==event((z,t)) by{}
        finite_oracle::agree(coins,|t:Tape|event((s,t)),|t:Tape|event((z,t)));
    }
    pop::bracket(c,1+D::limit() as nat,copies(x,scale),copies(y,scale),a,b,q);pop::rescale(x,scale,a);pop::rescale(y,scale,b);projected(xs,runs,proj,f);
    side.tally(p,own,arm,y,other);
    let fc=|v:D::Entropy|f(proj(v));assert(fc =~= (|v:D::Entropy|expectation(coins,|t:Tape|event((proj(v),t)))));
    assert(b =~= (|e:End<S,V>|expectation(coins,|t:Tape|event((other(e),t)))));
    assert(side.votes(p,xs,proj,flip)==expectation(x,a));
    assert(side.votes(p,y,other,flip)==expectation(y,b));
    assert(expectation(y,b)==if flip{(p.total()*q-side.full(p,own)) as nat}else{side.full(p,own)});
    let ax=copies(x,scale);let byy=copies(y,scale);let n=1+D::limit() as nat;
    let delta=(c.loss(Seq::empty(),n,ax,byy,true)+c.loss(Seq::empty(),n,ax,byy,false))*q;
    assert(scale*expectation(x,a)<=scale*expectation(y,b)+delta && scale*expectation(y,b)<=scale*expectation(x,a)+delta);

}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Witness<S,V,P:PacketPort>{
    pub runs:Seq<Reached<V,P>>,pub plan:Plan<Record<V,P::State>,End<S,V>,Mark<V>>,
    pub decode:spec_fn(Seq<V>,V)->setup::PublicAttempt,pub reason:spec_fn(Seq<V>)->setup::End,pub scale:nat,
}
pub open spec fn sufficient<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<S,V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,side:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,budget:nat)->bool{
    let x=copies(records(xs,w.runs),w.scale);let y=copies(p.actual(own),w.scale);
    let n=1+D::limit() as nat;let h=Seq::empty();let q=weight(fair(side.h.bits()));
    &&& w.scale>0 && captures::<V,F,P,R,D>(xs,w.runs) && linked(w.plan,p,side,w.decode,w.reason,false)
    &&& w.plan.valid(h,n,x,y)
    &&& (w.plan.loss(h,n,x,y,true)+w.plan.loss(h,n,x,y,false))*q<=w.scale*budget
}
pub proof fn transfer_arm<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,D:Draw<V,F,P,R>>(
    w:Witness<S,V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,side:Side<S,V,M,U,A,B,F,P::State>,xs:Law<D::Entropy>,budget:nat)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),side.tied(),sufficient::<S,V,I,M,U,A,B,F,P,R,D>(w,p,own,side,xs,budget),
    ensures ({
        let proj=|t:D::Entropy|D::project(t).start;let f=side.full(p,own);let v=side.votes(p,xs,proj,false);
        &&& v<=f+budget && f<=v+budget
        &&& v+side.votes(p,xs,proj,true)==p.total()*weight(fair(side.h.bits()))
    }),
{
    votes::<S,V,I,M,U,A,B,F,P::State,P,R,D>(w.scale,p,own,arm,side,xs,w.runs,w.plan,w.decode,w.reason,false);
    let proj=|t:D::Entropy|D::project(t).start;let f=side.full(p,own);let v=side.votes(p,xs,proj,false);
    let x=records(xs,w.runs);let y=p.actual(own);let n=1+D::limit() as nat;let h=Seq::empty();
    let a=copies(x,w.scale);let b=copies(y,w.scale);let coins=fair(side.h.bits());let q=weight(coins);
    let delta=(w.plan.loss(h,n,a,b,true)+w.plan.loss(h,n,a,b,false))*q;
    assert(v<=f+budget && f<=v+budget) by(nonlinear_arith) requires w.scale>0,w.scale*v<=w.scale*f+delta,w.scale*f<=w.scale*v+delta,delta<=w.scale*budget;
    let u=|_:Start<Seq<V>,P::State>|1nat;let ux=|z:Record<V,P::State>|u(z.start);let uy=|_:End<S,V>|1nat;
    projected(xs,w.runs,proj,u);
    finite_oracle::constant(xs,|t:D::Entropy|u(proj(t)),1);finite_oracle::constant(x,ux,1);
    pop::rescale(x,w.scale,ux);pop::rescale(y,w.scale,uy);
    pop::interpretation(a,ux);pop::interpretation(b,uy);
    finite_oracle::constant(a,ux,1);finite_oracle::constant(b,uy,1);finite_oracle::constant(y,uy,1);
    assert(weight(x)==weight(y)) by(nonlinear_arith) requires w.scale>0,w.scale*weight(x)==w.scale*weight(y);
    p.actual_weight(own,arm);
    let ev=side.event(p,false);let rev=side.event(p,true);
    let fwd=|t:D::Entropy|expectation(coins,|r:Tape|ev((proj(t),r)));
    let back=|t:D::Entropy|expectation(coins,|r:Tape|rev((proj(t),r)));
    assert forall|t:D::Entropy|#[trigger]fwd(t)+back(t)==q by{
        let l=|r:Tape|ev((proj(t),r));let rr=|r:Tape|rev((proj(t),r));
        device_prefix::endpoints::add(coins,l,rr);finite_oracle::constant(coins,|r:Tape|l(r)+rr(r),1);
    }
    device_prefix::endpoints::add(xs,fwd,back);finite_oracle::constant(xs,|t:D::Entropy|fwd(t)+back(t),q);
}
}
}
