// The measured device laws and the sampled application use one addressed suffix test.
pub mod measured_application {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use device_prefix::{Own,projects,normalized};
use device_prefix::endpoints::{End,Prefix,add};
use joint_bound::Plan;
use header_round::Visible;
use trial_sampling::{Sampling,Strategies,Observer,Horizon,sample,tickets,trials,ticket_sum};
use confined_boundary::receipt_channel_hybrid::guess;
verus! {
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Viewer<V,P,U,A>{
    pub env:spec_fn(Seq<V>,History<P>)->Option<(U,Bytes)>,
    pub host:spec_fn(Seq<V>,HostHistory<P>,Bytes)->A,
    pub test:spec_fn(Seq<V>,History<P>)->bool,
}
impl<V,P,U,A> Viewer<V,P,U,A>{
    // The protected endpoint initializes the worlds. Observer callbacks receive only
    // the measured public history and their usual private/public suffix interfaces.
    pub open spec fn bind<S>(self)->Observer<End<S,V>,P,U,A>{
        |e:End<S,V>| Strategies{env:|h:History<P>|(self.env)(e.1,h),
            host:|h:HostHistory<P>,signal:Bytes|(self.host)(e.1,h,signal),test:|h:History<P>|(self.test)(e.1,h)}
    }
    // Two protected states in the same public-history fiber induce the same observer.
    pub proof fn same_history<S>(self,left:End<S,V>,right:End<S,V>)
        requires left.1==right.1, ensures self.bind()(left)==self.bind()(right),
    {
        let a=self.bind()(left);let b=self.bind()(right);
        assert(a.env =~= b.env);assert(a.host =~= b.host);assert(a.test =~= b.test);
    }
}
pub open spec fn suffix<S,V,R,C,P,U,A>(world:World<R,C,P,U,A>,s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon,e:End<S,V>)->nat {
    expectation(fair(h.bits()),|b:Tape|bit(world,sample(s,view.bind(),h,e,b)))
}
pub open spec fn closed<S,V,P,U,A>(view:Viewer<V,P,U,A>,e:End<S,V>,h:Horizon)->nat {
    if (view.test)(e.1,Seq::empty()){weight(fair(h.bits()))}else{0}
}
pub open spec fn payoff<S,V,I,R,C,P,U,A>(p:Prefix<S,V,I>,world:World<R,C,P,U,A>,s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon)->spec_fn(End<S,V>)->nat{
    |e:End<S,V>|if (p.handoff)(e.1){suffix(world,s,view,h,e)}else{closed(view,e,h)}
}
pub open spec fn closed_mass<S,V,I,P,U,A>(p:Prefix<S,V,I>,view:Viewer<V,P,U,A>,h:Horizon)->nat {
    expectation(p.leaves(),|e:End<S,V>|if (p.handoff)(e.1){0nat}else{closed(view,e,h)})
}
pub type Transcript<V,P>=(Seq<V>,History<P>);
pub open spec fn record<S,V,I,R,C,P,U,A>(p:Prefix<S,V,I>,world:World<R,C,P,U,A>,s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon,
    t:(End<S,V>,Tape))->Transcript<V,P> {
    let (e,bits)=t;let trial=sample(s,view.bind(),h,e,bits);
    (e.1,if (p.handoff)(e.1){run(world,trial.env,trial.host,trial.state,Seq::empty(),trial.tape)}else{Seq::empty()})
}
pub open spec fn experiment<S,V,I,R,C,P,U,A>(p:Prefix<S,V,I>,own:Own<S,I,V>,world:World<R,C,P,U,A>,
    s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon)->Law<Transcript<V,P>> {
    pushforward(tickets(p.actual(own),h.bits()),|t:(End<S,V>,Tape)|record(p,world,s,view,h,t))
}
pub open spec fn accept<V,P,U,A>(view:Viewer<V,P,U,A>,rows:Law<Transcript<V,P>>)->nat {
    expectation(rows,|t:Transcript<V,P>|if (view.test)(t.0,t.1){1nat}else{0})
}
pub proof fn observation<S,V,I,R,C,P,U,A>(p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,world:World<R,C,P,U,A>,
    s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),
    ensures ({let rows=experiment(p,own,world,s,view,h);
        &&& accept(view,rows)==p.pass(own,payoff(p,world,s,view,h)) && weight(rows)==p.total()*weight(fair(h.bits())) }),
{
    let ends=p.actual(own);let points=tickets(ends,h.bits());let rows=experiment(p,own,world,s,view,h);
    let make=|t:(End<S,V>,Tape)|record(p,world,s,view,h,t);
    let event=|t:Transcript<V,P>|if (view.test)(t.0,t.1){1nat}else{0};
    let moved=|t:(End<S,V>,Tape)|event(make(t));let inner=|e:End<S,V>|expectation(fair(h.bits()),|b:Tape|moved((e,b)));
    let leaf=payoff(p,world,s,view,h);
    assert forall|e:End<S,V>|#[trigger]inner(e)==leaf(e) by {
        if (p.handoff)(e.1){
            let y=|b:Tape|bit(world,sample(s,view.bind(),h,e,b));assert(y =~= (|b:Tape|moved((e,b))));
        }else{
            let c=if (view.test)(e.1,Seq::empty()){1nat}else{0};let y=|b:Tape|moved((e,b));
            assert forall|b:Tape|#[trigger]y(b)==c by {};finite_oracle::constant(fair(h.bits()),y,c);
        }
    }
    weighted_push(points,make,event);ticket_sum(ends,h.bits(),moved);finite_oracle::agree(ends,inner,leaf);p.actual_value(own,leaf);
    let one=|_:Transcript<V,P>|1nat;weighted_push(points,make,one);finite_oracle::constant(rows,one,1);
    finite_oracle::constant(points,|t:(End<S,V>,Tape)|one(make(t)),1);
    p.actual_weight(own,arm);trial_sampling::ticket_weight(ends,h.bits());
}

proof fn bounded<X>(rows:Law<X>,f:spec_fn(X)->nat,q:nat)
    requires forall|x:X|#[trigger]f(x)<=q, ensures expectation(rows,f)<=weight(rows)*q, decreases rows.len(),
{
    if rows.len()>0{let prior=rows.drop_last();let (x,m)=rows.last();bounded(prior,f,q);
        assert(m*f(x)<=m*q) by(nonlinear_arith) requires f(x)<=q;
        assert(weight(rows)*q==weight(prior)*q+m*q) by(nonlinear_arith) requires weight(rows)==weight(prior)+m;}
}
pub proof fn initial_tickets<S,V,R,C,P,U,A>(rows:Law<End<S,V>>,world:World<R,C,P,U,A>,s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon)
    ensures ({let a=shared_bit::accepts(world,trials(s,view.bind(),h,rows));
        &&& a==expectation(rows,|e:End<S,V>|suffix(world,s,view,h,e)) && a<=weight(rows)*weight(fair(h.bits())) }),
{
    let f=|t:Trial<R,C,P,U,A>|bit(world,t);let make=|v:(End<S,V>,Tape)|sample(s,view.bind(),h,v.0,v.1);
    let points=tickets(rows,h.bits());let g=|v:(End<S,V>,Tape)|f(make(v));
    let inner=|e:End<S,V>|expectation(fair(h.bits()),|b:Tape|g((e,b)));
    let leaf=|e:End<S,V>|suffix(world,s,view,h,e);
    assert forall|e:End<S,V>|#[trigger]inner(e)==leaf(e) && leaf(e)<=weight(fair(h.bits())) by {
        let event=|b:Tape|bit(world,sample(s,view.bind(),h,e,b));
        assert(event =~= (|b:Tape|g((e,b))));assert forall|b:Tape| #[trigger]event(b)<=1 by {};
        bounded(fair(h.bits()),event,1);
    }
    assert forall|e:End<S,V>|#[trigger]leaf(e)<=weight(fair(h.bits())) by {assert(inner(e)==leaf(e));}
    weighted_push(points,make,f);ticket_sum(rows,h.bits(),g);finite_oracle::agree(rows,inner,leaf);bounded(rows,leaf,weight(fair(h.bits())));
}

pub proof fn source<S,V,I,R,C,P,U,A>(p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,world:World<R,C,P,U,A>,
    s:Sampling<End<S,V>,R,C>,view:Viewer<V,P,U,A>,h:Horizon)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),
    ensures ({let q=weight(fair(h.bits()));let actual=p.pass(own,payoff(p,world,s,view,h));
        let kept=shared_bit::accepts(world,trials(s,view.bind(),h,p.setup()));let stop=closed_mass(p,view,h);
        &&& kept+stop<=actual && actual<=kept+stop+q*p.bad() && actual<=p.total()*q
        &&& weight(p.leaves())+p.bad()==p.total() && kept<=weight(p.setup())*q }),
{
    let q=weight(fair(h.bits()));let f=payoff(p,world,s,view,h);let leaf=|e:End<S,V>|suffix(world,s,view,h,e);
    let live=|e:End<S,V>|if (p.handoff)(e.1){leaf(e)}else{0nat};let stop=|e:End<S,V>|if (p.handoff)(e.1){0nat}else{closed(view,e,h)};
    assert forall|e:End<S,V>| #[trigger]f(e)<=q by {
        let event=|b:Tape|bit(world,sample(s,view.bind(),h,e,b));assert forall|b:Tape|#[trigger]event(b)<=1 by {};bounded(fair(h.bits()),event,1);
    }
    assert(f =~= (|e:End<S,V>|live(e)+stop(e)));
    p.mixture(own,arm,f,q);initial_tickets(p.setup(),world,s,view,h);p.routed(leaf);add(p.leaves(),live,stop);
}

pub proof fn complete<S,V,I,L,R,C,T,M,U,A,D,B,Q,G,K,O,F>(
    p:Prefix<S,V,I>,deployed:Own<S,I,V>,reference:Own<S,I,V>,view:Viewer<V,Visible<F>,U,A>,
    left:Plan<End<S,V>,L,(M,G),C,(D,K),F,U,A>,right:Plan<End<S,V>,R,(M,G),T,(D,K),F,U,A>,
    prepare:shared_bit::Prepare<M,U,A,D,B,Q>,finish:shared_bit::Finish<B,O,M,Visible<F>>,
    real_oracle:shared_bit::Oracle<G,Q,K,O>,dummy_oracle:shared_bit::Oracle<G,Q,K,O>,n:nat,eps:nat,
)
    requires normalized(p.kernel,p.width),projects(p.kernel,deployed,true),projects(p.kernel,reference,false),
        left.arm.width==right.arm.width,left.arm.observer==view.bind(),right.arm.observer==view.bind(),left.arm.game==right.arm.game,
        left.arm.right==shared_bit::driver(prepare,finish,real_oracle),right.arm.right==shared_bit::driver(prepare,finish,dummy_oracle),
        forall|k:nat| weight(p.setup())>0 && k<n ==> #[trigger]left.ready(p.setup(),k),
        forall|k:nat| weight(p.setup())>0 && k<n ==> #[trigger]right.ready(p.setup(),k),
        weight(p.setup())>0 ==> ({let a=left.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
            let common=trials(a.game,view.bind(),h,p.setup());let x=shared_bit::accepts(a.right,common);let y=shared_bit::accepts(right.arm.right,common);let w=weight(common);
            &&& guess(x,y,w)<=guess(y,x,w)+2*eps && guess(y,x,w)<=guess(x,y,w)+2*eps }),
    ensures ({let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};let q=finite_oracle::power(2,h.bits());
        let deployed_views=experiment(p,deployed,a.left,a.source,view,h);let ideal_views=experiment(p,reference,b.left,b.source,view,h);
        let x=accept(view,deployed_views);let y=accept(view,ideal_views);
        let w=p.total()*q;let tail=if weight(p.setup())>0 {left.limit(p.setup(),n)+eps+right.limit(p.setup(),n)}else{0nat};let cost=q*p.bad()+tail;
        &&& weight(deployed_views)==w && weight(ideal_views)==w && x<=w && y<=w && weight(p.leaves())+p.bad()==p.total()
        &&& weight(p.setup())+p.stopped()+p.bad()==p.total()
        &&& x<=y+cost && y<=x+cost && guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost }),
{
    let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};let rows=p.setup();fair_support(h.bits());p.partition();
    observation(p,deployed,true,a.left,a.source,view,h);observation(p,reference,false,b.left,b.source,view,h);
    source(p,deployed,true,a.left,a.source,view,h);source(p,reference,false,b.left,b.source,view,h);
    if weight(rows)>0{joint_bound::application(left,right,prepare,finish,real_oracle,dummy_oracle,rows,n,eps);}
    else{assert(weight(rows)*weight(fair(h.bits()))==0);}
}
} }
