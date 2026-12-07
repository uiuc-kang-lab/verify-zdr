// The two challenger arms may reach different initial states and hidden suffixes.
pub mod reached_application {
use super::*;
use causal_coin_tree::{fair,fair_support,Tape};
use device_prefix::{Own,projects,normalized};
use device_prefix::endpoints::{End,Prefix};
use header_round::Visible;
use joint_bound::Plan;
use measured_application::{Viewer,experiment,accept};
use packet_environment::{self as pe,PacketPort,PacketOracle};
use packet_reduction::{Seed,Reduction};
use query_driver::Snapshot;
use reached_driver::{Draw,public_vote};
use retained_packet_driver::{self as kept,Start};
use unconditioned_packet::{least,same,State};
use unconditioned_runtime::Gate;
use trial_sampling::{Sampling,Horizon,trials,tickets,ticket_sum,sample};
use packet_math::{Assignment,signed,epsilon};
use checked_packet_expression::reported;
use confined_boundary::receipt_channel_hybrid::guess;

verus!{
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
pub struct Side<S,V,M,U,A,B,F,G>{
    pub cfg:Reduction<Seq<V>,M,U,A,B,F>,pub port:PacketOracle<G,u64>,
    pub extract:spec_fn(End<S,V>)->(Snapshot,Seed<G>),pub view:Viewer<V,Visible<F>,U,A>,pub h:Horizon,
}
impl<S,V,M,U,A,B,F,G> Side<S,V,M,U,A,B,F,G>{
    pub open spec fn start(self,e:End<S,V>)->Start<Seq<V>,G>{let (s,g)=(self.extract)(e);(e.1,s,g)}
    pub open spec fn world(self)->World<State<M,G>,(u64,u64),Visible<F>,U,A>{
        packet_reduction::world(self.cfg.plan,self.cfg.publish,self.port)
    }
    pub open spec fn sampler(self)->Sampling<End<S,V>,State<M,G>,(u64,u64)>{
        let continuation=kept::sampler(self.cfg);
        Sampling{initial:|e:End<S,V>|(continuation.initial)(self.start(e)),
            draw:|e:End<S,V>,i:int,b:Tape|(continuation.draw)(self.start(e),i,b)}
    }
    pub open spec fn tied(self)->bool{
        forall|e:End<S,V>| #[trigger](self.view.bind())(e)==(self.cfg.observer)(e.1)
    }
    pub open spec fn stopped(self)->spec_fn(Seq<V>)->bool{|h:Seq<V>|(self.view.test)(h,Seq::empty())}
    pub open spec fn event<I>(self,p:Prefix<S,V,I>,flip:bool)->spec_fn((Start<Seq<V>,G>,Tape))->nat{
        |t:(Start<Seq<V>,G>,Tape)|if flip!=public_vote(self.cfg,self.port,p.handoff,self.stopped(),t.0,self.h,t.1){1nat}else{0nat}
    }
    pub open spec fn votes<I,X>(self,p:Prefix<S,V,I>,xs:Law<X>,proj:spec_fn(X)->Start<Seq<V>,G>,flip:bool)->nat{
        expectation(xs,|x:X|expectation(fair(self.h.bits()),|t:Tape| self.event(p,flip)((proj(x),t))))
    }
    pub open spec fn aligned<I,X>(self,p:Prefix<S,V,I>,own:Own<S,I,V>,xs:Law<X>,proj:spec_fn(X)->Start<Seq<V>,G>)->bool{
        same(pushforward(xs,proj),pushforward(p.actual(own),|e:End<S,V>|self.start(e)))
    }
    pub open spec fn full<I>(self,p:Prefix<S,V,I>,own:Own<S,I,V>)->nat{
        accept(self.view,experiment(p,own,self.world(),self.sampler(),self.view,self.h))
    }
    pub open spec fn matched<I>(self,p:Prefix<S,V,I>)->nat{
        shared_bit::accepts(self.world(),trials(self.sampler(),self.view.bind(),self.h,p.setup()))
    }
    pub proof fn point<I>(self,p:Prefix<S,V,I>,e:End<S,V>,t:Tape)
        requires self.tied(),
        ensures self.event(p,false)((self.start(e),t))==({
            if (p.handoff)(e.1){bit(self.world(),sample(self.sampler(),self.view.bind(),self.h,e,t))}
            else if (self.stopped())(e.1){1nat}else{0nat}
        }),
    {
        let s=sample(self.sampler(),self.view.bind(),self.h,e,t);
        assert(s.tape =~= packet_reduction::tape(self.cfg.coins(e.1,self.h,t)));
        assert((self.view.bind())(e)==(self.cfg.observer)(e.1));
    }
    pub proof fn tally<I,X>(self,p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,xs:Law<X>,proj:spec_fn(X)->Start<Seq<V>,G>)
        requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),self.tied(),self.aligned(p,own,xs,proj),
        ensures self.votes(p,xs,proj,false)==self.full(p,own),
            self.votes(p,xs,proj,true)+self.full(p,own)==p.total()*weight(fair(self.h.bits())),
            self.full(p,own)<=p.total()*weight(fair(self.h.bits())),
    {
        let ends=p.actual(own);let f=self.event(p,false);let rev=self.event(p,true);let coins=fair(self.h.bits());
        let lin=|z:Start<Seq<V>,G>|expectation(coins,|t:Tape|f((z,t)));
        let rin=|z:Start<Seq<V>,G>|expectation(coins,|t:Tape|rev((z,t)));
        let start=|e:End<S,V>|self.start(e);
        let leaf=measured_application::payoff(p,self.world(),self.sampler(),self.view,self.h);
        assert forall|e:End<S,V>|#[trigger]leaf(e)==lin(start(e)) by {
            let live=|b:Tape|bit(self.world(),sample(self.sampler(),self.view.bind(),self.h,e,b));
            let term=|b:Tape|f((start(e),b));
            if (p.handoff)(e.1){
                assert forall|b:Tape|#[trigger]term(b)==live(b) by {self.point(p,e,b);}
                finite_oracle::agree(coins,term,live);
            }else{
                let c=if (self.stopped())(e.1){1nat}else{0nat};
                assert forall|b:Tape|#[trigger]term(b)==c by {self.point(p,e,b);}
                finite_oracle::constant(coins,term,c);
            }
        }
        let positive=|x:X|lin(proj(x));let negative=|x:X|rin(proj(x));
        assert(positive =~= (|x:X|expectation(coins,|t:Tape|f((proj(x),t)))));
        assert(negative =~= (|x:X|expectation(coins,|t:Tape|rev((proj(x),t)))));
        finite_oracle::agree(ends,leaf,|e:End<S,V>|lin(start(e)));weighted_push(ends,start,lin);weighted_push(xs,proj,lin);
        assert(expectation(pushforward(xs,proj),lin)==expectation(pushforward(ends,start),lin));
        p.actual_value(own,leaf);measured_application::observation(p,own,arm,self.world(),self.sampler(),self.view,self.h);
        let one=|_:Start<Seq<V>,G>|1nat;weighted_push(ends,start,one);weighted_push(xs,proj,one);
        finite_oracle::constant(xs,|x:X|one(proj(x)),1);finite_oracle::constant(ends,|e:End<S,V>|one(start(e)),1);
        assert(expectation(pushforward(xs,proj),one)==expectation(pushforward(ends,start),one));p.actual_weight(own,arm);
        assert forall|x:X| #[trigger]positive(x)+negative(x)==weight(coins) by {
            let a=|t:Tape|f((proj(x),t));let b=|t:Tape|rev((proj(x),t));
            device_prefix::endpoints::add(coins,a,b);finite_oracle::constant(coins,|t:Tape|a(t)+b(t),1);
        }
        device_prefix::endpoints::add(xs,positive,negative);
        finite_oracle::constant(xs,|x:X|positive(x)+negative(x),weight(coins));
    }
}
// Both sides of a within-arm coupling use the very same measured public observer.
// The other challenger's protected sampler can be different.
proof fn observed<X,C,P,U,A>(w:World<X,C,P,U,A>,a:Law<Trial<X,C,P,U,A>>,b:Law<Trial<X,C,P,U,A>>)
    requires shared_bit::identical_law(a,b),ensures shared_bit::accepts(w,a)==shared_bit::accepts(w,b),
{
    let f=|t:Trial<X,C,P,U,A>|(t.test)(run(w,t.env,t.host,t.state,Seq::empty(),t.tape));
    assert((|t:Trial<X,C,P,U,A>|if f(t){1nat}else{0nat}) =~= (|t|bit(w,t)));assert(shared_bit::passes(a,f)==shared_bit::passes(b,f));
}
pub proof fn within<Z,X,Y,C,D,F,U,A>(p:Plan<Z,X,Y,C,D,F,U,A>,zs:Law<Z>,h:Horizon)
    requires h.bits_per_round==p.arm.width,forall|k:nat|k<h.rounds ==> #[trigger]p.ready(zs,k),
    ensures ({
        let a=p.arm;let x=shared_bit::accepts(a.left,trials(a.source,a.observer,h,zs));
        let y=shared_bit::accepts(a.right,trials(a.game,a.observer,h,zs));let e=p.limit(zs,h.rounds);
        &&& x<=y+e && y<=x+e
    }),
{
    let a=p.arm;p.horizon(zs,h.rounds);
    let rows=trial_sampling::pairs(a.source,a.game,a.observer,a.mask,h,zs);
    trial_sampling::marginals(a.source,a.game,a.observer,a.mask,h,zs);
    joint_bound(a.left,a.right,rows);
    observed(a.left,pushforward(rows,|z|ltrial(z)),trials(a.source,a.observer,h,zs));
    observed(a.right,pushforward(rows,|z|rtrial(z)),trials(a.game,a.observer,h,zs));
}

pub open spec fn envelope<L,M,U,A,B,F>(cfg:Reduction<L,M,U,A,B,F>,h:Horizon,r:Assignment)->bool{
    &&& reached_driver::covers(cfg.e,cfg.c,r)
    &&& forall|i:int|7<=i<10 ==> packet_instance::schedule(cfg,h)[i]==#[trigger]r.counts[i]
}
pub open spec fn transfer(total:nat,matched:nat,bad:nat,q:nat,global:nat,arms:nat)->nat{
    least(total*q,bad*q+if matched==0{0nat}else{arms+least(matched*q,global+bad*q)})
}
pub proof fn complete<S,V,I,L,R,C,T,M,U,A,B,F,G,H,
    Machine:Gate<V,F,M=M,U=U,A=A,B=B>,P:PacketPort<State=G>,Q:PacketPort<State=H>,
    D:Draw<V,F,P,Machine>,E:Draw<V,F,Q,Machine>>(
    p:Prefix<S,V,I>,dev:Own<S,I,V>,reference:Own<S,I,V>,lo:Side<S,V,M,U,A,B,F,G>,hi:Side<S,V,M,U,A,B,F,H>,
    left:Plan<End<S,V>,L,State<M,G>,C,(u64,u64),F,U,A>,right:Plan<End<S,V>,R,State<M,H>,T,(u64,u64),F,U,A>,
    xs:Law<D::Entropy>,ys:Law<E::Entropy>,f:Assignment,r:Assignment,cap:Assignment)
    requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
        lo.cfg==Machine::config(),hi.cfg==Machine::config(),lo.port==P::game(),hi.port==Q::game(),lo.h==hi.h,
        lo.view==hi.view,lo.tied(),hi.tied(),p.handoff==(|h:Seq<V>|Machine::handoff(h)),lo.stopped()==(|h:Seq<V>|Machine::stopped(h)),
        left.arm.observer==lo.view.bind() && right.arm.observer==lo.view.bind(),
        left.arm.width==lo.h.bits_per_round && right.arm.width==lo.h.bits_per_round,
        left.arm.game==lo.sampler() && right.arm.game==hi.sampler(),left.arm.right==lo.world() && right.arm.right==hi.world(),
        forall|k:nat|weight(p.setup())>0 && k<lo.h.rounds ==> #[trigger]left.ready(p.setup(),k),
        forall|k:nat|weight(p.setup())>0 && k<lo.h.rounds ==> #[trigger]right.ready(p.setup(),k),
        weight(p.setup())>0 ==> ({
            let x=|x:D::Entropy|D::project(x).start;let y=|y:E::Entropy|E::project(y).start;
            let w=p.total()*weight(fair(lo.h.bits()));let yes=lo.votes(p,xs,x,true)+hi.votes(p,ys,y,false);
            let no=lo.votes(p,xs,x,false)+hi.votes(p,ys,y,true);
            &&& lo.h.rounds<=usize::MAX && lo.h.bits_per_round<=usize::MAX && lo.h.bits()<=usize::MAX
            &&& forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && (p.handoff)(x(xs[i].0).0) ==> x(xs[i].0).2.words.len()>=lo.h.rounds
            &&& forall|i:int|0<=i<ys.len() && (#[trigger]ys[i]).1>0 && (p.handoff)(y(ys[i].0).0) ==> y(ys[i].0).2.words.len()>=lo.h.rounds
            &&& lo.aligned(p,dev,xs,x) && hi.aligned(p,reference,ys,y)
            &&& envelope(lo.cfg,lo.h,f) && envelope(lo.cfg,lo.h,r)
            &&& w>0 && cap.counts.len()==10 && cap.nums.len()==38 && f.covered_by(cap) && r.covered_by(cap)
            &&& signed(yes,no,w,reported(f.counts,f.nums),f.den) && signed(no,yes,w,reported(r.counts,r.nums),r.den)
        }),
    ensures ({
        let q=finite_oracle::power(2,lo.h.bits());let w=p.total()*q;
        let live=experiment(p,dev,left.arm.left,left.arm.source,lo.view,lo.h);
        let ideal=experiment(p,reference,right.arm.left,right.arm.source,lo.view,lo.h);
        let a=accept(lo.view,live);let b=accept(lo.view,ideal);
        let global=if weight(p.setup())==0{0nat}else{epsilon(w,reported(cap.counts,cap.nums),cap.den)};
        let cost=transfer(p.total(),weight(p.setup()),p.bad(),q,global,left.limit(p.setup(),lo.h.rounds)+right.limit(p.setup(),lo.h.rounds));
        &&& weight(live)==w && weight(ideal)==w && a<=w && b<=w
        &&& a<=b+cost && b<=a+cost && guess(a,b,w)<=w+cost && guess(b,a,w)<=w+cost
    }),
{
    fair_support(lo.h.bits());let q=weight(fair(lo.h.bits()));let w=p.total()*q;let zs=p.setup();let m=weight(zs);
    measured_application::observation(p,dev,true,left.arm.left,left.arm.source,lo.view,lo.h);
    measured_application::source(p,dev,true,left.arm.left,left.arm.source,lo.view,lo.h);
    measured_application::observation(p,reference,false,right.arm.left,right.arm.source,lo.view,lo.h);
    measured_application::source(p,reference,false,right.arm.left,right.arm.source,lo.view,lo.h);
    assert(q*p.bad()==p.bad()*q) by(nonlinear_arith);
    if m>0{
        let x=|x:D::Entropy|D::project(x).start;let y=|y:E::Entropy|E::project(y).start;
        lo.tally(p,dev,true,xs,x);hi.tally(p,reference,false,ys,y);
        let a=lo.full(p,dev);let b=hi.full(p,reference);
        assert(lo.votes(p,xs,x,true)+hi.votes(p,ys,y,false)==guess(a,b,w));
        assert(lo.votes(p,xs,x,false)+hi.votes(p,ys,y,true)==guess(b,a,w));
        checked_packet_expression::bound(f,r,cap,a,b,w);
        measured_application::observation(p,dev,true,lo.world(),lo.sampler(),lo.view,lo.h);
        measured_application::observation(p,reference,false,hi.world(),hi.sampler(),lo.view,lo.h);
        measured_application::source(p,dev,true,lo.world(),lo.sampler(),lo.view,lo.h);
        measured_application::source(p,reference,false,hi.world(),hi.sampler(),lo.view,lo.h);
        let stop=measured_application::closed_mass(p,lo.view,lo.h);
        assert(lo.matched(p)+stop<=a && a<=lo.matched(p)+stop+q*p.bad());
        assert(hi.matched(p)+stop<=b && b<=hi.matched(p)+stop+q*p.bad());
        let global=epsilon(w,reported(cap.counts,cap.nums),cap.den);
        let mid=least(m*q,global+q*p.bad());
        assert(lo.matched(p)<=hi.matched(p)+mid && hi.matched(p)<=lo.matched(p)+mid);
        within(left,zs,lo.h);within(right,zs,lo.h);
    }else{assert(m*q==0);}
}
}
}
