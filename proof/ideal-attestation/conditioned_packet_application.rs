pub mod conditioned_packet {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use device_prefix::{Own,projects,normalized};
use device_prefix::endpoints::{End,Prefix};
use header_round::Visible;
use measured_application::{Viewer,suffix};
use packet_environment::{self as pe,PacketOracle};
use packet_reduction::{Reduction,Seed};
use public_fibers::{Fiber,group,sum};
use query_driver::Snapshot;
use trial_sampling::{Horizon,Sampling,Strategies,trials,tickets,sample};
use confined_boundary::receipt_channel_hybrid::guess;
use packet_math::Assignment;
verus! {

pub type HistoryLocal<V>=Seq<V>;
pub type PacketState<M,G>=((M,Snapshot),Seed<G>);
pub type Port<G>=PacketOracle<G,u64>;
pub type SourceEnd<S,V>=End<S,V>;
pub type Rates<V>=spec_fn(Seq<V>)->(Assignment,Assignment,Assignment);

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
pub struct Bridge<S,V,M,U,A,B,F,G>{
    pub cfg:Reduction<Seq<V>,M,U,A,B,F>,pub extract:spec_fn(End<S,V>)->Seed<G>,
    pub view:Viewer<V,Visible<F>,U,A>,pub g0:Port<G>,pub g1:Port<G>,pub h:Horizon,
}
pub proof fn zero<X>(rows:Law<X>,f:spec_fn(X)->nat)
    requires weight(rows)==0,ensures expectation(rows,f)==0,decreases rows.len(),
{
    if rows.len()>0{let p=rows.drop_last();assert(weight(p)==0 && rows.last().1==0);zero(p,f);}
}
pub proof fn push_mass<X,Y>(xs:Law<X>,f:spec_fn(X)->Y)
    ensures weight(pushforward(xs,f))==weight(xs),
{
    let one=|_:Y|1nat;
    weighted_push(xs,f,one);finite_oracle::constant(pushforward(xs,f),one,1);
    finite_oracle::constant(xs,|x:X|one(f(x)),1);
}
pub proof fn singleton<X>(x:X,f:spec_fn(X)->nat)
    ensures expectation(seq![(x,1nat)],f)==f(x),weight(seq![(x,1nat)])==1,
{
    let s=seq![(x,1nat)];assert(s.drop_last().len()==0);assert(s.last()==(x,1nat));
    reveal_with_fuel(expectation,2);reveal_with_fuel(weight,2);
}
pub proof fn scale_sum<X>(xs:Seq<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat,n:nat,d:nat)
    requires forall|i:int|0<=i<xs.len() ==> ({
        #[trigger]a(xs[i])<=b(xs[i]) && a(xs[i])*d<=b(xs[i])*n
    }),
    ensures sum(xs,a)<=sum(xs,b),sum(xs,a)*d<=sum(xs,b)*n,
    decreases xs.len(),
{
    if xs.len()>0{
        let rest=xs.drop_last();let x=xs.last();assert(xs[xs.len()-1]==x);
        assert(a(x)<=b(x) && a(x)*d<=b(x)*n);
        assert forall|i:int|0<=i<rest.len() implies ({
            #[trigger]a(rest[i])<=b(rest[i]) && a(rest[i])*d<=b(rest[i])*n
        }) by {assert(rest[i]==xs[i]);}
        scale_sum(rest,a,b,n,d);
        assert(sum(xs,a)==sum(rest,a)+a(x) && sum(xs,b)==sum(rest,b)+b(x));
        assert((sum(rest,a)+a(x))*d<=(sum(rest,b)+b(x))*n) by(nonlinear_arith)
            requires sum(rest,a)*d<=sum(rest,b)*n,a(x)*d<=b(x)*n;
    }else{assert(sum(xs,a)==0 && sum(xs,b)==0);}
}
pub proof fn sum_agree<X>(xs:Seq<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() ==> #[trigger]a(xs[i])==b(xs[i]),
    ensures sum(xs,a)==sum(xs,b),
    decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();let x=xs.last();assert(xs[xs.len()-1]==x);assert(a(x)==b(x));
        assert forall|i:int|0<=i<p.len() implies #[trigger]a(p[i])==b(p[i]) by{assert(p[i]==xs[i]);}
        sum_agree(p,a,b);}
}

impl<S,V,M,U,A,B,F,G> Bridge<S,V,M,U,A,B,F,G>{
    // Only the challenger consumes the projection of protected state. The
    // reducer's state, algorithms and randomness depend on public history.
    pub open spec fn sampler(self)->Sampling<End<S,V>,PacketState<M,G>,(u64,u64)>{
        Sampling{initial:|e:End<S,V>|(((self.cfg.initial)(e.1),Snapshot::empty(self.cfg.e,self.cfg.c)),(self.extract)(e)),
            draw:|e:End<S,V>,i:int,b:Tape|((self.cfg.draw)(e.1,i,b),0u64)}
    }
    pub open spec fn strat(self,h:Seq<V>)->Strategies<Visible<F>,U,A>{
        Strategies{env:|a:History<Visible<F>>|(self.view.env)(h,a),
            host:|a:HostHistory<Visible<F>>,s:Bytes|(self.view.host)(h,a,s),
            test:|a:History<Visible<F>>|(self.view.test)(h,a)}
    }
    pub open spec fn world(self,g:Port<G>)->World<PacketState<M,G>,(u64,u64),Visible<F>,U,A>{
        packet_reduction::world(self.cfg.plan,self.cfg.publish,g)
    }
    pub open spec fn paid(self,g:Port<G>)->spec_fn(End<S,V>)->nat{
        |e:End<S,V>|suffix(self.world(g),self.sampler(),self.view,self.h,e)
    }
    pub open spec fn tally(self,g:Port<G>,b:Fiber<S,V>)->nat{expectation(b.rows,self.paid(g))}
    pub open spec fn secrets(self,b:Fiber<S,V>)->Law<Seed<G>>{pushforward(b.rows,self.extract)}
    pub open spec fn locals(self,b:Fiber<S,V>)->Law<Seq<V>>{seq![(b.history,1nat)]}
    pub open spec fn mass(self,b:Fiber<S,V>)->nat{weight(b.rows)*weight(fair(self.h.bits()))}
    pub open spec fn correct(self,b:Fiber<S,V>,flip:bool)->nat{
        self.cfg.correct(self.g0,self.g1,self.locals(b),self.secrets(b),self.h,flip)
    }
    pub proof fn point(self,g:Port<G>,e:End<S,V>)
        requires (self.cfg.observer)(e.1)==self.strat(e.1),
        ensures self.paid(g)(e)==expectation(fair(self.h.bits()),|raw:Tape|
            if false!=self.cfg.run_once(g,e.1,(self.extract)(e),self.h,raw){1nat}else{0nat}),
    {
        let f=|b:Tape|bit(self.world(g),sample(self.sampler(),self.view.bind(),self.h,e,b));
        let k=|b:Tape|if false!=self.cfg.run_once(g,e.1,(self.extract)(e),self.h,b){1nat}else{0nat};
        assert forall|raw:Tape|#[trigger] f(raw)==k(raw) by {
            let t=sample(self.sampler(),self.view.bind(),self.h,e,raw);
            assert(t.tape =~= packet_reduction::tape(self.cfg.coins(e.1,self.h,raw)));
            assert(t.env==self.strat(e.1).env && t.host==self.strat(e.1).host && t.test==self.strat(e.1).test);
        }
        finite_oracle::agree(fair(self.h.bits()),f,k);
    }
    pub proof fn votes(self,g:Port<G>,b:Fiber<S,V>)
        requires b.homogeneous(),(self.cfg.observer)(b.history)==self.strat(b.history),
        ensures ({
            let x=self.tally(g,b);let w=self.mass(b);let ls=self.locals(b);let gs=self.secrets(b);
            &&& self.cfg.wins(g,ls,gs,self.h,false)==x && self.cfg.wins(g,ls,gs,self.h,true)+x==w
            &&& x<=w && weight(trials(self.cfg.sampler(),self.cfg.strategies(),self.h,packet_reduction::product(ls,gs)))==w
        }),
    {
        let t=self.h;let cfg=self.cfg;let gs=self.secrets(b);let ls=self.locals(b);let set=packet_reduction::product(ls,gs);
        let f=|s:Seed<G>|expectation(fair(t.bits()),|raw:Tape| if false!=cfg.run_once(g,b.history,s,t,raw){1nat}else{0nat});
        let local=|l:Seq<V>|expectation(gs,|s:Seed<G>|expectation(fair(t.bits()),|raw:Tape|
            if false!=cfg.run_once(g,l,s,t,raw){1nat}else{0nat}));
        singleton(b.history,local);assert(local(b.history)==expectation(gs,f));assert(cfg.wins(g,ls,gs,t,false)==local(b.history));
        weighted_push(b.rows,self.extract,f);
        let moved=|e:End<S,V>|f((self.extract)(e));let paid=self.paid(g);
        assert forall|i:int|0<=i<b.rows.len() implies #[trigger]paid(b.rows[i].0)==moved(b.rows[i].0) by {
            let e=b.rows[i].0;assert(e.1==b.history);self.point(g,e);
        }
        public_fibers::agree(b.rows,paid,moved);cfg.observer_mass(g,ls,gs,t);
        push_mass(b.rows,self.extract);
        let one=|_:(Seq<V>,Seed<G>)|1nat;packet_reduction::separate(ls,gs,one);
        finite_oracle::constant(set,one,1);
        let per=|l:Seq<V>|expectation(gs,|s:Seed<G>|one((l,s)));singleton(b.history,per);
        finite_oracle::constant(gs,|s:Seed<G>|one((b.history,s)),1);
        trial_sampling::ticket_weight(set,t.bits());
        push_mass(tickets(set,t.bits()),|z:((Seq<V>,Seed<G>),Tape)|sample(cfg.sampler(),cfg.strategies(),t,z.0,z.1));
    }

    pub open spec fn packet(self,b:Fiber<S,V>,rates:Rates<V>)->nat{
        let a=rates(b.history).2;
        if weight(b.rows)==0{0}else{packet_instance::allowance(self.mass(b),a)}
    }
    pub open spec fn qualified(self,b:Fiber<S,V>,rates:Rates<V>)->bool{
        let (f,r,c)=rates(b.history);
        &&& (self.cfg.observer)(b.history)==self.strat(b.history)
        &&& forall|i:int|0<=i<self.secrets(b).len() && (#[trigger]self.secrets(b)[i]).1>0 ==> self.secrets(b)[i].0.words.len()>=self.h.rounds
        &&& packet_instance::certified(self.cfg,self.g0,self.g1,self.locals(b),self.secrets(b),self.h,f,r,c)
    }
    pub proof fn local(self,b:Fiber<S,V>,rates:Rates<V>)
        requires b.homogeneous(),weight(b.rows)>0 ==> self.qualified(b,rates),
        ensures self.tally(self.g0,b)<=self.tally(self.g1,b)+self.packet(b,rates),
            self.tally(self.g1,b)<=self.tally(self.g0,b)+self.packet(b,rates),
            self.packet(b,rates)<=self.mass(b),
    {
        let x=self.tally(self.g0,b);let y=self.tally(self.g1,b);let w=self.mass(b);
        if weight(b.rows)>0 {
            fair_support(self.h.bits());
            self.votes(self.g0,b);self.votes(self.g1,b);
            assert(self.correct(b,false)==guess(x,y,w));assert(self.correct(b,true)==guess(y,x,w));
            let (f,r,c)=rates(b.history);
            packet_instance::signed_bound(self.cfg,self.g0,self.g1,self.locals(b),self.secrets(b),self.h,f,r,c);
        }else{
            zero(b.rows,self.paid(self.g0));zero(b.rows,self.paid(self.g1));
            assert(x==0 && y==0);
        }
    }
    pub open spec fn allowance(self,rows:Law<End<S,V>>,rates:Rates<V>)->nat{
        sum(group(rows),|b:Fiber<S,V>|self.packet(b,rates))
    }
    pub proof fn mass_sum(self,rows:Law<End<S,V>>)
        ensures sum(group(rows),|b:Fiber<S,V>|self.mass(b))==weight(rows)*weight(fair(self.h.bits())),
    {
        let gs=group(rows);let q=weight(fair(self.h.bits()));let m=|b:Fiber<S,V>|self.mass(b);
        let constant=|_:End<S,V>|q;let counted=|b:Fiber<S,V>|expectation(b.rows,constant);
        public_fibers::partition(rows,constant);finite_oracle::constant(rows,constant,q);
        assert forall|i:int|0<=i<gs.len() implies #[trigger]m(gs[i])==counted(gs[i]) by {finite_oracle::constant(gs[i].rows,constant,q);}
        sum_agree(gs,m,counted);
    }
    pub proof fn aggregate(self,rows:Law<End<S,V>>,rates:Rates<V>)
        requires forall|i:int|0<=i<group(rows).len() && weight((#[trigger]group(rows)[i]).rows)>0 ==> self.qualified(group(rows)[i],rates),
        ensures ({
            let law=trials(self.sampler(),self.view.bind(),self.h,rows);let w=weight(law);
            let x=shared_bit::accepts(self.world(self.g0),law);let y=shared_bit::accepts(self.world(self.g1),law);
            let e=self.allowance(rows,rates);
            &&& w==weight(rows)*weight(fair(self.h.bits())) && x<=w && y<=w && e<=w
            &&& guess(x,y,w)<=guess(y,x,w)+2*e && guess(y,x,w)<=guess(x,y,w)+2*e
        }),
    {
        let gs=group(rows);let x=|b:Fiber<S,V>|self.tally(self.g0,b);let y=|b:Fiber<S,V>|self.tally(self.g1,b);
        let cost=|b:Fiber<S,V>|self.packet(b,rates);
        public_fibers::partition(rows,self.paid(self.g0));public_fibers::partition(rows,self.paid(self.g1));
        assert forall|i:int|0<=i<gs.len() implies #[trigger]x(gs[i])<=y(gs[i])+cost(gs[i]) && y(gs[i])<=x(gs[i])+cost(gs[i]) by {
            public_fibers::member(gs,i);self.local(gs[i],rates);
        }
        assert forall|i:int|0<=i<gs.len() implies #[trigger]y(gs[i])<=x(gs[i])+cost(gs[i]) by {assert(x(gs[i])<=y(gs[i])+cost(gs[i]));}
        public_fibers::add_le(gs,x,y,cost);public_fibers::add_le(gs,y,x,cost);
        let m=|b:Fiber<S,V>|self.mass(b);
        assert forall|i:int|0<=i<gs.len() implies #[trigger]cost(gs[i])<=m(gs[i]) && cost(gs[i])*1<=m(gs[i])*1 by {
            public_fibers::member(gs,i);self.local(gs[i],rates);
        }
        scale_sum(gs,cost,m,1,1);self.mass_sum(rows);
        let x0=self.world(self.g0);let x1=self.world(self.g1);
        measured_application::initial_tickets(rows,x0,self.sampler(),self.view,self.h);
        measured_application::initial_tickets(rows,x1,self.sampler(),self.view,self.h);
        trial_sampling::ticket_weight(rows,self.h.bits());
        push_mass(tickets(rows,self.h.bits()),|z:(End<S,V>,Tape)|sample(self.sampler(),self.view.bind(),self.h,z.0,z.1));
        assert(x =~= (|b:Fiber<S,V>| expectation(b.rows,self.paid(self.g0))));
        assert(y =~= (|b:Fiber<S,V>| expectation(b.rows,self.paid(self.g1))));
        assert(sum(gs,x)==expectation(rows,self.paid(self.g0)));assert(sum(gs,y)==expectation(rows,self.paid(self.g1)));
    }
    // A single common rational ceiling can be applied after grouping. This
    // is optional; summing the original fiberwise floors can be tighter.
    pub proof fn uniform(self,rows:Law<End<S,V>>,rates:Rates<V>,n:nat,d:nat)
        requires d>0,forall|i:int|0<=i<group(rows).len() && weight((#[trigger]group(rows)[i]).rows)>0 ==> ({
            let b=group(rows)[i];let c=rates(b.history).2;
            c.den>0 && checked_packet_expression::reported(c.counts,c.nums)*d<=n*c.den
        }),
        ensures self.allowance(rows,rates)<=packet_math::epsilon(weight(rows)*weight(fair(self.h.bits())),n,d),
    {
        let gs=group(rows);let a=|b:Fiber<S,V>|self.packet(b,rates);let m=|b:Fiber<S,V>|self.mass(b);
        let q=weight(fair(self.h.bits()));let w=weight(rows)*q;
        assert forall|i:int|0<=i<gs.len() implies ({
            #[trigger]a(gs[i])<=m(gs[i]) && a(gs[i])*d<=m(gs[i])*n
        }) by {
            let b=gs[i];
            if weight(b.rows)>0 {
                let c=rates(b.history).2;let num=checked_packet_expression::reported(c.counts,c.nums);
                packet_math::quantized(m(b),num,c.den);
                assert(a(b)*d<=m(b)*n) by(nonlinear_arith)
                    requires a(b)*c.den<=m(b)*num,num*d<=n*c.den,c.den>0,d>0;
            }
        }
        scale_sum(gs,a,m,n,d);
        self.mass_sum(rows);assert(sum(gs,m)==w);
        let e=packet_math::epsilon(w,n,d);packet_math::quantized(w,n,d);
        if sum(gs,a)>e {
            assert(e<w);
            assert((e+1)*d<=sum(gs,a)*d) by(nonlinear_arith) requires e+1<=sum(gs,a),d>0;
        }
    }

    pub open spec fn executable<D:packet_reduction::Builder<Seq<V>,F,Local=[V],M=M,U=U,A=A,B=B>,
        P0:pe::PacketPort<State=G>,P1:pe::PacketPort<State=G>>(self,b:Fiber<S,V>,rates:Rates<V>)->bool {
        let d=D::config();let ls=self.locals(b);let gs=self.secrets(b);let w=self.mass(b);
        let plus=d.correct(P0::game(),P1::game(),ls,gs,self.h,false);let minus=d.correct(P0::game(),P1::game(),ls,gs,self.h,true);
        let x=self.tally(self.g0,b);let y=self.tally(self.g1,b);
        &&& packet_instance::mass(d,ls,gs,self.h)==w
        &&& plus==guess(x,y,w) && minus==guess(y,x,w)
        &&& plus<=w+self.packet(b,rates) && minus<=w+self.packet(b,rates)
    }
    pub proof fn complete<I,L,R,C,T,D:packet_reduction::Builder<Seq<V>,F,Local=[V],M=M,U=U,A=A,B=B>,
        P0:pe::PacketPort<State=G>,P1:pe::PacketPort<State=G>>(self,p:Prefix<S,V,I>,deployed:Own<S,I,V>,reference:Own<S,I,V>,
        left:joint_bound::Plan<End<S,V>,L,PacketState<M,G>,C,(u64,u64),F,U,A>,
        right:joint_bound::Plan<End<S,V>,R,PacketState<M,G>,T,(u64,u64),F,U,A>,rates:Rates<V>)
        requires self.cfg==D::config(),self.g0==P0::game(),self.g1==P1::game(),
            self.h.rounds<=usize::MAX && self.h.bits_per_round<=usize::MAX && self.h.bits()<=usize::MAX,
            forall|history:&[V]| #[trigger] D::seed(history)==history@,
            normalized(p.kernel,p.width),projects(p.kernel,deployed,true),projects(p.kernel,reference,false),
            left.arm.width==self.h.bits_per_round && right.arm.width==self.h.bits_per_round,
            left.arm.observer==self.view.bind() && right.arm.observer==self.view.bind(),
            left.arm.game==self.sampler() && right.arm.game==self.sampler(),
            left.arm.right==self.world(self.g0) && right.arm.right==self.world(self.g1),
            forall|k:nat| weight(p.setup())>0 && k<self.h.rounds ==> #[trigger]left.ready(p.setup(),k),
            forall|k:nat| weight(p.setup())>0 && k<self.h.rounds ==> #[trigger]right.ready(p.setup(),k),
            forall|i:int|0<=i<group(p.setup()).len() && weight((#[trigger]group(p.setup())[i]).rows)>0
                ==> self.qualified(group(p.setup())[i],rates),
        ensures ({
            let q=finite_oracle::power(2,self.h.bits());let full=p.total()*q;
            let live=measured_application::experiment(p,deployed,left.arm.left,left.arm.source,self.view,self.h);
            let ideal=measured_application::experiment(p,reference,right.arm.left,right.arm.source,self.view,self.h);
            let a=measured_application::accept(self.view,live);let b=measured_application::accept(self.view,ideal);
            let charge=if weight(p.setup())>0{left.limit(p.setup(),self.h.rounds)+self.allowance(p.setup(),rates)+right.limit(p.setup(),self.h.rounds)}else{0nat};
            let cost=q*p.bad()+charge;
            &&& weight(live)==full && weight(ideal)==full && a<=full && b<=full
            &&& a<=b+cost && b<=a+cost && guess(a,b,full)<=full+cost && guess(b,a,full)<=full+cost
            &&& weight(p.leaves())+p.bad()==p.total()
            &&& self.allowance(p.setup(),rates)<=weight(p.setup())*q
            &&& weight(p.setup())==0 ==> self.allowance(p.setup(),rates)==0
            &&& forall|i:int|0<=i<group(p.setup()).len() && weight((#[trigger]group(p.setup())[i]).rows)>0
                ==> self.executable::<D,P0,P1>(group(p.setup())[i],rates)
        }),
    {
        self.aggregate(p.setup(),rates);fair_support(self.h.bits());
        let bs=group(p.setup());public_fibers::partition(p.setup(),self.paid(self.g0));
        assert forall|i:int|0<=i<bs.len() && weight((#[trigger]bs[i]).rows)>0 implies self.executable::<D,P0,P1>(bs[i],rates) by {
            let b=bs[i];public_fibers::member(bs,i);assert(self.qualified(b,rates));
            self.votes(self.g0,b);self.votes(self.g1,b);self.local(b,rates);
        }
        measured_application::complete(p,deployed,reference,self.view,left,right,pe::prepare(self.cfg.plan),pe::finish(self.cfg.publish),
            pe::lift(packet_reduction::stream(self.g0)),pe::lift(packet_reduction::stream(self.g1)),self.h.rounds,self.allowance(p.setup(),rates));
    }

}
}
}
