pub mod unconditioned_packet {
use super::*;
use header_round::Visible;
use causal_coin_tree::{fair,fair_support,Tape};
use device_prefix::{normalized,projects,Own};
use device_prefix::endpoints::{End,Prefix};
use measured_application::{Viewer,accept,experiment,closed_mass};
use packet_reduction::{Seed,Reduction};
use packet_environment::{self as pe,PacketOracle,PacketPort};
use unconditioned_runtime::{Atom,Gate,Issue,decision};
use trial_sampling::{Sampling,Horizon,trials,tickets,ticket_sum,sample};
use query_driver::Snapshot;
use packet_math::{Assignment,signed,epsilon};
use checked_packet_expression::reported;
use confined_boundary::receipt_channel_hybrid::guess;
use joint_bound::Plan;
verus! {
pub type State<M,G>=((M,Snapshot),Seed<G>);
pub open spec fn least(x:nat,y:nat)->nat{if x<y{x}else{y}}
pub open spec fn same<X>(a:Law<X>,b:Law<X>)->bool{
    forall|f:spec_fn(X)->nat|#[trigger]expectation(a,f)==expectation(b,f)
}
pub open spec fn issued<X,V,G>(entropy:Law<X>,project:spec_fn(X)->Atom<V,G>)->Law<Atom<V,G>>{pushforward(entropy,project)}

// A source-level replay witness for the entire sequence of selected packet
// calls. It retains the prior driver's enrollment and lane state through the cut.
pub open spec fn replay(s:Snapshot,q:Seq<query_driver::Call>,cmds:Seq<query_driver::Command>)->(Snapshot,Seq<query_driver::Call>) decreases cmds.len(){
    if cmds.len()==0{(s,q)}else{
        let (next,a)=s.eval(cmds[0]);let out=if let query_driver::Action::Forward(c)=a{q.push(c)}else{q};
        replay(next,out,cmds.skip(1))
    }
}
pub proof fn replayed(s:Snapshot,q:Seq<query_driver::Call>,cmds:Seq<query_driver::Command>)
    requires s.accounts(q),ensures ({let (last,out)=replay(s,q,cmds);last.accounts(out) &&
        last.epochs_limit()==s.epochs_limit() && last.attempts_limit()==s.attempts_limit()}),decreases cmds.len(),
{
    if cmds.len()>0{
        let (next,a)=s.eval(cmds[0]);let out=if let query_driver::Action::Forward(c)=a{q.push(c)}else{q};
        s.next(cmds[0],q);replayed(next,out,cmds.skip(1));
    }
}
pub open spec fn witnessed(e:usize,c:usize,log:Seq<query_driver::Call>)->bool{
    exists|commands:Seq<query_driver::Command>|(#[trigger]replay(Snapshot::empty(e,c),Seq::empty(),commands)).1==log
}
pub proof fn single_process(e:usize,c:usize,log:Seq<query_driver::Call>)
    requires witnessed(e,c,log),ensures query_driver::unique_lanes(log),
        forall|i:int|0<=i<log.len() ==> query_driver::fits(#[trigger]log[i],e as nat,c as nat),
        forall|ch:query_driver::Input|#[trigger]query_driver::calls(log,ch)<=query_driver::cap(ch,e as nat,c as nat),
{
    let s=Snapshot::empty(e,c);let empty=Seq::empty();let commands=choose|commands:Seq<query_driver::Command>|(#[trigger]replay(s,empty,commands)).1==log;
    Snapshot::initial(e,c);replayed(s,empty,commands);replay(s,empty,commands).0.limits(log,log.len());
}
pub proof fn repeated_lane(e:usize,c:usize,call:query_driver::Call)
    ensures !witnessed(e,c,seq![call,call]),
{
    let log=seq![call,call];if witnessed(e,c,log){single_process(e,c,log);assert(log[0]==call && log[1]==call);}
}
proof fn appended_calls(a:Seq<query_driver::Call>,b:Seq<query_driver::Call>,ch:query_driver::Input)
    ensures query_driver::calls(a+b,ch)==query_driver::calls(a,ch)+query_driver::calls(b,ch),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);}else{
        assert((a+b).drop_last() =~= a+b.drop_last());assert((a+b).last()==b.last());appended_calls(a,b.drop_last(),ch);
    }
}
// No packet context, risk assignment or feasible sampler for a selected set
// is needed when that set has zero weight.
pub proof fn no_handoffs<S,V,I,L,R,C,T,P,U,A>(p:Prefix<S,V,I>,dev:Own<S,I,V>,reference:Own<S,I,V>,
    view:Viewer<V,P,U,A>,a:World<L,C,P,U,A>,b:World<R,T,P,U,A>,left:Sampling<End<S,V>,L,C>,
    right:Sampling<End<S,V>,R,T>,h:Horizon)
    requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),weight(p.setup())==0,
    ensures ({let live=experiment(p,dev,a,left,view,h);let ideal=experiment(p,reference,b,right,view,h);
        let x=accept(view,live);let y=accept(view,ideal);let q=finite_oracle::power(2,h.bits());let w=p.total()*q;
        let cost=least(w,p.bad()*q); &&& weight(live)==w && weight(ideal)==w && x<=y+cost && y<=x+cost
        &&& guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost }),
{
    fair_support(h.bits());measured_application::source(p,dev,true,a,left,view,h);measured_application::source(p,reference,false,b,right,view,h);
    measured_application::observation(p,dev,true,a,left,view,h);measured_application::observation(p,reference,false,b,right,view,h);
    let q=weight(fair(h.bits()));assert(weight(p.setup())*q==0);assert(q*p.bad()==p.bad()*q) by(nonlinear_arith);
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
pub struct Program<S,V,M,U,A,B,F,G>{
    pub cfg:Reduction<Seq<V>,M,U,A,B,F>,pub g0:PacketOracle<G,u64>,pub g1:PacketOracle<G,u64>,
    pub extract:spec_fn(End<S,V>)->Seed<G>,pub view:Viewer<V,Visible<F>,U,A>,pub h:Horizon,
}
impl<S,V,M,U,A,B,F,G> Program<S,V,M,U,A,B,F,G>{
    pub open spec fn world(self,g:PacketOracle<G,u64>)->World<State<M,G>,(u64,u64),Visible<F>,U,A>{packet_reduction::world(self.cfg.plan,self.cfg.publish,g)}
    pub open spec fn project(self,e:End<S,V>)->Atom<V,G>{(e.1,(self.extract)(e))}
    pub open spec fn bootstrap<I>(self,p:Prefix<S,V,I>,actual:Own<S,I,V>)->Law<Atom<V,G>>{
        pushforward(p.actual(actual),|e:End<S,V>|self.project(e))
    }
    pub open spec fn sampler(self)->Sampling<End<S,V>,State<M,G>,(u64,u64)>{
        Sampling{initial:|e:End<S,V>|(((self.cfg.initial)(e.1),Snapshot::empty(self.cfg.e,self.cfg.c)),(self.extract)(e)),
            draw:|e:End<S,V>,i:int,b:Tape|((self.cfg.draw)(e.1,i,b),0u64)}
    }
    pub open spec fn tied(self)->bool{
        forall|e:End<S,V>| #[trigger](self.view.bind())(e)==(self.cfg.observer)(e.1)
    }
    pub open spec fn stopped(self)->spec_fn(Seq<V>)->bool{|h:Seq<V>|(self.view.test)(h,Seq::empty())}
    pub open spec fn signal<I>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>,flip:bool)->spec_fn((Atom<V,G>,Tape))->nat{
        |t:(Atom<V,G>,Tape)|if flip!=decision(self.cfg,g,p.handoff,self.stopped(),self.h,t.0,t.1){1nat}else{0nat}
    }
    pub open spec fn votes<I>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>,xs:Law<Atom<V,G>>,flip:bool)->nat{
        expectation(tickets(xs,self.h.bits()),self.signal(p,g,flip))
    }
    pub open spec fn runs<I,X>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>,entropy:Law<X>,project:spec_fn(X)->Atom<V,G>,flip:bool)->nat{
        expectation(entropy,|x:X|expectation(fair(self.h.bits()),|b:Tape|self.signal(p,g,flip)((project(x),b))))
    }
    pub proof fn from_entropy<I,X>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>,entropy:Law<X>,project:spec_fn(X)->Atom<V,G>,flip:bool)
        ensures self.runs(p,g,entropy,project,flip)==self.votes(p,g,issued(entropy,project),flip),
    {
        let sig=self.signal(p,g,flip);let inner=|z:Atom<V,G>|expectation(fair(self.h.bits()),|b:Tape|sig((z,b)));
        ticket_sum(issued(entropy,project),self.h.bits(),sig);weighted_push(entropy,project,inner);
        let a=|x:X|expectation(fair(self.h.bits()),|b:Tape|sig((project(x),b)));
        let b=|x:X|inner(project(x));assert forall|x:X|#[trigger]a(x)==b(x) by {
            let z=project(x);assert((|raw:Tape|sig((project(x),raw))) =~= (|raw:Tape|sig((z,raw))));
        }
        finite_oracle::agree(entropy,a,b);assert(expectation(issued(entropy,project),inner)==expectation(entropy,b));
    }
    pub open spec fn full<I>(self,p:Prefix<S,V,I>,dev:Own<S,I,V>,g:PacketOracle<G,u64>)->nat{
        accept(self.view,experiment(p,dev,self.world(g),self.sampler(),self.view,self.h))
    }
    pub open spec fn matched<I>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>)->nat{
        shared_bit::accepts(self.world(g),trials(self.sampler(),self.view.bind(),self.h,p.setup()))
    }
    pub proof fn point<I>(self,p:Prefix<S,V,I>,g:PacketOracle<G,u64>,e:End<S,V>,b:Tape)
        requires self.tied(),
        ensures self.signal(p,g,false)((self.project(e),b))==({
            let t=sample(self.sampler(),self.view.bind(),self.h,e,b);
            if (p.handoff)(e.1){bit(self.world(g),t)}else{if (self.stopped())(e.1){1nat}else{0}}
        }),
    {
        let t=sample(self.sampler(),self.view.bind(),self.h,e,b);
        assert(t.tape =~= packet_reduction::tape(self.cfg.coins(e.1,self.h,b)));
        assert((self.view.bind())(e)==(self.cfg.observer)(e.1));
    }
    // The comparison premise is on joint initial states. It is independent of
    // the continuation, game bit and transcript test.
    pub proof fn identification<I>(self,p:Prefix<S,V,I>,dev:Own<S,I,V>,g:PacketOracle<G,u64>,xs:Law<Atom<V,G>>)
        requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),self.tied(),same(xs,self.bootstrap(p,dev)),
        ensures ({let w=p.total()*weight(fair(self.h.bits()));let x=self.full(p,dev,g);
            &&& self.votes(p,g,xs,false)==x && self.votes(p,g,xs,true)+x==w && x<=w }),
    {
        let q=weight(fair(self.h.bits()));let ends=p.actual(dev);let f=self.signal(p,g,false);let rev=self.signal(p,g,true);
        let inner=|z:Atom<V,G>|expectation(fair(self.h.bits()),|b:Tape|f((z,b)));
        let project=|e:End<S,V>|self.project(e);let boot=self.bootstrap(p,dev);
        let leaf=measured_application::payoff(p,self.world(g),self.sampler(),self.view,self.h);
        assert forall|e:End<S,V>|#[trigger]leaf(e)==inner(project(e)) by {
            let live=|b:Tape|bit(self.world(g),sample(self.sampler(),self.view.bind(),self.h,e,b));
            let v=|b:Tape|f((project(e),b));
            if (p.handoff)(e.1){
                assert forall|b:Tape|#[trigger]v(b)==live(b) by {self.point(p,g,e,b);}
                finite_oracle::agree(fair(self.h.bits()),v,live);
            }else{
                let c=if (self.stopped())(e.1){1nat}else{0nat};
                assert forall|b:Tape|#[trigger]v(b)==c by {self.point(p,g,e,b);}
                finite_oracle::constant(fair(self.h.bits()),v,c);
            }
        }
        finite_oracle::agree(ends,leaf,|e:End<S,V>|inner(project(e)));
        weighted_push(ends,project,inner);assert(expectation(xs,inner)==expectation(boot,inner));
        ticket_sum(xs,self.h.bits(),f);p.actual_value(dev,leaf);
        measured_application::observation(p,dev,true,self.world(g),self.sampler(),self.view,self.h);
        let one=|_:Atom<V,G>|1nat;weighted_push(ends,project,one);
        finite_oracle::constant(ends,|e:End<S,V>|one(project(e)),1);finite_oracle::constant(xs,one,1);finite_oracle::constant(boot,one,1);
        assert(expectation(xs,one)==expectation(boot,one));p.actual_weight(dev,true);
        let pts=tickets(xs,self.h.bits());trial_sampling::ticket_weight(xs,self.h.bits());
        device_prefix::endpoints::add(pts,f,rev);finite_oracle::constant(pts,|t:(Atom<V,G>,Tape)|f(t)+rev(t),1);
    }

    // Neither side of the signed packet bound conditions on the match event.
    pub open spec fn log<I,X>(self,p:Prefix<S,V,I>,x:X,raw:Tape,g:PacketOracle<G,u64>,project:spec_fn(X)->Atom<V,G>,
        before:spec_fn(X)->Seq<query_driver::Call>)->Seq<query_driver::Call>{
        let z=project(x);
        before(x)+if (p.handoff)(z.0){pe::emitted(self.cfg.answers(g,z.0,z.1,self.h,raw))}else{Seq::empty()}
    }
    pub open spec fn ordered<I,X>(self,p:Prefix<S,V,I>,project:spec_fn(X)->Atom<V,G>,before:spec_fn(X)->Seq<query_driver::Call>)->bool{
        forall|x:X,raw:Tape,g:PacketOracle<G,u64>|raw.len()==self.h.bits() ==> witnessed(self.cfg.e,self.cfg.c,#[trigger]self.log(p,x,raw,g,project,before))
    }
    pub open spec fn envelope<X>(self,report:Assignment,prior:spec_fn(X)->Seq<query_driver::Call>)->bool{
        let sched=packet_instance::schedule(self.cfg,self.h);
        &&& report.counts.len()==10
        &&& forall|x:X,j:int|0<=j<7 ==> query_driver::calls(#[trigger]prior(x),packet_instance::port(j))+sched[j]<=#[trigger]report.counts[j]
        &&& forall|j:int|7<=j<10 ==> sched[j]==#[trigger]report.counts[j]
    }
    pub open spec fn controlled<I,X>(self,p:Prefix<S,V,I>,project:spec_fn(X)->Atom<V,G>,before:spec_fn(X)->Seq<query_driver::Call>,report:Assignment)->bool{
        forall|x:X,raw:Tape,g:PacketOracle<G,u64>|raw.len()==self.h.bits() ==> ({
            let log=#[trigger]self.log(p,x,raw,g,project,before);
            &&& query_driver::unique_lanes(log)
            &&& forall|i:int|0<=i<log.len() ==> query_driver::fits(#[trigger]log[i],self.cfg.e as nat,self.cfg.c as nat)
            &&& forall|j:int|0<=j<7 ==> query_driver::calls(log,packet_instance::port(j))<=#[trigger]report.counts[j]
        })
    }
    pub proof fn cumulative<I,X>(self,p:Prefix<S,V,I>,project:spec_fn(X)->Atom<V,G>,before:spec_fn(X)->Seq<query_driver::Call>,report:Assignment)
        requires self.ordered(p,project,before),self.envelope(report,before),ensures self.controlled(p,project,before,report),
    {
        assert forall|x:X,raw:Tape,g:PacketOracle<G,u64>|raw.len()==self.h.bits() implies ({
            let log=#[trigger]self.log(p,x,raw,g,project,before);
            &&& query_driver::unique_lanes(log)
            &&& forall|i:int|0<=i<log.len() ==> query_driver::fits(#[trigger]log[i],self.cfg.e as nat,self.cfg.c as nat)
            &&& forall|j:int|0<=j<7 ==> query_driver::calls(log,packet_instance::port(j))<=#[trigger]report.counts[j]
        }) by {
            let z=project(x);let log=self.log(p,x,raw,g,project,before);single_process(self.cfg.e,self.cfg.c,log);
            let qs=if (p.handoff)(z.0){pe::emitted(self.cfg.answers(g,z.0,z.1,self.h,raw))}else{Seq::empty()};
            packet_instance::uniform(self.cfg,g,z.0,z.1,self.h,raw);
            assert forall|j:int|0<=j<7 implies query_driver::calls(log,packet_instance::port(j))<=#[trigger]report.counts[j] by {
                let ch=packet_instance::port(j);let max=packet_instance::schedule(self.cfg,self.h)[j];
                appended_calls(before(x),qs,ch);assert(query_driver::calls(qs,ch)<=max);
                assert(query_driver::calls(before(x),ch)+max<=report.counts[j]);
            }
        }
    }
    pub open spec fn certified<I,X,Y>(self,p:Prefix<S,V,I>,dev:Own<S,I,V>,xs:Law<X>,px:spec_fn(X)->Atom<V,G>,ys:Law<Y>,py:spec_fn(Y)->Atom<V,G>,f:Assignment,r:Assignment,c:Assignment)->bool{
        let w=p.total()*weight(fair(self.h.bits()));
        let yes=self.runs(p,self.g0,xs,px,true)+self.runs(p,self.g1,ys,py,false);
        let no=self.runs(p,self.g0,xs,px,false)+self.runs(p,self.g1,ys,py,true);
        &&& same(issued(xs,px),self.bootstrap(p,dev)) && same(issued(ys,py),self.bootstrap(p,dev))
        &&& w>0 && c.counts.len()==10 && c.nums.len()==38 && f.covered_by(c) && r.covered_by(c)
        &&& signed(yes,no,w,reported(f.counts,f.nums),f.den) && signed(no,yes,w,reported(r.counts,r.nums),r.den)
    }
    pub open spec fn middle<I>(self,p:Prefix<S,V,I>,global:nat)->nat{
        let q=weight(fair(self.h.bits()));least(weight(p.setup())*q,global+q*p.bad())
    }
    pub proof fn transfer<I>(self,p:Prefix<S,V,I>,dev:Own<S,I,V>,global:nat)
        requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),
            self.full(p,dev,self.g0)<=self.full(p,dev,self.g1)+global && self.full(p,dev,self.g1)<=self.full(p,dev,self.g0)+global,
        ensures ({let x=self.matched(p,self.g0);let y=self.matched(p,self.g1);let w=weight(p.setup())*weight(fair(self.h.bits()));
            let e=self.middle(p,global); &&& x<=y+e && y<=x+e && guess(x,y,w)<=guess(y,x,w)+2*e && guess(y,x,w)<=guess(x,y,w)+2*e }),
    {
        let q=weight(fair(self.h.bits()));let stop=closed_mass(p,self.view,self.h);
        let x=self.matched(p,self.g0);let y=self.matched(p,self.g1);
        let a=self.full(p,dev,self.g0);let b=self.full(p,dev,self.g1);
        measured_application::observation(p,dev,true,self.world(self.g0),self.sampler(),self.view,self.h);
        measured_application::observation(p,dev,true,self.world(self.g1),self.sampler(),self.view,self.h);
        measured_application::source(p,dev,true,self.world(self.g0),self.sampler(),self.view,self.h);
        measured_application::source(p,dev,true,self.world(self.g1),self.sampler(),self.view,self.h);
        assert(x+stop<=a && a<=x+stop+q*p.bad());assert(y+stop<=b && b<=y+stop+q*p.bad());
    }
    pub open spec fn ready_to_run<I,X>(self,p:Prefix<S,V,I>,entropy:Law<X>,project:spec_fn(X)->Atom<V,G>)->bool{
        forall|i:int|0<=i<entropy.len() && (#[trigger]entropy[i]).1>0 && (p.handoff)(project(entropy[i].0).0)
            ==> project(entropy[i].0).1.words.len()>=self.h.rounds
    }
    pub proof fn complete<I,L,R,C,T,Machine:Gate<V,F,M=M,U=U,A=A,B=B>,P0:PacketPort<State=G>,P1:PacketPort<State=G>,
        I0:Issue<V,P0>,I1:Issue<V,P1>>(self,p:Prefix<S,V,I>,dev:Own<S,I,V>,reference:Own<S,I,V>,
        left:Plan<End<S,V>,L,State<M,G>,C,(u64,u64),F,U,A>,right:Plan<End<S,V>,R,State<M,G>,T,(u64,u64),F,U,A>,
        entropy0:Law<I0::Entropy>,entropy1:Law<I1::Entropy>,f:Assignment,r:Assignment,c:Assignment)
        requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
            self.cfg==Machine::config(),self.g0==P0::game(),self.g1==P1::game(),self.tied(),
            p.handoff==(|h:Seq<V>|Machine::handoff(h)),self.stopped()==(|h:Seq<V>|Machine::stopped(h)),
            left.arm.width==self.h.bits_per_round && right.arm.width==self.h.bits_per_round,
            left.arm.observer==self.view.bind() && right.arm.observer==self.view.bind(),
            left.arm.game==self.sampler() && right.arm.game==self.sampler(),
            left.arm.right==self.world(self.g0) && right.arm.right==self.world(self.g1),
            forall|k:nat|weight(p.setup())>0 && k<self.h.rounds ==> #[trigger]left.ready(p.setup(),k),
            forall|k:nat|weight(p.setup())>0 && k<self.h.rounds ==> #[trigger]right.ready(p.setup(),k),
            weight(p.setup())>0 ==> ({
                &&& self.h.rounds<=usize::MAX && self.h.bits_per_round<=usize::MAX && self.h.bits()<=usize::MAX
                &&& self.ready_to_run(p,entropy0,|x|I0::projection(x)) && self.ready_to_run(p,entropy1,|x|I1::projection(x))
                &&& self.ordered(p,|x|I0::projection(x),|x|I0::earlier(x)) && self.ordered(p,|x|I1::projection(x),|x|I1::earlier(x))
                &&& self.envelope(f,|x|I0::earlier(x)) && self.envelope(f,|x|I1::earlier(x))
                &&& self.envelope(r,|x|I0::earlier(x)) && self.envelope(r,|x|I1::earlier(x))
                &&& self.certified(p,dev,entropy0,|x|I0::projection(x),entropy1,|x|I1::projection(x),f,r,c)
            }),
        ensures ({let q=finite_oracle::power(2,self.h.bits());let w=p.total()*q;
            let live=experiment(p,dev,left.arm.left,left.arm.source,self.view,self.h);
            let ideal=experiment(p,reference,right.arm.left,right.arm.source,self.view,self.h);
            let x=accept(self.view,live);let y=accept(self.view,ideal);let global=if weight(p.setup())==0{0nat}else{epsilon(w,reported(c.counts,c.nums),c.den)};
            let tail=if weight(p.setup())>0{left.limit(p.setup(),self.h.rounds)+self.middle(p,global)+right.limit(p.setup(),self.h.rounds)}else{0nat};
            let cost=least(w,q*p.bad()+tail);
            &&& weight(live)==w && weight(ideal)==w && x<=w && y<=w
            &&& x<=y+cost && y<=x+cost && guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost
            &&& weight(p.setup())>0 ==> (self.controlled(p,|x|I0::projection(x),|x|I0::earlier(x),f) && self.controlled(p,|x|I1::projection(x),|x|I1::earlier(x),f)
                && self.controlled(p,|x|I0::projection(x),|x|I0::earlier(x),r) && self.controlled(p,|x|I1::projection(x),|x|I1::earlier(x),r))
            &&& self.middle(p,global)<=weight(p.setup())*q && self.middle(p,global)<=global+q*p.bad() }),
    {
        fair_support(self.h.bits());let q=weight(fair(self.h.bits()));let w=p.total()*q;
        let global=if weight(p.setup())==0{0nat}else{epsilon(w,reported(c.counts,c.nums),c.den)};let e=self.middle(p,global);
        if weight(p.setup())>0{
            self.cumulative(p,|x|I0::projection(x),|x|I0::earlier(x),f);self.cumulative(p,|x|I1::projection(x),|x|I1::earlier(x),f);
            self.cumulative(p,|x|I0::projection(x),|x|I0::earlier(x),r);self.cumulative(p,|x|I1::projection(x),|x|I1::earlier(x),r);
            let xs=issued(entropy0,|x|I0::projection(x)); let ys=issued(entropy1,|x|I1::projection(x));
            self.from_entropy(p,self.g0,entropy0,|x|I0::projection(x),false);self.from_entropy(p,self.g0,entropy0,|x|I0::projection(x),true);
            self.from_entropy(p,self.g1,entropy1,|x|I1::projection(x),false);self.from_entropy(p,self.g1,entropy1,|x|I1::projection(x),true);
            self.identification(p,dev,self.g0,xs);self.identification(p,dev,self.g1,ys);
            let a=self.full(p,dev,self.g0);let b=self.full(p,dev,self.g1);
            assert(self.votes(p,self.g0,xs,true)+self.votes(p,self.g1,ys,false)==guess(a,b,w));
            assert(self.votes(p,self.g0,xs,false)+self.votes(p,self.g1,ys,true)==guess(b,a,w));
            checked_packet_expression::bound(f,r,c,a,b,w);
            self.transfer(p,dev,global);
            let common=trials(self.sampler(),self.view.bind(),self.h,p.setup());let one=|_:Trial<State<M,G>,(u64,u64),Visible<F>,U,A>|1nat;
            let make=|z:(End<S,V>,Tape)|sample(self.sampler(),self.view.bind(),self.h,z.0,z.1);
            let pts=tickets(p.setup(),self.h.bits());weighted_push(pts,make,one);finite_oracle::constant(common,one,1);
            finite_oracle::constant(pts,|z:(End<S,V>,Tape)|one(make(z)),1);trial_sampling::ticket_weight(p.setup(),self.h.bits());
            assert(weight(common)==weight(p.setup())*q);
        }
        measured_application::complete(p,dev,reference,self.view,left,right,pe::prepare(self.cfg.plan),pe::finish(self.cfg.publish),
            pe::lift(packet_reduction::stream(self.g0)),pe::lift(packet_reduction::stream(self.g1)),self.h.rounds,e);
    }
}
} }
