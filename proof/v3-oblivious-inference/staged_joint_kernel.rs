//! Local transition certificates for the staged FIFO under one online simulator.
use crate::{isolated_application as app,joint as j,read_risk as risk,receipt_time_profile as receipt,
    staged_joint_view as v,staged_receipt_gate as gate,mailbox_pipe as fifo};
use vstd::prelude::*;

verus! {

pub type Req=v::Request<Seq<u8>>;
pub type Machine<R,M,F>=(receipt::Ideal<R>,receipt::Sim<M>,F);
pub type Additional= (Seq<gate::WriterCut>,fifo::Return,Seq<j::PrivateReply>,Seq<j::PrivateReply>);
pub type Details<F,A,O>=spec_fn(F,Req,A,receipt::View<O>,Seq<j::PrivateReply>)->(F,Additional);

// All protected fresh randomness can be carried by a private seed stream in F.
// The fixed right tree below contains simulator coins only. Its branch masses
// depend only on earlier simulator-coin indices. The ideal core itself enforces
// the one-shot qualified bit and receipt stamp before the public publisher.
pub open spec fn causal<R,M,F,A,O,T,K>(drive:receipt::Drive<M,A,T,O>,
    receiver:receipt::Receiver<R,A,O,K>,eval:app::Eval<K>,done:app::Finish<K>,owner:j::Address,
    seed:spec_fn(F)->K,details:Details<F,A,O>)
    ->v::Driver<Machine<R,M,F>,Seq<u8>,A,T,receipt::View<O>> {
    |s:Machine<R,M,F>,u:Req,a:A,c:T| {
        let core=receipt::simulator(drive,receiver,eval,done,owner)((s.0,s.1),u.0,a,(seed(s.2),c));
        let (f,d)=details(s.2,u,a,core.1,core.2);
        ((core.0.0,core.0.1,f),v::Delivery{cuts:d.0,result:d.1,public:core.1,
            before:core.2+d.2,after:d.3})
    }
}

// The protected extension cannot change the simulator state or the public
// output on this step. Future private behavior may influence authorized releases.
pub proof fn public_core<R,M,F,A,O,T,K>(drive:receipt::Drive<M,A,T,O>,
    receiver:receipt::Receiver<R,A,O,K>,eval:app::Eval<K>,done:app::Finish<K>,owner:j::Address,
    seed:spec_fn(F)->K,details:Details<F,A,O>,s:Machine<R,M,F>,u:Req,a:A,c:T)
    ensures ({
        let x=causal(drive,receiver,eval,done,owner,seed,details)(s,u,a,c);
        let y=receipt::simulator(drive,receiver,eval,done,owner)((s.0,s.1),u.0,a,(seed(s.2),c));
        &&& x.0.0==y.0.0 && x.0.1==y.0.1 && x.1.public==y.1
        &&& y.2.is_prefix_of(x.1.before)
    })
{
    let y=receipt::simulator(drive,receiver,eval,done,owner)((s.0,s.1),u.0,a,(seed(s.2),c));
    assert(y.2.is_prefix_of(y.2+details(s.2,u,a,y.1,y.2).1.2));
}

pub type Rel<M>=risk::MatchedStates<v::State<M>,v::State<M>>;
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
pub struct Model<M,U,A,C,T,P> {
    pub owner:j::Address,pub render:v::Render,
    pub l:v::Driver<M,U,A,C,P>,pub r:v::Driver<M,U,A,T,P>,
    pub lt:risk::Tree<C>,pub rt:risk::Tree<T>,
    pub allow:spec_fn(v::Request<U>,A)->bool,pub rel:Rel<M>,
}
pub type Budget<M> = spec_fn(v::State<M>,v::State<M>,risk::Node,risk::Node,real)->bool;
pub open spec fn delivery_support<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,after:Budget<M>,es:Seq<risk::MatchEdge>)->bool {
    let m=es.len();let w=|k:nat|es[k as int].mass;
    let li=|k:nat|es[k as int].left;let ri=|k:nat|es[k as int].right;
    &&& forall|k:nat|k<(z.lt.arity)(i)==>risk::projected_mass(m,w,li,k)<=#[trigger] (z.lt.mass)(i,k)
    &&& forall|k:nat|k<(z.rt.arity)(j)==>risk::projected_mass(m,w,ri,k)<=#[trigger] (z.rt.mass)(j,k)
    &&& forall|k:nat|k<m ==> {
        let e=#[trigger] es[k as int];let x=(z.lt.coin)(i,e.left);let y=(z.rt.coin)(j,e.right);
        let d=(z.l)(s.machine,u,a,x).1;let f=(z.r)(t.machine,u,a,y).1;
        &&& e.mass>=0real && e.left<(z.lt.arity)(i) && e.right<(z.rt.arity)(j)
        &&& e.mass>0real ==> {
            &&& s.pos<=s.body.len() && t.pos<=t.body.len()
            &&& d.public==f.public && d.before==f.before && d.after==f.after
            &&& v::sampled_match(s,t,d,f,v::selected(z.owner,u))
            &&& after(v::world(z.owner,z.l,z.render)(s,u,a,x).0,
                v::world(z.owner,z.r,z.render)(t,u,a,y).0,i.push(e.left),j.push(e.right),e.next)
        }
    }
}
pub open spec fn delivery_edges<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,err:real,after:Budget<M>,es:Seq<risk::MatchEdge>)->bool {
    let w=|k:nat| es[k as int].mass;
    delivery_support(z,s,t,i,j,u,a,after,es) &&
        1real-risk::avg(es.len(),w,|k:nat|1real-es[k as int].next)<=err
}

pub open spec fn edges<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,err:real,es:Seq<risk::MatchEdge>)->bool {
    delivery_edges(z,s,t,i,j,u,a,err,risk::preserves(z.rel),es)
}
pub open spec fn local<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,err:real)->bool {
    forall|s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node| #[trigger] (z.rel)(s,t,i,j) ==>
        (((z.lt.arity)(i)==0 && (z.rt.arity)(j)==0) ||
        ((z.lt.arity)(i)>0 && (z.rt.arity)(j)>0 && forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a)
            ==> exists|es:Seq<risk::MatchEdge>| #[trigger] edges(z,s,t,i,j,u,a,err,es)))
}

pub proof fn delivery_move<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,err:real,after:Budget<M>,es:Seq<risk::MatchEdge>)
    requires delivery_edges(z,s,t,i,j,u,a,err,after,es),
    ensures risk::move_credit(v::world(z.owner,z.l,z.render),v::world(z.owner,z.r,z.render),
        z.lt,z.rt,s,t,i,j,u,a,err,after,es),
{
    let l=v::world(z.owner,z.l,z.render);let r=v::world(z.owner,z.r,z.render);
    assert forall|k:nat|k<es.len() implies {
        let e=#[trigger] es[k as int];let x=l(s,u,a,(z.lt.coin)(i,e.left));let y=r(t,u,a,(z.rt.coin)(j,e.right));
        &&& e.mass>=0real && e.left<(z.lt.arity)(i) && e.right<(z.rt.arity)(j)
        &&& e.mass>0real ==> x.1==y.1 && x.2==y.2 && after(x.0,y.0,i.push(e.left),j.push(e.right),e.next)
    } by {
        let e=es[k as int];if e.mass>0real {
            let d=(z.l)(s.machine,u,a,(z.lt.coin)(i,e.left)).1;
            let f=(z.r)(t.machine,u,a,(z.rt.coin)(j,e.right)).1;
            v::sample_agrees(s,t,d,f,v::selected(z.owner,u));
        }
    }
}

pub proof fn one_move<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,err:real,es:Seq<risk::MatchEdge>)
    requires edges(z,s,t,i,j,u,a,err,es),
    ensures risk::move_credit(v::world(z.owner,z.l,z.render),v::world(z.owner,z.r,z.render),
        z.lt,z.rt,s,t,i,j,u,a,err,risk::preserves(z.rel),es),
{
    delivery_move(z,s,t,i,j,u,a,err,risk::preserves(z.rel),es);
}

pub proof fn all_games<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,err:real,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,d:nat,h:j::History<P>,g:risk::Game<P,v::Request<U>,A>)
    requires local(z,err),0real<=err<=1real,(z.rel)(s,t,i,j),risk::allowed_game(g,z.allow),
        risk::bounded_kernel(z.lt,i,d),risk::bounded_kernel(z.rt,j,d),
    ensures ({
        let x=risk::rate(v::world(z.owner,z.l,z.render),g,z.lt,s,h,i,d);
        let y=risk::rate(v::world(z.owner,z.r,z.render),g,z.rt,t,h,j,d);
        let limit=1real-risk::survival(d,err);-limit<=x-y<=limit
    }),
{
    let l=v::world(z.owner,z.l,z.render);let r=v::world(z.owner,z.r,z.render);
    assert forall|ss:v::State<M>,tt:v::State<M>,ii:risk::Node,jj:risk::Node| #[trigger] (z.rel)(ss,tt,ii,jj)
        implies (((z.lt.arity)(ii)==0 && (z.rt.arity)(jj)==0) ||
         ((z.lt.arity)(ii)>0 && (z.rt.arity)(jj)>0 && forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) ==>
            exists|es:Seq<risk::MatchEdge>| #[trigger] risk::move_credit(l,r,z.lt,z.rt,ss,tt,ii,jj,u,a,err,risk::preserves(z.rel),es))) by {
        if (z.lt.arity)(ii)>0 {
            assert forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) implies
                exists|es:Seq<risk::MatchEdge>| #[trigger] risk::move_credit(l,r,z.lt,z.rt,ss,tt,ii,jj,u,a,err,risk::preserves(z.rel),es) by {
                let es=choose|es:Seq<risk::MatchEdge>|edges(z,ss,tt,ii,jj,u,a,err,es);
                one_move(z,ss,tt,ii,jj,u,a,err,es);
            }
        }
    }
    risk::invariant_certificate(l,r,z.lt,z.rt,z.allow,z.rel,err,s,t,i,j,d);
    risk::bounded_reached(l,g,z.lt,s,h,i,d);risk::bounded_reached(r,g,z.rt,t,h,j,d);
    risk::all_strategy_bound(l,r,z.lt,z.rt,s,t,i,j,h,z.allow,d,1real-risk::survival(d,err),g);
}

// The same drive, trusted receiver, simulator-coin law and private stage
// implementation serve all supported adaptive games and enrolled private
// initial states. Local transport witnesses can depend on the paired private
// states and the requested operation. They are proof data only.
pub proof fn receipt_simulator_bound<R,M,F,A,O,C,T,K>(
    z:Model<Machine<R,M,F>,Seq<u8>,A,C,T,receipt::View<O>>,
    drive:receipt::Drive<M,A,T,O>,receiver:receipt::Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,seed:spec_fn(F)->K,details:Details<F,A,O>,
    err:real,s:v::State<Machine<R,M,F>>,t:v::State<Machine<R,M,F>>,
    initial:M,d:nat,g:risk::Game<receipt::View<O>,Req,A>)
    requires z.r==causal(drive,receiver,eval,done,z.owner,seed,details),local(z,err),
        t.machine.1==(receipt::Sim{core:app::Sim{machine:initial,bit:None,closed:false},seen:None}),
        0real<=err<=1real,(z.rel)(s,t,seq![],seq![]),risk::allowed_game(g,z.allow),
        risk::bounded_kernel(z.lt,seq![],d),risk::bounded_kernel(z.rt,seq![],d),
    ensures ({
        let ideal=v::world(z.owner,causal(drive,receiver,eval,done,z.owner,seed,details),z.render);
        let x=risk::rate(v::world(z.owner,z.l,z.render),g,z.lt,s,seq![],seq![],d);
        let y=risk::rate(ideal,g,z.rt,t,seq![],seq![],d);let limit=1real-risk::survival(d,err);
        -limit<=x-y<=limit
    }),
{
    all_games(z,err,s,t,seq![],seq![],d,seq![],g);
}


// The sum of edge masses is enough when every matched successor has at
// most the same remaining budget. Zero-mass edges can carry any value.
proof fn retained_floor(es:Seq<risk::MatchEdge>,n:nat,future:real)
    requires n<=es.len(), forall|k:nat| k<n ==> {
        let edge=#[trigger] es[k as int]; edge.mass>=0real && (edge.mass>0real ==> edge.next<=future)
    },
    ensures ({
        let w=|k:nat| es[k as int].mass;
        risk::avg(n,w,|k:nat|1real-es[k as int].next)>=risk::sum(n,w)*(1real-future)
    }),
    decreases n,
{
    if n>0 {
        let last=(n-1) as nat;
        retained_floor(es,last,future);
        let edge=es[last as int];
        assert(edge.mass*(1real-edge.next)>=edge.mass*(1real-future)) by(nonlinear_arith)
            requires edge.mass>=0real, edge.mass>0real ==> edge.next<=future;
        let w=|k:nat| es[k as int].mass;
        assert((risk::sum(last,w)+edge.mass)*(1real-future)==
            risk::sum(last,w)*(1real-future)+edge.mass*(1real-future)) by(nonlinear_arith);
    }
}

// A fully matched wait preserves its outstanding budget. At the one risky
// transition, the unmatched mass spends the budget and matched paths must
// carry zero remaining risk. The successor relation determines which
// operations can still encounter the gate.
pub proof fn gate_move<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,e:real,spend:bool,b:Budget<M>,es:Seq<risk::MatchEdge>)
    requires 0real<=e<=1real,delivery_support(z,s,t,i,j,u,a,b,es),
        risk::sum(es.len(),|k:nat|es[k as int].mass)>=(if spend {1real-e} else {1real}),
        forall|k:nat|k<es.len() && (#[trigger] es[k as int]).mass>0real ==>
            es[k as int].next<=(if spend {0real} else {e}),
    ensures delivery_edges(z,s,t,i,j,u,a,e,b,es),
{
    let future=if spend {0real} else {e};
    let w=|k:nat| es[k as int].mass;
    retained_floor(es,es.len(),future);
    let mass=risk::sum(es.len(),w);
    assert(mass*(1real-future)>=1real-e) by(nonlinear_arith)
        requires 0real<=e<=1real, future==(if spend {0real} else {e}),
            mass>=(if spend {1real-e} else {1real});
}

// Only paired terminal successors can retire their entire remaining budget.
proof fn mixed_floor(es:Seq<risk::MatchEdge>,terminal:spec_fn(nat)->bool,n:nat,future:real)
    requires n<=es.len(), forall|k:nat| k<n ==> {
        let edge=#[trigger] es[k as int]; edge.mass>=0real &&
            (edge.mass>0real ==> edge.next<=(if terminal(k) {0real} else {future}))
    },
    ensures ({
        let w=|k:nat| es[k as int].mass;
        let live=|k:nat| if terminal(k) {0real} else {w(k)};
        risk::avg(n,w,|k:nat|1real-es[k as int].next)>=risk::sum(n,w)-risk::sum(n,live)*future
    }),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        mixed_floor(es,terminal,k,future);
        let edge=es[k as int];
        let w=|k:nat| es[k as int].mass;
        let live=|k:nat| if terminal(k) {0real} else {w(k)};
        assert(edge.mass*(1real-edge.next)>=edge.mass-live(k)*future) by(nonlinear_arith)
            requires edge.mass>=0real, live(k)==(if terminal(k) {0real} else {edge.mass}),
                edge.mass>0real ==> edge.next<=(if terminal(k) {0real} else {future});
        assert((risk::sum(k,live)+live(k))*future==risk::sum(k,live)*future+live(k)*future)
            by(nonlinear_arith);
    }
}

pub open spec fn ended<C,T>(lt:risk::Tree<C>,rt:risk::Tree<T>,i:risk::Node,j:risk::Node,
    edge:risk::MatchEdge)->bool {
    (lt.arity)(i.push(edge.left))==0 && (rt.arity)(j.push(edge.right))==0
}

// A common continuation budget may be reused after every adaptive action
// if the current unmatched mass plus the risk on continuing pairs fits it.
pub proof fn mixed_move<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,e:real,future:real,b:Budget<M>,es:Seq<risk::MatchEdge>)
    requires 0real<=future<=1real,delivery_support(z,s,t,i,j,u,a,b,es),
        forall|k:nat| k<es.len() && (#[trigger] es[k as int]).mass>0real ==>
            es[k as int].next<=(if ended(z.lt,z.rt,i,j,es[k as int]) {0real} else {future}),
        1real-risk::sum(es.len(),|k:nat|es[k as int].mass)
            +risk::sum(es.len(),|k:nat|if ended(z.lt,z.rt,i,j,es[k as int]) {0real}
                else {es[k as int].mass})*future<=e,
    ensures delivery_edges(z,s,t,i,j,u,a,e,b,es),
{
    let terminal=|k:nat| ended(z.lt,z.rt,i,j,es[k as int]);
    mixed_floor(es,terminal,es.len(),future);
    let w=|k:nat| es[k as int].mass;
    assert((|k:nat|if terminal(k) {0real} else {w(k)}) =~=
        (|k:nat|if ended(z.lt,z.rt,i,j,es[k as int]) {0real} else {es[k as int].mass}));
}

// Each matched successor can carry its own remaining advantage budget. A
// terminal pair or a unit budget needs no successor certificate.
pub open spec fn inductive<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,b:Budget<M>)->bool {
    forall|s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node,e:real| #[trigger] b(s,t,i,j,e) ==>
        e>=0real && (e>=1real || ((z.lt.arity)(i)==0 && (z.rt.arity)(j)==0) ||
        ((z.lt.arity)(i)>0 && (z.rt.arity)(j)>0 &&
            forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) ==>
                exists|es:Seq<risk::MatchEdge>| #[trigger] delivery_edges(z,s,t,i,j,u,a,e,b,es)))
}

// At paired leaves all remaining observations have ended. At continuing
// pairs require a common invariant and reuse the same application budget.
pub open spec fn recurring_budget<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,e:real)->Budget<M> {
    |s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node,q:real|
        if (z.lt.arity)(i)==0 && (z.rt.arity)(j)==0 {q==0real}
        else {q==e && (z.rel)(s,t,i,j)}
}

pub open spec fn recurring_step<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,s:v::State<M>,t:v::State<M>,
    i:risk::Node,j:risk::Node,u:v::Request<U>,a:A,e:real,es:Seq<risk::MatchEdge>)->bool {
    delivery_support(z,s,t,i,j,u,a,recurring_budget(z,e),es) &&
        1real-risk::sum(es.len(),|k:nat|es[k as int].mass)
            +risk::sum(es.len(),|k:nat|if ended(z.lt,z.rt,i,j,es[k as int]) {0real}
                else {es[k as int].mass})*e<=e
}

pub proof fn recurring_induction<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,e:real)
    requires 0real<=e<=1real,
        forall|s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node| #[trigger] (z.rel)(s,t,i,j) ==>
            (((z.lt.arity)(i)==0 && (z.rt.arity)(j)==0) ||
            ((z.lt.arity)(i)>0 && (z.rt.arity)(j)>0 &&
                forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) ==>
                    exists|es:Seq<risk::MatchEdge>| #[trigger] recurring_step(z,s,t,i,j,u,a,e,es))),
    ensures inductive(z,recurring_budget(z,e)),
{
    let b=recurring_budget(z,e);
    assert forall|s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node,q:real|
        #[trigger] b(s,t,i,j,q) implies q>=0real && (q>=1real ||
            ((z.lt.arity)(i)==0 && (z.rt.arity)(j)==0) ||
            ((z.lt.arity)(i)>0 && (z.rt.arity)(j)>0 &&
                forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) ==>
                    exists|es:Seq<risk::MatchEdge>| #[trigger] delivery_edges(z,s,t,i,j,u,a,q,b,es))) by {
        if (z.lt.arity)(i)>0 || (z.rt.arity)(j)>0 {
            assert forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) implies
                exists|es:Seq<risk::MatchEdge>| #[trigger] delivery_edges(z,s,t,i,j,u,a,q,b,es) by {
                let es=choose|es:Seq<risk::MatchEdge>| recurring_step(z,s,t,i,j,u,a,e,es);
                mixed_move(z,s,t,i,j,u,a,e,e,b,es);
            }
        }
    }
}

proof fn unroll_budget<M,U,A,C,T,P>(z:Model<M,U,A,C,T,P>,b:Budget<M>,
    s:v::State<M>,t:v::State<M>,i:risk::Node,j:risk::Node,e:real,d:nat)
    requires inductive(z,b),b(s,t,i,j,e),
    ensures risk::strategy_certificate(v::world(z.owner,z.l,z.render),v::world(z.owner,z.r,z.render),
        z.lt,z.rt,z.allow,d)(s,t,i,j,e),
    decreases d,
{
    let l=v::world(z.owner,z.l,z.render); let r=v::world(z.owner,z.r,z.render);
    reveal_with_fuel(risk::strategy_certificate,2);
    if d>0 && e<1real && (z.lt.arity)(i)>0 {
        let next=risk::strategy_certificate(l,r,z.lt,z.rt,z.allow,(d-1) as nat);
        assert forall|u:v::Request<U>,a:A| #[trigger] (z.allow)(u,a) implies
            exists|es:Seq<risk::MatchEdge>| #[trigger] risk::move_credit(l,r,z.lt,z.rt,s,t,i,j,u,a,e,next,es) by {
            let es=choose|es:Seq<risk::MatchEdge>| delivery_edges(z,s,t,i,j,u,a,e,b,es);
            delivery_move(z,s,t,i,j,u,a,e,b,es);
            assert forall|k:nat| k<es.len() implies {
                let edge=#[trigger] es[k as int];
                let x=l(s,u,a,(z.lt.coin)(i,edge.left));let y=r(t,u,a,(z.rt.coin)(j,edge.right));
                &&& edge.mass>=0real && edge.left<(z.lt.arity)(i) && edge.right<(z.rt.arity)(j)
                &&& edge.mass>0real ==> x.1==y.1 && x.2==y.2 &&
                    next(x.0,y.0,i.push(edge.left),j.push(edge.right),edge.next)
            } by {
                let edge=es[k as int];
                if edge.mass>0real {
                    let x=l(s,u,a,(z.lt.coin)(i,edge.left));let y=r(t,u,a,(z.rt.coin)(j,edge.right));
                    unroll_budget(z,b,x.0,y.0,i.push(edge.left),j.push(edge.right),edge.next,(d-1) as nat);
                }
            }
            assert(risk::move_credit(l,r,z.lt,z.rt,s,t,i,j,u,a,e,next,es));
        }
    }
}

// The same budget relation works at every finite stopping horizon. Only
// reached branches need probability laws, and simulation coins stay private.
pub proof fn receipt_budget_bound<R,M,F,A,O,C,T,K>(
    z:Model<Machine<R,M,F>,Seq<u8>,A,C,T,receipt::View<O>>,
    drive:receipt::Drive<M,A,T,O>,receiver:receipt::Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,seed:spec_fn(F)->K,details:Details<F,A,O>,
    b:Budget<Machine<R,M,F>>,e:real,s:v::State<Machine<R,M,F>>,t:v::State<Machine<R,M,F>>,
    initial:M,d:nat,g:risk::Game<receipt::View<O>,Req,A>)
    requires z.r==causal(drive,receiver,eval,done,z.owner,seed,details),inductive(z,b),
        t.machine.1==(receipt::Sim{core:app::Sim{machine:initial,bit:None,closed:false},seen:None}),
        b(s,t,seq![],seq![],e),risk::allowed_game(g,z.allow),
        risk::reached_law(v::world(z.owner,z.l,z.render),g,z.lt,s,seq![],seq![],d),
        risk::reached_law(v::world(z.owner,z.r,z.render),g,z.rt,t,seq![],seq![],d),
    ensures ({
        let ideal=v::world(z.owner,causal(drive,receiver,eval,done,z.owner,seed,details),z.render);
        let x=risk::rate(v::world(z.owner,z.l,z.render),g,z.lt,s,seq![],seq![],d);
        let y=risk::rate(ideal,g,z.rt,t,seq![],seq![],d);
        -e<=x-y<=e
    }),
{
    unroll_budget(z,b,s,t,seq![],seq![],e,d);
    risk::all_strategy_bound(v::world(z.owner,z.l,z.render),v::world(z.owner,z.r,z.render),
        z.lt,z.rt,s,t,seq![],seq![],seq![],z.allow,d,e,g);
}

pub proof fn eventual_receipt_bound<R,M,F,A,O,C,T,K>(
    z:Model<Machine<R,M,F>,Seq<u8>,A,C,T,receipt::View<O>>,
    drive:receipt::Drive<M,A,T,O>,receiver:receipt::Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,seed:spec_fn(F)->K,details:Details<F,A,O>,
    b:Budget<Machine<R,M,F>>,e:real,s:v::State<Machine<R,M,F>>,t:v::State<Machine<R,M,F>>,
    initial:M,p:real,q:real,g:risk::Game<receipt::View<O>,Req,A>)
    requires z.r==causal(drive,receiver,eval,done,z.owner,seed,details),inductive(z,b),
        t.machine.1==(receipt::Sim{core:app::Sim{machine:initial,bit:None,closed:false},seen:None}),
        b(s,t,seq![],seq![],e),risk::allowed_game(g,z.allow),
        forall|d:nat| #[trigger] risk::reached_law(v::world(z.owner,z.l,z.render),risk::at_stop(g),z.lt,s,seq![],seq![],d),
        forall|d:nat| #[trigger] risk::reached_law(v::world(z.owner,z.r,z.render),risk::at_stop(g),z.rt,t,seq![],seq![],d),
        risk::supremum(|d:nat|risk::rate(v::world(z.owner,z.l,z.render),risk::at_stop(g),z.lt,s,seq![],seq![],d),p),
        risk::supremum(|d:nat|risk::rate(v::world(z.owner,z.r,z.render),risk::at_stop(g),z.rt,t,seq![],seq![],d),q),
    ensures -e<=p-q<=e,
{
    let game=risk::at_stop(g);
    let l=v::world(z.owner,z.l,z.render);let r=v::world(z.owner,z.r,z.render);
    let x=|d:nat|risk::rate(l,game,z.lt,s,seq![],seq![],d);
    let y=|d:nat|risk::rate(r,game,z.rt,t,seq![],seq![],d);
    assert forall|d:nat| -e<=#[trigger] x(d)-y(d)<=e by {
        receipt_budget_bound(z,drive,receiver,eval,done,seed,details,b,e,s,t,initial,d,game);
    }
    risk::supremum_gap(x,y,p,q,e);
}

} // verus!
