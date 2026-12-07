//! The same routing program for two packet challengers and every adaptive cut.
use super::*;
use confined_boundary::receipt_channel_hybrid::guess;
use shared_bit::{accepts, identical_law, passes, Finish};

verus! {

// Queries and answers have logical views. For example, the public contents
// of a returned byte vector do not reveal its allocator metadata. Any visible
// timing or other leakage must also be represented in the chosen view.
pub trait PacketDevice: Sized {
    type State;
    type Command;
    type Result;
    type Query;
    type Answer;
    spec fn query(command:Self::Command)->Self::Query;
    spec fn answer(result:Self::Result)->Self::Answer;
    spec fn state(&self)->Self::State;
    spec fn calls(&self)->nat;
    spec fn transition(state:Self::State,q:Self::Query)->(Self::State,Self::Answer);
    fn dispatch(&mut self, command:Self::Command)->(result:Self::Result)
        ensures (final(self).state(),Self::answer(result))==Self::transition(old(self).state(),Self::query(command)),
                final(self).calls()==old(self).calls()+1;
}
pub type GS<G> = <G as PacketDevice>::State;
pub type Q<G> = <G as PacketDevice>::Query;
pub type Out<G> = <G as PacketDevice>::Answer;

// The route tag is internal. The environment receives the already specified
// public observation and the honest client's separately addressed events.
pub enum Route<H,Q,L> { Responder(H), Packet(Q), Local(L) }
pub open spec fn routed<P:PublicPort,G:PacketDevice,L>(p:R<P>,g:GS<G>,op:Route<H<P>,Q<G>,L>)
    -> (R<P>,GS<G>,Route<V<P>,Out<G>,L>,nat,nat) {
    match op {
        Route::Responder(h) => {
            let (next,v,k)=activation::<P>(p,h);
            (next,g,Route::Responder(v),k,0)
        },
        Route::Packet(q) => {
            let (next,v)=G::transition(g,q);
            (p,next,Route::Packet(v),0,1)
        },
        Route::Local(x) => (p,g,Route::Local(x),0,0),
    }
}

pub open spec fn command<P:PublicPort,G:PacketDevice,L>(op:Route<H<P>,G::Command,L>)->Route<H<P>,Q<G>,L> {
    match op {
        Route::Responder(h)=>Route::Responder(h), Route::Packet(q)=>Route::Packet(G::query(q)),
        Route::Local(x)=>Route::Local(x),
    }
}
pub open spec fn answer<P:PublicPort,G:PacketDevice,L>(op:Route<V<P>,G::Result,L>)->Route<V<P>,Out<G>,L> {
    match op {
        Route::Responder(v)=>Route::Responder(v), Route::Packet(o)=>Route::Packet(G::answer(o)),
        Route::Local(x)=>Route::Local(x),
    }
}

pub fn route<P:PublicPort,G:PacketDevice,L>(p:&mut P,g:&mut G,op:Route<H<P>,G::Command,L>)
    -> (result:Route<V<P>,G::Result,L>)
    ensures ({
        let (np,ng,reply,pc,gc)=routed::<P,G,L>(old(p).state(),old(g).state(),command::<P,G,L>(op));
        &&& final(p).state()==np && final(g).state()==ng && answer::<P,G,L>(result)==reply
        &&& final(p).calls()==old(p).calls()+pc && final(g).calls()==old(g).calls()+gc
    })
{
    match op {
        Route::Responder(h) => Route::Responder(forward::activate(p,h)),
        Route::Packet(q) => Route::Packet(g.dispatch(q)),
        Route::Local(x) => Route::Local(x),
    }
}

pub type Delivery<M,V> = (M,V,Seq<PrivateReply>);
pub enum Plan<M,V,B,Q> { Local(Delivery<M,V>), Query(B,Q) }
pub type PlanStep<P,G,M,U,A,D,B> = spec_fn(M,U,A,D)->Plan<M,V<P>,B,Q<G>>;
pub type GameLocal<G,M> = (M,GS<G>,nat);
pub type GameTrial<P,G,M,D,U,A> = Trial<State<P,GameLocal<G,M>>,D,V<P>,U,Move<P,A>>;

pub open spec fn packet_app<P:PublicPort,G:PacketDevice,M,U,A,D,B>(plan:PlanStep<P,G,M,U,A,D,B>,
    finish:Finish<B,Out<G>,M,V<P>>) -> App<P,GameLocal<G,M>,D,U,A> {
    |s:(R<P>,GameLocal<G,M>),u:U,a:A,d:D| {
        let (r,(m,g,calls))=s;
        match plan(m,u,a,d) {
            Plan::Local((next,v,private)) => ((r,(next,g,calls)),v,private),
            Plan::Query(b,q) => {
                let (ng,answer)=G::transition(g,q);
                let (next,v,private)=finish(b,answer);
                ((r,(next,ng,calls+1)),v,private)
            },
        }
    }
}

pub open spec fn packet_observe<P:PublicPort,G:PacketDevice,M>(learn:Observe<P,M>) -> Observe<P,GameLocal<G,M>> {
    |s:GameLocal<G,M>,h:H<P>,v:V<P>| (learn(s.0,h,v),s.1,s.2)
}
pub open spec fn ideal_observe<P:PublicPort,F,M>(learn:Observe<P,M>) -> Observe<P,(F,M)> {
    |s:(F,M),h:H<P>,v:V<P>| (s.0,learn(s.1,h,v))
}

// One executable-route operation per activated cut. A local completion
// needs neither device. A silent/refused query still uses the selected port.
pub enum Kind { Responder, Packet, Local }
pub type Audited<P,G,M> = (State<P,GameLocal<G,M>>,History<V<P>>,Seq<Kind>);
pub open spec fn walk<P:PublicPort,G:PacketDevice,M,U,A,D,B>(
    notify:Notify<P>,learn:Observe<P,M>,plan:PlanStep<P,G,M,U,A,D,B>,finish:Finish<B,Out<G>,M,V<P>>,
    env:Env<V<P>,U>,host:Host<V<P>,Move<P,A>>,state:State<P,GameLocal<G,M>>,h:History<V<P>>,tape:Seq<D>,
) -> Audited<P,G,M>
    decreases tape.len(),
{
    if tape.len()==0 { (state,h,Seq::empty()) } else {
        match env(h) {
            None => (state,h,Seq::empty()),
            Some(cmd) => {
                let (r,(m,g,gc),pc)=state;
                let (s,v,private,kind)=match host(host_history(h),cmd.1) {
                    Action::Handshake(q) => {
                        let (nr,ng,o,i,j)=routed::<P,G,()>(r,g,Route::Responder(q));
                        let v=o->Responder_0;
                        ((nr,(learn(m,q,v),ng,gc+j),pc+i),v,connections::<P>(notify,r,q,nr,v),Kind::Responder)
                    },
                    Action::Application(a) => match plan(m,cmd.0,a,tape[0]) {
                        Plan::Local(x) => {
                            let (nr,ng,o,i,j)=routed::<P,G,Delivery<M,V<P>>>(r,g,Route::Local(x));
                            let (next,v,private)=o->Local_0;
                            ((nr,(next,ng,gc+j),pc+i),v,private,Kind::Local)
                        },
                        Plan::Query(b,q) => {
                            let (nr,ng,o,i,j)=routed::<P,G,()>(r,g,Route::Packet(q));
                            let (next,v,private)=finish(b,o->Packet_0);
                            ((nr,(next,ng,gc+j),pc+i),v,private,Kind::Packet)
                        },
                    },
                };
                let row=Round { signal:cmd.1,public:v,private };
                let (end,history,kinds)=walk::<P,G,M,U,A,D,B>(notify,learn,plan,finish,
                    env,host,s,h.push(row),tape.skip(1));
                (end,history,seq![kind]+kinds)
            },
        }
    }
}

pub open spec fn count(k:Kind,log:Seq<Kind>)->nat
    decreases log.len(),
{
    if log.len()==0 {0} else {(if log[0]==k {1nat} else {0})+count(k,log.skip(1))}
}

pub proof fn metered<P:PublicPort,G:PacketDevice,M,U,A,D,B>(
    notify:Notify<P>,learn:Observe<P,M>,plan:PlanStep<P,G,M,U,A,D,B>,finish:Finish<B,Out<G>,M,V<P>>,
    env:Env<V<P>,U>,host:Host<V<P>,Move<P,A>>,s:State<P,GameLocal<G,M>>,h:History<V<P>>,tape:Seq<D>,
)
    ensures ({
        let (end,history,log)=walk::<P,G,M,U,A,D,B>(notify,learn,plan,finish,env,host,s,h,tape);
        let w=mixed::<P,GameLocal<G,M>,D,U,A>(true,notify,packet_observe::<P,G,M>(learn),packet_app::<P,G,M,U,A,D,B>(plan,finish));
        &&& history==run(w,env,host,s,h,tape)
        &&& log.len()+h.len()==history.len() && log.len()<=tape.len()
        &&& end.2==s.2+count(Kind::Responder,log)
        &&& end.1.2==s.1.2+count(Kind::Packet,log)
        &&& count(Kind::Responder,log)+count(Kind::Packet,log)+count(Kind::Local,log)==log.len()
    }),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=env(h) {
            let w=mixed::<P,GameLocal<G,M>,D,U,A>(true,notify,packet_observe::<P,G,M>(learn),packet_app::<P,G,M,U,A,D,B>(plan,finish));
            let (next,row)=advance(w,host,s,h,cmd,tape[0]);
            metered::<P,G,M,U,A,D,B>(notify,learn,plan,finish,env,host,next,h.push(row),tape.skip(1));
            let (_,_,tail)=walk::<P,G,M,U,A,D,B>(notify,learn,plan,finish,env,host,next,h.push(row),tape.skip(1));
            let kind=match host(host_history(h),cmd.1) {
                Action::Handshake(_) => Kind::Responder,
                Action::Application(a) => match plan(s.1.0,cmd.0,a,tape[0]) {
                    Plan::Local(_) => Kind::Local, Plan::Query(_,_) => Kind::Packet,
                },
            };
            assert((seq![kind]+tail).skip(1) =~= tail);
        }
    }
}
}

verus! {

pub open spec fn game<P:PublicPort,G:PacketDevice,M,U,A,D,B>(notify:Notify<P>,learn:Observe<P,M>,
    plan:PlanStep<P,G,M,U,A,D,B>,finish:Finish<B,Out<G>,M,V<P>>) -> Mixed<P,GameLocal<G,M>,D,U,A> {
    mixed::<P,GameLocal<G,M>,D,U,A>(true,notify,packet_observe::<P,G,M>(learn),
        packet_app::<P,G,M,U,A,D,B>(plan,finish))
}

proof fn marginal<S,C,V,U,A>(w:World<S,C,V,U,A>,x:Law<Trial<S,C,V,U,A>>,y:Law<Trial<S,C,V,U,A>>)
    requires identical_law(x,y),
    ensures accepts(w,x)==accepts(w,y), weight(x)==weight(y),
{
    shared_bit::equal_mass(x,y);
    let test=|t:Trial<S,C,V,U,A>| (t.test)(run(w,t.env,t.host,t.state,Seq::empty(),t.tape));
    assert((|t:Trial<S,C,V,U,A>| if test(t) {1nat} else {0}) =~= (|t| bit(w,t)));
    assert(passes(x,test)==passes(y,test));
}

proof fn capped<S,C,V,U,A>(w:World<S,C,V,U,A>,x:Law<Trial<S,C,V,U,A>>)
    ensures accepts(w,x)<=weight(x),
    decreases x.len(),
{
    if x.len()>0 {
        capped(w,x.drop_last());
        let (trial,n)=x.last();
        assert(n*bit(w,trial)<=n) by(nonlinear_arith) requires bit(w,trial)<=1;
    }
}

// The same setup draw fixes the complete observer, local tape, measured port
// and resource counters. Each fixed arm can represent its private challenger
// seed differently. Only the packet device gets that initial state.
pub type Setup<P,M,Z,D,U,A> = Trial<State<P,(M,Z,nat)>,D,V<P>,U,Move<P,A>>;
pub open spec fn initialize<P:PublicPort,G:PacketDevice,M,Z,D,U,A>(t:Setup<P,M,Z,D,U,A>,
    init:spec_fn(Z)->GS<G>) -> GameTrial<P,G,M,D,U,A> {
    let (r,(m,z,n),k)=t.state;
    Trial {env:t.env,host:t.host,test:t.test,tape:t.tape,state:(r,(m,init(z),n),k)}
}
pub proof fn fixed_inputs<P:PublicPort,G:PacketDevice,M,Z,D,U,A>(
    t:Setup<P,M,Z,D,U,A>,init:spec_fn(Z)->GS<G>)
    ensures ({
        let a=initialize::<P,G,M,Z,D,U,A>(t,init);
        &&& (a.env,a.host,a.test,a.tape)==(t.env,t.host,t.test,t.tape)
        &&& (a.state.0,a.state.1.0,a.state.1.2,a.state.2)==(t.state.0,t.state.1.0,t.state.1.2,t.state.2)
        &&& a.state.1.1==init(t.state.1.1)
    })
{}
pub open spec fn fixed_arm<P:PublicPort,G:PacketDevice,M,Z,D,U,A>(
    common:Law<Setup<P,M,Z,D,U,A>>,init:spec_fn(Z)->GS<G>) -> Law<GameTrial<P,G,M,D,U,A>> {
    pushforward(common,|t| initialize::<P,G,M,Z,D,U,A>(t,init))
}
proof fn fixed_mass<P:PublicPort,G:PacketDevice,M,Z,D,U,A>(
    common:Law<Setup<P,M,Z,D,U,A>>,init:spec_fn(Z)->GS<G>)
    ensures weight(fixed_arm::<P,G,M,Z,D,U,A>(common,init))==weight(common)
{
    weighted_push(common,|t| initialize::<P,G,M,Z,D,U,A>(t,init),|_| 0nat);
}

// The packet device retains one challenge bit throughout. Both arms use
// identical local code, exposed ports, environment, host and joint setup
// law. Neither packet plan nor finish takes the measured registry as input.
pub proof fn application_bound<
    P:PublicPort, G:PacketDevice, J:PacketDevice<Query=Q<G>,Answer=Out<G>>,
    S,C,F,I,K,T,M,Z,U,A,D,B,Directive,Release
>(
    notify:Notify<P>, direct_observe:Observe<P,S>, deployed:App<P,S,C,U,A>,
    sim_observe:Observe<P,I>, propose:Propose<I,A,T,Directive>,
    functionality:Functionality<(R<P>,F),U,A,Directive,K,Release>,publish:Publish<I,A,Directive,Release,T,V<P>>,
    learn:Observe<P,M>,plan:PlanStep<P,G,M,U,A,D,B>,finish:Finish<B,Out<G>,M,V<P>>,
    left_rel:Related<P>,right_rel:Related<P>,
    left:Law<Paired<P,S,GameLocal<G,M>,C,D,U,A>>,
    right:Law<Paired<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>>,
    real_trials:Law<Trial<State<P,S>,C,V<P>,U,Move<P,A>>>,
    ideal_trials:Law<Trial<State<P,(F,I)>,(K,T),V<P>,U,Move<P,A>>>,
    common:Law<Setup<P,M,Z,D,U,A>>,init_g:spec_fn(Z)->GS<G>,init_j:spec_fn(Z)->GS<J>,eps:nat,
)
    requires weight(common)>0,
        preserves::<P>(left_rel,notify), preserves::<P>(right_rel,notify),
        identical_law(pushforward(left,|p| ltrial(p)),real_trials),
        identical_law(pushforward(right,|p| ltrial(p)),ideal_trials),
        identical_law(pushforward(left,|p| rtrial(p)),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g)),
        identical_law(pushforward(right,|p| rtrial(p)),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j)),
        ({
            let x=accepts(game::<P,G,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g));
            let y=accepts(game::<P,J,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j));
            &&& guess(x,y,weight(common)) <= guess(y,x,weight(common))+2*eps
            &&& guess(y,x,weight(common)) <= guess(x,y,weight(common))+2*eps
        }),
    ensures ({
        let source_arm=mixed::<P,S,C,U,A>(false,notify,direct_observe,deployed);
        let ideal=mixed::<P,(F,I),(K,T),U,A>(true,notify,ideal_observe::<P,F,I>(sim_observe),
            ideal_app::<P,F,I,K,T,U,A,Directive,Release>(propose,functionality,publish));
        let g=game::<P,G,M,U,A,D,B>(notify,learn,plan,finish);
        let j=game::<P,J,M,U,A,D,B>(notify,learn,plan,finish);
        let l=charges::<P,S,GameLocal<G,M>,C,D,U,A>(left_rel,source_arm,g,left);
        let r=charges::<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>(right_rel,ideal,j,right);
        let x=accepts(source_arm,real_trials); let y=accepts(ideal,ideal_trials);
        &&& weight(real_trials)==weight(common) && weight(ideal_trials)==weight(common)
        &&& l<=weight(common) && r<=weight(common)
        &&& x<=y+l+eps+r && y<=x+l+eps+r
    }),
{
    let io=ideal_observe::<P,F,I>(sim_observe);
    let ia=ideal_app::<P,F,I,K,T,U,A,Directive,Release>(propose,functionality,publish);
    let source_arm=mixed::<P,S,C,U,A>(false,notify,direct_observe,deployed);
    let ideal=mixed::<P,(F,I),(K,T),U,A>(true,notify,io,ia);
    let g=game::<P,G,M,U,A,D,B>(notify,learn,plan,finish);
    let j=game::<P,J,M,U,A,D,B>(notify,learn,plan,finish);
    marginal(source_arm,pushforward(left,|p| ltrial(p)),real_trials);
    marginal(ideal,pushforward(right,|p| ltrial(p)),ideal_trials);
    marginal(g,pushforward(left,|p| rtrial(p)),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g));
    marginal(j,pushforward(right,|p| rtrial(p)),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j));
    let gs=fixed_arm::<P,G,M,Z,D,U,A>(common,init_g);
    let js=fixed_arm::<P,J,M,Z,D,U,A>(common,init_j);
    fixed_mass::<P,G,M,Z,D,U,A>(common,init_g);
    fixed_mass::<P,J,M,Z,D,U,A>(common,init_j);
    capped(g,gs); capped(j,js);
    assert(accepts(g,gs)<=accepts(j,js)+eps && accepts(j,js)<=accepts(g,gs)+eps);
    joint_bound(source_arm,g,left); joint_bound(ideal,j,right);
    covers_loss::<P,S,GameLocal<G,M>,C,D,U,A>(left_rel,notify,direct_observe,packet_observe::<P,G,M>(learn),
        deployed,packet_app::<P,G,M,U,A,D,B>(plan,finish),false,true,left);
    covers_loss::<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>(right_rel,notify,io,packet_observe::<P,J,M>(learn),
        ia,packet_app::<P,J,M,U,A,D,B>(plan,finish),true,true,right);
}
}
