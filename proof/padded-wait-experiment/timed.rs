//! The confirmed application with observable asynchronous read control.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as app,confirmation as conf,forward::PublicPort,ideal,
    joint as g,network_ideal as net,noise,offer_buffer as offer,pending,population as pop,
    queue_game as queue,routing as r,schedule as s,traffic,two,wire_port as wire,workers as w};
use g::shared_bit as mass;
verus! {

pub enum Mode {Begin,Poll}
pub enum Action<A> {Begin(wire::Read),Poll(wire::Read),Ordinary(s::Action),Extra(A),Halt}
pub enum Visible<V> {
    Wait(wire::Read),Returned(wire::Read,s::Public),Denied,Fault(wire::Read),Ordinary(s::Public),Extra(V),Halt,
}
#[verifier::reject_recursive_types(V)]
pub struct Protocol<A,V> {
    pub env:g::Env<Visible<V>,g::Bytes>,pub host:g::Host<Visible<V>,Action<A>>,pub test:g::Test<Visible<V>>,
}
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(C)]
pub struct Policy<T,A,V,C> {
    pub call:spec_fn(T,Mode,wire::Read,C)->(T,pending::Event),
    pub extra:spec_fn(T,A,C)->(T,V),
    pub corrupt:Set<g::Address>,pub deliver:spec_fn(T,Seq<g::PrivateReply>)->T,
    pub observe:spec_fn(T,Visible<V>)->T,
}
pub open spec fn note<S,T,A,V,C>(p:Policy<T,A,V,C>,s:S,t:T,visible:Visible<V>,private:Seq<g::PrivateReply>)
    ->((S,T),Visible<V>,Seq<g::PrivateReply>) {
    let allowed=private.filter(|reply:g::PrivateReply|p.corrupt.contains(reply.address));
    let local=if allowed.len()>0 {(p.deliver)(t,allowed)}else{t};
    ((s,(p.observe)(local,visible)),visible,private)
}
pub open spec fn returned<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,
    p:Policy<T,A,V,C>,s:S,t:T,k:wire::Read,e:pending::Event,signal:g::Bytes,c:K,physical:bool)->((S,T),Visible<V>,Seq<g::PrivateReply>) {
    match e {
        pending::Event::Wait(j) if j==k=>note(p,s,t,Visible::Wait(k),seq![]),
        pending::Event::Complete(j,v) if j==k && v.fits(k)=>{
            let(n,public,private)=core(s,signal,s::Action::Read(pending::query(k)),c);
            note(p,n,t,Visible::Returned(k,if physical {s::Public::Read(pending::query(k),v.answer())} else {public}),private)
        },
        pending::Event::Fault(j) if j==k=>note(p,s,t,Visible::Fault(k),seq![]),
        _=>note(p,s,t,Visible::Denied,seq![]),
    }
}
pub open spec fn delegated<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,state:(S,T),mode:Mode,k:wire::Read,b:g::Bytes,c:(K,C),physical:bool)->((S,T),Visible<V>,Seq<g::PrivateReply>) {
    if wire::query(mem(state.0),pending::query(k))!=Some(k){note(p,state.0,state.1,Visible::Denied,seq![])}else{
        let (t,e)=(p.call)(state.1,mode,k,c.1);
        returned(core,p,state.0,t,k,e,b,c.0,physical)
    }
}
pub open spec fn lift<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,physical:bool)->g::World<(S,T),(K,C),Visible<V>,g::Bytes,Action<A>> {
    |st:(S,T),b:g::Bytes,act:Action<A>,c:(K,C)|match act {
        Action::Begin(k)=>delegated(core,mem,p,st,Mode::Begin,k,b,c,physical),
        Action::Poll(k)=>delegated(core,mem,p,st,Mode::Poll,k,b,c,physical),
        Action::Ordinary(s::Action::Read(q)) if wire::query(mem(st.0),q).is_some()=>note(p,st.0,st.1,Visible::Denied,seq![]),
        Action::Ordinary(x)=>{let(n,event,private)=core(st.0,b,x,c.0);note(p,n,st.1,Visible::Ordinary(event),private)},
        Action::Extra(x)=>{let(t,value)=(p.extra)(st.1,x,c.1);note(p,st.0,t,Visible::Extra(value),seq![])},
        Action::Halt=>note(p,st.0,st.1,Visible::Halt,seq![]),
    }
}
pub open spec fn launched<V>(h:g::History<Visible<V>>)->nat decreases h.len(){
    if h.len()==0 {0} else {launched(h.drop_last())+if h.last().public is Ordinary && h.last().public->Ordinary_0 is Launched {1nat}else{0nat}}
}
pub open spec fn environment<A,V>(z:Protocol<A,V>,quota:nat)->g::Env<Visible<V>,g::Bytes> {
    |h:g::History<Visible<V>>|if h.len()>0 && h.last().public is Halt {None} else {
        match (z.env)(h) {None=>None,Some((input,signal))=>{
            let act=(z.host)(g::host_history(h),signal);
            if act matches Action::Ordinary(s::Action::NextLaunch) && launched(h)>=quota {None}else{Some((input,signal))}
        }}
    }
}
pub open spec fn source<D:Hash,T,A,V,C>(policy:Policy<T,A,V,C>)->g::World<(app::State,T),((),C),Visible<V>,g::Bytes,Action<A>> {
    lift(conf::source_world::<D>(),|l:app::State|ideal::project(l.2),policy,false)
}
pub open spec fn target<P:PublicPort<Command=wire::Command,Reply=wire::Reply>,D:Hash,T,A,V,C>(
    idx:Seq<Address>,rules:offer::Rules,policy:Policy<T,A,V,C>)->g::World<(net::State<P>,T),(net::Coin,C),Visible<V>,g::Bytes,Action<A>> {
    lift(conf::world::<P,D>(idx,wire::generator::<P>(rules)),|x:net::State<P>|x.1.0,policy,true)
}
pub open spec fn tester<D:Hash,T,A,V,C>(idx:Seq<Address>,q:queue::State<()>,z:Protocol<A,V>,
    policy:Policy<T,A,V,C>,initial:T,tape:Seq<C>)->w::Test {
    |views:w::Views|(z.test)(g::run(source::<D,T,A,V,C>(policy),environment(z,views.len()),z.host,
        ((views,idx,s::initial(q)),initial),seq![],tape.map(|_:int,c:C|((),c))))
}

// The generator sees its usual public inputs. Deliveries addressed to corrupt
// recipients are available to the corrupt policy, in their original order.
pub proof fn private_interface<S,T,A,V,C>(p:Policy<T,A,V,C>,s:S,t:T,o:Visible<V>,a:Seq<g::PrivateReply>,b:Seq<g::PrivateReply>)
    requires a.filter(|r:g::PrivateReply|p.corrupt.contains(r.address))==b.filter(|r:g::PrivateReply|p.corrupt.contains(r.address)),
    ensures note(p,s,t,o,a).0==note(p,s,t,o,b).0 && note(p,s,t,o,a).1==note(p,s,t,o,b).1,
        note(p,s,t,o,a).2==a && note(p,s,t,o,b).2==b,
{}
pub enum Class {Timing,Returned,OtherPublic,Private}
pub struct Difference {pub position:nat,pub kind:Class}
pub open spec fn classify<V>(a:Visible<V>,b:Visible<V>)->Class {
    match (a,b) {
        (Visible::Returned(k,_),Visible::Returned(j,_)) if k==j=>Class::Returned,
        (Visible::Ordinary(_)|Visible::Extra(_),Visible::Ordinary(_)|Visible::Extra(_))=>Class::OtherPublic,
        _=>Class::Timing,
    }
}
pub type World<S,C,A,V>=g::World<S,C,Visible<V>,g::Bytes,Action<A>>;
pub type Pair<S,R,C,K,A,V>=g::Pair<S,R,C,K,Visible<V>,g::Bytes,Action<A>>;
pub open spec fn first<S,R,C,K,A,V>(left:World<S,C,A,V>,right:World<R,K,A,V>,env:g::Env<Visible<V>,g::Bytes>,
    host:g::Host<Visible<V>,Action<A>>,l:S,r:R,h:g::History<Visible<V>>,x:Seq<C>,y:Seq<K>)->Option<Difference>
    decreases x.len(),
{
    if x.len()==0 || y.len()==0 {None} else {match env(h) {
        None=>None,Some(cmd)=>{
            let (n,a)=g::advance(left,host,l,h,cmd,x[0]);let(m,b)=g::advance(right,host,r,h,cmd,y[0]);
            if a.public!=b.public {Some(Difference{position:h.len(),kind:classify(a.public,b.public)})}
            else if a.private!=b.private {Some(Difference{position:h.len(),kind:Class::Private})}
            else {first(left,right,env,host,n,m,h.push(a),x.skip(1),y.skip(1))}
        }
    }}
}
pub proof fn exact<S,R,C,K,A,V>(left:World<S,C,A,V>,right:World<R,K,A,V>,env:g::Env<Visible<V>,g::Bytes>,
    host:g::Host<Visible<V>,Action<A>>,l:S,r:R,h:g::History<Visible<V>>,x:Seq<C>,y:Seq<K>)
    requires x.len()==y.len(),
    ensures ({
        let d=first(left,right,env,host,l,r,h,x,y);
        &&& g::first(left,right,env,host,l,r,h,x,y)==match d {
            Some(f)=>Some(if f.kind is Private {g::Difference::Private}else{g::Difference::Public}),None=>None}
        &&& d.is_none()==(g::run(left,env,host,l,h,x)==g::run(right,env,host,r,h,y))
        &&& d matches Some(f) ==> h.len()<=f.position<h.len()+x.len()
    }),
    decreases x.len(),
{
    g::exact_first(left,right,env,host,l,r,h,x,y);
    if x.len()>0 {if let Some(cmd)=env(h){
        let(n,a)=g::advance(left,host,l,h,cmd,x[0]);let(m,b)=g::advance(right,host,r,h,cmd,y[0]);
        if a.public==b.public && a.private==b.private {exact(left,right,env,host,n,m,h.push(a),x.skip(1),y.skip(1));}
    }}
}
pub open spec fn reason<S,R,C,K,A,V>(l:World<S,C,A,V>,r:World<R,K,A,V>,p:Pair<S,R,C,K,A,V>)->Option<Difference> {
    first(l,r,p.env,p.host,p.left,p.right,seq![],g::ltrial(p).tape,g::rtrial(p).tape)
}
pub open spec fn fee<S,R,C,K,A,V>(l:World<S,C,A,V>,r:World<R,K,A,V>,law:app::Law<Pair<S,R,C,K,A,V>>,c:Class)->nat {
    mass::passes(law,|p|reason(l,r,p) matches Some(d) && d.kind==c)
}
pub open spec fn charges<S,R,C,K,A,V>(l:World<S,C,A,V>,r:World<R,K,A,V>,law:app::Law<Pair<S,R,C,K,A,V>>)->nat {
    fee(l,r,law,Class::Timing)+fee(l,r,law,Class::Returned)+fee(l,r,law,Class::OtherPublic)+fee(l,r,law,Class::Private)
}
pub proof fn disjoint<S,R,C,K,A,V>(l:World<S,C,A,V>,r:World<R,K,A,V>,law:app::Law<Pair<S,R,C,K,A,V>>)
    ensures charges(l,r,law)==mass::loss(l,r,law),
    decreases law.len(),
{
    if law.len()>0 {
        let p=law.last().0;exact(l,r,p.env,p.host,p.left,p.right,seq![],g::ltrial(p).tape,g::rtrial(p).tape);
        disjoint(l,r,law.drop_last());
        match reason(l,r,p) {Some(d)=>{match d.kind {Class::Timing=>{},Class::Returned=>{},Class::OtherPublic=>{},Class::Private=>{}}},None=>{}}
    }
}

pub struct Outside<S,C>{pub state:spec_fn(w::Rows)->S,pub coin:spec_fn(w::Rows,nat)->C}
pub open spec fn pair<N:noise::Primitives,S,K,T,A,V,C>(ws:w::Workers,idx:Seq<Address>,q:queue::State<()>,
    z:Protocol<A,V>,initial:T,tape:Seq<C>,arm:bool,x:Outside<S,K>,u:w::Rows)->Pair<S,(app::State,T),K,((),C),A,V> {
    let v=w::views::<N>(ws,u,arm);
    g::Pair{env:environment(z,v.len()),host:z.host,test:z.test,left:(x.state)(u),right:((v,idx,s::initial(q)),initial),
        tape:Seq::new(tape.len(),|i:int|((x.coin)(u,i as nat),((),tape[i])))}
}
pub open spec fn pairs<N:noise::Primitives,S,K,T,A,V,C>(ws:w::Workers,idx:Seq<Address>,q:queue::State<()>,
    z:Protocol<A,V>,initial:T,tape:Seq<C>,arm:bool,x:Outside<S,K>)->app::Law<Pair<S,(app::State,T),K,((),C),A,V>> {
    g::pushforward(pop::rows(ws),|u:w::Rows|pair::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,arm,x,u))
}
pub open spec fn score<S,R,K,L,A,V>(world:World<S,K,A,V>,law:app::Law<Pair<S,R,K,L,A,V>>)->nat {
    mass::accepts(world,g::pushforward(law,|p|g::ltrial(p)))
}
proof fn marginal<S,R,K,L,A,V>(world:World<R,L,A,V>,law:app::Law<Pair<S,R,K,L,A,V>>)
    ensures mass::accepts(world,g::pushforward(law,|p|g::rtrial(p)))==mass::passes(law,|p|g::bit(world,g::rtrial(p))==1),
    decreases law.len(),
{
    if law.len()>0 {
        marginal(world,law.drop_last());let f=|p:Pair<S,R,K,L,A,V>|g::rtrial(p);
        assert(g::pushforward(law,f).drop_last() =~= g::pushforward(law.drop_last(),f));
    }
}
proof fn side<N:noise::Primitives,D:Hash,S,K,T,A,V,C>(world:World<S,K,A,V>,ws:w::Workers,idx:Seq<Address>,q:queue::State<()>,
    z:Protocol<A,V>,policy:Policy<T,A,V,C>,initial:T,tape:Seq<C>,arm:bool,x:Outside<S,K>)
    ensures ({
        let law=pairs::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,arm,x);let mid=w::endpoint::<N>(ws,tester::<D,T,A,V,C>(idx,q,z,policy,initial,tape),arm);
        let cost=charges(world,source::<D,T,A,V,C>(policy),law);
        &&& score(world,law)<=mid+cost && mid<=score(world,law)+cost
    }),
{
    let src=source::<D,T,A,V,C>(policy);let law=pairs::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,arm,x);
    let make=|u:w::Rows|pair::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,arm,x,u);
    let yes=|p:Pair<S,(app::State,T),K,((),C),A,V>|g::bit(src,g::rtrial(p))==1;
    let test=tester::<D,T,A,V,C>(idx,q,z,policy,initial,tape);
    pop::image(ws,make,yes);
    assert((|u:w::Rows|w::value(yes(make(u)))) =~= (|u:w::Rows|w::value(test(w::views::<N>(ws,u,arm))))) by {
        assert forall|u:w::Rows| #[trigger] yes(make(u))==test(w::views::<N>(ws,u,arm)) by {
            assert(g::rtrial(make(u)).tape =~= tape.map(|_:int,c:C|((),c)));
        }
    }
    marginal(src,law);g::joint_bound(world,src,law);disjoint(world,src,law);
}

// ORIGINAL_TRIANGLE

pub proof fn application<N:noise::Primitives,D:Hash,P:PublicPort<Command=wire::Command,Reply=wire::Reply>,
    S,K,T,TI,A,V,C,CI>(deployed:World<S,K,A,V>,ws:w::Workers,idx:Seq<Address>,q:queue::State<()>,z:Protocol<A,V>,
    policy:Policy<T,A,V,C>,initial:T,tape:Seq<C>,x:Outside<S,K>,y:Outside<(net::State<P>,TI),(net::Coin,CI)>,
    sim_policy:Policy<TI,A,V,CI>,rules:offer::Rules)
    requires w::good::<N>(ws),
    ensures ({
        let src=source::<D,T,A,V,C>(policy);let ideal=target::<P,D,TI,A,V,CI>(idx,rules,sim_policy);
        let l=pairs::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,true,x);
        let r=pairs::<N,(net::State<P>,TI),(net::Coin,CI),T,A,V,C>(ws,idx,q,z,initial,tape,false,y);
        let test=tester::<D,T,A,V,C>(idx,q,z,policy,initial,tape);let k=two::scale();
        traffic::dist(k*score(deployed,l),k*score(ideal,r))<=w::cost::<N>(ws,test)+k*(charges(deployed,src,l)+charges(ideal,src,r))
    }),
{
    let src=source::<D,T,A,V,C>(policy);let ideal=target::<P,D,TI,A,V,CI>(idx,rules,sim_policy);
    let l=pairs::<N,S,K,T,A,V,C>(ws,idx,q,z,initial,tape,true,x);
    let r=pairs::<N,(net::State<P>,TI),(net::Coin,CI),T,A,V,C>(ws,idx,q,z,initial,tape,false,y);
    let test=tester::<D,T,A,V,C>(idx,q,z,policy,initial,tape);
    side::<N,D,S,K,T,A,V,C>(deployed,ws,idx,q,z,policy,initial,tape,true,x);
    side::<N,D,(net::State<P>,TI),(net::Coin,CI),T,A,V,C>(ideal,ws,idx,q,z,policy,initial,tape,false,y);
    w::comparison::<N>(ws,test);
    triangle(two::scale(),score(deployed,l),w::endpoint::<N>(ws,test,true),w::endpoint::<N>(ws,test,false),score(ideal,r),
        charges(deployed,src,l),charges(ideal,src,r),w::cost::<N>(ws,test));
}
// A physical return is charged at the first reached inconsistency with the
// corresponding confirmed-world return. Later host choices can then differ.
pub struct Terminal {pub position:nat,pub key:wire::Read,pub actual:r::Answer,pub expected:s::Public}
pub open spec fn terminal<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,st:(S,T),mode:Mode,k:wire::Read,b:g::Bytes,c:(K,C),pos:nat)->Option<Terminal> {
    if wire::query(mem(st.0),pending::query(k))!=Some(k){None}else{
        match (p.call)(st.1,mode,k,c.1).1 {
            pending::Event::Complete(j,v) if k==j && v.fits(k)=>{
                let expected=core(st.0,b,s::Action::Read(pending::query(k)),c.0).1;
                if expected!=s::Public::Read(pending::query(k),v.answer()) {
                    Some(Terminal{position:pos,key:k,actual:v.answer(),expected})
                }else{None}
            },_=>None,
        }
    }
}
pub open spec fn conflict<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,st:(S,T),act:Action<A>,b:g::Bytes,c:(K,C),pos:nat)->Option<Terminal> {
    match act {Action::Begin(k)=>terminal(core,mem,p,st,Mode::Begin,k,b,c,pos),
        Action::Poll(k)=>terminal(core,mem,p,st,Mode::Poll,k,b,c,pos),_=>None}
}
proof fn single<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,st:(S,T),act:Action<A>,b:g::Bytes,c:(K,C),pos:nat)
    ensures ({
        let l=lift(core,mem,p,false)(st,b,act,c);let r=lift(core,mem,p,true)(st,b,act,c);
        match conflict(core,mem,p,st,act,b,c,pos) {
            None=>l==r,Some(d)=>d.position==pos && l.1==Visible::<V>::Returned(d.key,d.expected) &&
                r.1==Visible::<V>::Returned(d.key,s::Public::Read(pending::query(d.key),d.actual)) && l.1!=r.1 && l.2==r.2,
        }
    }),
{match act {Action::Begin(_)=>{},Action::Poll(_)=>{},Action::Ordinary(_)=>{},Action::Extra(_)=>{},Action::Halt=>{}}}
pub open spec fn mismatch<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,st:(S,T),env:g::Env<Visible<V>,g::Bytes>,host:g::Host<Visible<V>,Action<A>>,
    h:g::History<Visible<V>>,t:Seq<(K,C)>)->Option<Terminal> decreases t.len(){
    if t.len()==0 {None} else {match env(h){None=>None,Some(cmd)=>{
        let act=host(g::host_history(h),cmd.1);
        match conflict(core,mem,p,st,act,cmd.0,t[0],h.len()) {
            Some(d)=>Some(d),None=>{let(n,row)=g::advance(lift(core,mem,p,false),host,st,h,cmd,t[0]);
                mismatch(core,mem,p,n,env,host,h.push(row),t.skip(1))}
        }
    }}}
}
pub proof fn terminal_history<S,T,A,V,C,K>(core:g::World<S,K,s::Public,g::Bytes,s::Action>,mem:spec_fn(S)->ideal::Memory,
    p:Policy<T,A,V,C>,st:(S,T),env:g::Env<Visible<V>,g::Bytes>,host:g::Host<Visible<V>,Action<A>>,
    h:g::History<Visible<V>>,t:Seq<(K,C)>)
    ensures ({
        let l=lift(core,mem,p,false);let r=lift(core,mem,p,true);let bad=mismatch(core,mem,p,st,env,host,h,t);
        &&& (g::run(l,env,host,st,h,t)==g::run(r,env,host,st,h,t))==bad.is_none()
        &&& first(l,r,env,host,st,st,h,t,t)==match bad {None=>None,Some(d)=>Some(Difference{position:d.position,kind:Class::Returned})}
        &&& bad matches Some(d) ==> h.len()<=d.position<h.len()+t.len() && d.expected!=s::Public::Read(pending::query(d.key),d.actual)
    }),decreases t.len(),
{
    let l=lift(core,mem,p,false);let r=lift(core,mem,p,true);exact(l,r,env,host,st,st,h,t,t);
    if t.len()>0 {if let Some(cmd)=env(h){
        let act=host(g::host_history(h),cmd.1);single(core,mem,p,st,act,cmd.0,t[0],h.len());
        if conflict(core,mem,p,st,act,cmd.0,t[0],h.len()).is_none() {
            let(n,row)=g::advance(l,host,st,h,cmd,t[0]);terminal_history(core,mem,p,n,env,host,h.push(row),t.skip(1));
        }
    }}
}

// Relate the returned report to the affine controller at a reached poll. The
// backend is invoked once. The published result uses its actual payload.
pub fn poll<B:pending::Backend,S,T,A,V,C,K>(table:&mut pending::Table<B>,k:wire::Read,
    Ghost(core):Ghost<g::World<S,K,s::Public,g::Bytes,s::Action>>,Ghost(mem):Ghost<spec_fn(S)->ideal::Memory>,
    Ghost(p):Ghost<Policy<T,A,V,C>>,Ghost(st):Ghost<(S,T)>,Ghost(b):Ghost<g::Bytes>,Ghost(c):Ghost<(K,C)>)
    ->(e:pending::Event)
    requires old(table).valid(),old(table).mem()==mem(st.0),wire::query(mem(st.0),pending::query(k))==Some(k),
    ensures final(table).valid(),final(table).local(old(table),k.socket),final(table).mem()==pending::memory(old(table).mem(),e),
        (p.call)(st.1,Mode::Poll,k,c.1).1==e ==> ({
            let(n,seen,privs)=lift(core,mem,p,true)(st,b,Action::Poll(k),c);
            match e {
                pending::Event::Wait(j)=>j==k && n.0==st.0 && seen==Visible::Wait(k) && privs==seq![],
                pending::Event::Complete(j,v)=>j==k && seen==Visible::Returned(k,s::Public::Read(pending::query(k),v.answer())) &&
                    privs==core(st.0,b,s::Action::Read(pending::query(k)),c.0).2,
                pending::Event::Fault(j)=>j==k && n.0==st.0 && seen==Visible::Fault(k) && privs==seq![],
                _=>n.0==st.0 && seen==Visible::Denied && privs==seq![],
            }
        }),
{table.poll(k)}
pub fn begin<B:pending::Backend,S,T,A,V,C,K>(table:&mut pending::Table<B>,k:wire::Read,
    Ghost(core):Ghost<g::World<S,K,s::Public,g::Bytes,s::Action>>,Ghost(mem):Ghost<spec_fn(S)->ideal::Memory>,
    Ghost(p):Ghost<Policy<T,A,V,C>>,Ghost(st):Ghost<(S,T)>,Ghost(b):Ghost<g::Bytes>,Ghost(c):Ghost<(K,C)>)
    ->(e:pending::Event)
    requires old(table).valid(),old(table).mem()==mem(st.0),wire::query(mem(st.0),pending::query(k))==Some(k),
    ensures final(table).valid(),final(table).local(old(table),k.socket),final(table).mem()==old(table).mem(),
        (p.call)(st.1,Mode::Begin,k,c.1).1==e ==> ({
            let(n,seen,privs)=lift(core,mem,p,true)(st,b,Action::Begin(k),c);
            &&& n.0==st.0 && privs==seq![]
            &&& match e {pending::Event::Wait(j)=>j==k && seen==Visible::Wait(k),pending::Event::Denied=>seen==Visible::Denied,_=>false}
        }),
{table.begin(k)}

pub proof fn stopped<A,V>(z:Protocol<A,V>,h:g::History<Visible<V>>,quota:nat,signal:g::Bytes)
    ensures environment(z,quota)(h.push(g::Round{signal,public:Visible::Halt,private:seq![]})).is_none(),
{}
pub proof fn categories<V>(k:wire::Read,j:wire::Read,p:s::Public,q:s::Public,x:V,y:V)
    ensures classify(Visible::<V>::Wait(k),Visible::Returned(k,p))==Class::Timing,
        classify(Visible::<V>::Returned(k,p),Visible::Returned(k,q))==Class::Returned,
        k!=j ==> classify(Visible::<V>::Wait(k),Visible::Wait(j))==Class::Timing,
        classify(Visible::Extra(x),Visible::Extra(y))==Class::OtherPublic,
{}
pub proof fn bounded<S,R,C,K,A,V>(l:World<S,C,A,V>,r:World<R,K,A,V>,law:app::Law<Pair<S,R,C,K,A,V>>)
    ensures charges(l,r,law)<=mass::passes(law,|_|true),decreases law.len(),
{
    if law.len()>0 {
        bounded(l,r,law.drop_last());
        match reason(l,r,law.last().0) {
            Some(d)=>{match d.kind {Class::Timing=>{},Class::Returned=>{},Class::OtherPublic=>{},Class::Private=>{}}},None=>{}
        }
    }
}

}
