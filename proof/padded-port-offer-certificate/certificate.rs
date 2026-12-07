//! First-phase supply from raw issuer replies and a source-only schedule predicate.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,offer};
use crate::{addressed::Address,application as a,bound,dispatch,forward::PublicPort,ideal,joint as g,network_ideal as net,
    noise,offer_buffer as o,port,population as pop,queue_game as e,read,rows,routing as r,schedule as s,stopped,two,weighted,workers as w};
use issued_outputs::AnswerView;
verus! {
pub struct Entry { pub policy:stopped::Policy,pub key:[u8;32],pub nonce:[u8;32],pub context:usize }
pub type Plan=spec_fn(nat)->Entry;
pub open spec fn raw(i:nat,ent:Entry,reply:port::Reply)->bool{
    match reply{
        port::Reply::Issued(socket,context,nonce,bytes)=>socket==i && context==ent.context && nonce==ent.nonce &&
            match bytes {Some(b)=>offer::valid(b@) && b@.subrange(4,36)==ent.key@ && (ent.policy.offer)(ent.key)==Some(b@),
                None=>(ent.policy.offer)(ent.key).is_none()},
        _=>false,
    }
}
pub proof fn encoded(i:usize,ent:Entry,out:port::Reply)
    requires raw(i as nat,ent,out),
    ensures o::accepted(Some((i,ent.nonce)),port::offer(Some(out)),ent.policy.offer_read)==stopped::offered(ent.policy,ent.key).offer,
{
    match out {port::Reply::Issued(_,_,_,Some(b))=>o::source_offer(i,ent.context,ent.nonce,ent.policy,ent.key,AnswerView::Ready(b@)),
        port::Reply::Issued(_,_,_,None)=>o::source_offer(i,ent.context,ent.nonce,ent.policy,ent.key,AnswerView::Refused),_=>{}}
}
pub open spec fn chain<P:PublicPort<Command=port::Command,Reply=port::Reply>>(start:P::State,plan:Plan,k:nat)->P::State decreases k{
    if k==0 {start}else{let i=(k-1) as nat;P::transition(chain::<P>(start,plan,i),port::Command::Issue(i as usize,plan(i).nonce)).0}
}
pub open spec fn issued<P:PublicPort<Command=port::Command,Reply=port::Reply>>(v:w::Views,start:P::State,plan:Plan,rules:o::Rules)->bool{
    v.len()<=usize::MAX && forall|i:nat|i<v.len() ==> {
        let ent=plan(i);let prev=chain::<P>(start,plan,i);
        &&& #[trigger] v[i as int].history.offer==stopped::offered(ent.policy,ent.key).offer
        &&& rules(i)==ent.policy.offer_read
        &&& raw(i,ent,P::transition(prev,port::Command::Issue(i as usize,ent.nonce)).1)
    }
}
// This predicate uses only actual source execution and its tape. It evaluates neither the
// ideal's returned read answers nor the probability of agreement.
pub open spec fn region<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>,plan:Plan)->bool decreases t.len(){
    if t.len()==0 || u.len()==0 {true}else{match a::env(z,l.0.len())(l.2.h){
        None=>true,Some((b,signal))=>{
            let act=(z.host)(g::host_history(l.2.h),signal);
            (match act{
                s::Action::NextLaunch=>u[0].1==plan(l.2.c.len()).nonce@,
                s::Action::Read(q)=> q.budget==0 || q.address>=l.2.c.len() || l.2.c[q.address as int].phase==0,
                _=>true,
            }) && region::<D>(a::world::<D>()(l,b,act,()).0,z,t.skip(1),u.skip(1),plan)
        }
    }}
}
pub proof fn enough<P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(l:a::State,x:net::State<P>,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>,start:P::State,plan:Plan,rules:o::Rules)
    requires t.len()==u.len(),dispatch::related::<P>(l,x),x.0.1==chain::<P>(start,plan,l.2.c.len()),
        issued::<P>(l.0,start,plan,rules),region::<D>(l,z,t,u,plan),
    ensures port::supply::<P,D>(l,x,rules,z,t,u),decreases t.len(),
{
    if t.len()>0 {if let Some((b,signal))=a::env(z,l.0.len())(l.2.h){
        let act=(z.host)(g::host_history(l.2.h),signal);let i=l.2.c.len();let gen=port::generator::<P>(rules);
        let n=a::world::<D>()(l,b,act,()).0;let m=net::world::<P,D>(l.1,gen)(x,b,act,u[0]).0;
        if act is NextLaunch{
            let ent=plan(i);let k=ent.nonce;let reply=P::transition(x.0.1,port::Command::Issue(i as usize,k)).1;
            assert(l.0[i as int].history.offer==stopped::offered(ent.policy,ent.key).offer);
            encoded(i as usize,ent,reply);
            assert(exists|k:[u8;32]|k@==u[0].1 && l.0[i as int].history.offer==o::accepted(Some((i as usize,k)),
                port::offer(Some(#[trigger] P::transition(x.0.1,port::Command::Issue(i as usize,k)).1)),rules(i)));
            o::challenge(x.1,k);assert(chain::<P>(start,plan,i+1)==P::transition(x.0.1,port::Command::Issue(i as usize,k)).0);
        }
        port::step::<P,D>(l,x,rules,act,u[0],b);net::transition::<P,D>(l,x,gen,act,b,u[0]);
        assert(m.0.1==chain::<P>(start,plan,n.2.c.len())) by {match act{
            s::Action::NextLaunch=>{},s::Action::Read(q)=>{assert(port::query(x.1.0,q).is_none());},
            _=>{match net::receipt(act).unwrap(){ideal::Command::Receive(..)=>{},ideal::Command::Confirm(..)=>{},ideal::Command::Poll(_)=>{}}}
        }}
        enough::<P,D>(n,m,z,t.skip(1),u.skip(1),start,plan,rules);
    }}
}
// Offer prefixes of a numerical worker are taken from its actual sampled policy and responder key,
// regardless of where its handshake or traffic stopped.
pub proof fn worker_offer<N:noise::Primitives>(w:w::Worker,prefix:w::Views,j:nat)
    ensures ({
        let following=(w.choose)(prefix);let i=roster::product::rows::context(w.law,j);
        let u=roster::product::rows::key(w.law,j);let key=w.law.setup(u).public().names.1;
        w::view::<N>(w,prefix,j,false).history.offer==stopped::offered((following.policies)(i),key).offer
    }),
{
    let f=(w.choose)(prefix);let i=roster::product::rows::context(w.law,j);let u=roster::product::rows::key(w.law,j);
    let n=w.law.setup(u).public().names;let p=(f.policies)(i);let h=stopped::offered(p,n.1);
    if stopped::accept(p,n.1,h){
        let v=roster::first::honest(w.law,u);let x=(f.callers)(i);let one=roster::odh_traffic::packet::<N>(x,n,v.1);
        let h=stopped::first_read(p,h,one);
        if h.first==Some(confined_boundary::effects::frame(one)){
            let flight=roster::odh_traffic::flight::<N>(w.law.group,x,n,v.1);
            let keys=roster::second_mix::derive(roster::second_mix::mac::<N>(),v.0,flight.input);
            let two=roster::second_mix::flight::<N>(flight.public,flight.prior,keys);
            if stopped::second_read(p,h,two).second==Some(confined_boundary::effects::frame(two)){}
        }
    }
}
pub type Nonces=spec_fn(w::Rows,nat)->[u8;32];
pub type Ids=spec_fn(w::Rows,nat)->usize;
pub open spec fn source<N:noise::Primitives>(ws:w::Workers,u:w::Rows,i:nat)->(stopped::Policy,[u8;32]) decreases ws.len(){
    if ws.len()>0 && i+1<ws.len(){source::<N>(ws.drop_last(),u.drop_last(),i)}else{
        let w=ws.last();let j=u.last();let f=(w.choose)(w::views::<N>(ws.drop_last(),u.drop_last(),false));
        ((f.policies)(roster::product::rows::context(w.law,j)),w.law.setup(roster::product::rows::key(w.law,j)).public().names.1)
    }
}
pub open spec fn plan<N:noise::Primitives>(ws:w::Workers,u:w::Rows,nonce:Nonces,id:Ids)->Plan{
    |i:nat|{let(p,k)=source::<N>(ws,u,i);Entry{policy:p,key:k,nonce:nonce(u,i),context:id(u,i)}}
}
pub proof fn row_offer<N:noise::Primitives>(ws:w::Workers,u:w::Rows,i:nat)
    requires u.len()==ws.len(),i<ws.len(),
    ensures w::views::<N>(ws,u,false).len()==ws.len(),
        w::views::<N>(ws,u,false)[i as int].history.offer==stopped::offered(source::<N>(ws,u,i).0,source::<N>(ws,u,i).1).offer,
    decreases ws.len(),
{
    reveal(w::views);
    let a=ws.drop_last();let b=u.drop_last();let v=w::views::<N>(a,b,false);
    if i+1<ws.len(){row_offer::<N>(a,b,i);}
    else{if a.len()>0 {row_offer::<N>(a,b,0);}
        worker_offer::<N>(ws.last(),v,u.last());}
}
pub open spec fn setup<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>>(
    ws:w::Workers,u:w::Rows,y:bound::Setup<P>,rules:o::Rules,nonce:Nonces,id:Ids)->bool {
    let make=plan::<N>(ws,u,nonce,id);
    ws.len()<=usize::MAX && forall|i:nat|i<ws.len() ==> {
        let e=#[trigger] make(i);let start=chain::<P>((y.port)(u),make,i);
        &&& rules(i)==e.policy.offer_read
        &&& raw(i,e,P::transition(start,port::Command::Issue(i as usize,e.nonce)).1)
    }
}
pub proof fn roster_issue<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>>(
    ws:w::Workers,u:w::Rows,y:bound::Setup<P>,rules:o::Rules,nonce:Nonces,id:Ids)
    requires ws.len()==u.len(),setup::<N,P>(ws,u,y,rules,nonce,id),
    ensures issued::<P>(w::views::<N>(ws,u,false),(y.port)(u),plan::<N>(ws,u,nonce,id),rules),
{
    let v=w::views::<N>(ws,u,false);let make=plan::<N>(ws,u,nonce,id);
    if ws.len()>0{row_offer::<N>(ws,u,0);}
    assert forall|i:nat|i<v.len() implies {
        let ent=make(i);let prev=chain::<P>((y.port)(u),make,i);
        &&& #[trigger] v[i as int].history.offer==stopped::offered(ent.policy,ent.key).offer
        &&& rules(i)==ent.policy.offer_read && raw(i,ent,P::transition(prev,port::Command::Issue(i as usize,ent.nonce)).1)
    } by {row_offer::<N>(ws,u,i);}
}
pub open spec fn script(h:g::HostHistory<s::Public>,width:nat)->s::Action {
    if h.len()==0 || h.len()==2 {s::Action::NextLaunch}else{
        s::Action::Read(r::Read{address:if h.len()==1{0}else{1},budget:width})
    }
}
pub open spec fn four(width:nat,vote:spec_fn(s::Trace)->bool)->s::Schedule{
    s::Schedule{env:|h:s::Trace|if h.len()<4{Some(((),seq![]))}else{None},
        host:|h:g::HostHistory<s::Public>,_|script(h,width),test:vote}
}
pub proof fn script_region<D:Hash>(v:w::Views,idx:Seq<Address>,q:e::State<()>,width:nat,vote:spec_fn(s::Trace)->bool,
    coins:Seq<net::Coin>,p:Plan)
    requires v.len()>=2,coins.len()==4,coins[0].1==p(0).nonce@,coins[2].1==p(1).nonce@,
    ensures ({
        let z=four(width,vote);let t=a::trial(v,idx,q,z,4);
        &&& region::<D>(t.state,z,t.tape,coins,p)
        &&& ({
            let h=g::run(a::world::<D>(),t.env,t.host,t.state,seq![],t.tape);
            &&& h.len()==4 && h[0].public==s::Public::Launched(0) && h[2].public==s::Public::Launched(1)
            &&& forall|i:int|0<=i<2 ==> match #[trigger] v[i].history.offer {
                Some(b) if 0<width<b.len()=>h[2*i+1].public==s::Public::Read(r::Read{address:i as nat,budget:width},
                    r::Answer::Bytes(b.take(width as int),false)),_=>true,
            }
        })
    }),
{
    let z=four(width,vote);let t=a::trial(v,idx,q,z,4);let empty:Seq<u8>=seq![];
    let n=a::world::<D>()(t.state,empty,s::Action::NextLaunch,()).0;
    let r0=r::Read{address:0,budget:width};let m=a::world::<D>()(n,empty,s::Action::Read(r0),()).0;
    let h=a::world::<D>()(m,empty,s::Action::NextLaunch,()).0;
    let r1=r::Read{address:1,budget:width};let last=a::world::<D>()(h,empty,s::Action::Read(r1),()).0;
    assert(n.2.h.drop_last() =~= t.state.2.h);assert(m.2.h.drop_last() =~= n.2.h);assert(h.2.h.drop_last() =~= m.2.h);
    assert(m.2.c.len()==1) by{match r::answer(v.take(1),n.2.c,r0){r::Answer::Bytes(_,_)=>{},_=>{}}}
    assert(h.2.c[1]==r::origin());assert(last.2.h.len()==4);
    assert(v.take(1)[0]==v[0] && v.take(2)[1]==v[1]);
    reveal_with_fuel(region,5);reveal_with_fuel(g::run,5);reveal_with_fuel(a::launches,4);
    assert(g::run(a::world::<D>(),t.env,t.host,t.state,seq![],t.tape)==last.2.h);
    assert(last.2.h[0].public==s::Public::Launched(0) && last.2.h[2].public==s::Public::Launched(1));
    assert forall|i:int|0<=i<2 implies match #[trigger] v[i].history.offer{
        Some(b) if 0<width<b.len()=>last.2.h[2*i+1].public==s::Public::Read(r::Read{address:i as nat,budget:width},
            r::Answer::Bytes(b.take(width as int),false)),_=>true,
    } by {
        if i==0 {if let Some(b)=v[0].history.offer{ assert(b.skip(0) =~= b); }}
        else {assert(i==1);if let Some(b)=v[1].history.offer{ assert(b.skip(0) =~= b); }}
    }
}
pub proof fn certificate<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(
    ws:w::Workers,idx:Seq<Address>,q:e::State<()>,width:nat,vote:spec_fn(s::Trace)->bool,y:bound::Setup<P>,
    rules:o::Rules,nonce:Nonces,id:Ids)
    requires ws.len()>=2,weighted::supported::<N>(ws),
        forall|i:int|0<=i<pop::rows(ws).len() ==> {
            let u=#[trigger] pop::rows(ws)[i].0;
            &&& setup::<N,P>(ws,u,y,rules,nonce,id)
            &&& (y.coins)(u,0).1==nonce(u,0)@ && (y.coins)(u,2).1==nonce(u,1)@
        },
    ensures ({
        let z=four(width,vote);let law=pop::rows(ws);
        &&& weighted::certifies::<N,P,D>(ws,idx,q,z,4,y,rules,|_|true)
        &&& g::shared_bit::passes(law,bound::missed::<N,P,D>(ws,idx,q,z,4,y,port::generator::<P>(rules)))==0
    }),
{
    let z=four(width,vote);let law=pop::rows(ws);
    assert forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 implies
        weighted::covered::<N,P,D>(ws,idx,q,z,4,y,rules)(law[i].0) by{
        let u=law[i].0;rows::enumerated(ws,i);let v=w::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,4);
        let start=(y.port)(u);let x=net::initial::<P>(q,start);let p=plan::<N>(ws,u,nonce,id);
        let coins=Seq::new(4,|j:int|(y.coins)(u,j as nat));
        roster_issue::<N,P>(ws,u,y,rules,nonce,id);rows::views::<N>(ws,u,false);dispatch::initial::<P>(v,idx,q,start);
        row_offer::<N>(ws,u,0);script_region::<D>(v,idx,q,width,vote,coins,p);
        enough::<P,D>(t.state,x,z,t.tape,coins,start,p,rules);
    }
    weighted::ceiling::<N,P,D>(ws,idx,q,z,4,y,rules,|_:w::Rows|true);
    assert((|u:w::Rows|!(|_:w::Rows|true)(u)) =~= (|_:w::Rows|false));
    never(law);
}
proof fn never(law:a::Law<w::Rows>) ensures g::shared_bit::passes(law,|_:w::Rows|false)==0,decreases law.len(),
{if law.len()>0{never(law.drop_last());}}

// The executable precursor uses the measured provider; row policy/output alignment stays an explicit premise.
pub fn provision<S:crate::server::Primitives>(p:&mut S,socket:usize,context:usize,nonce:[u8;32],deployment:&[[u8;32];4],
    q:u32,r:u32,Ghost(ent):Ghost<Entry>)->(out:(Option<crate::provider::Held<S::Handshake>>,port::Reply))
    requires context==ent.context,nonce==ent.nonce,
    ensures ({
        let matches=match out.0 {
            Some(h)=>h.kept().session().key==ent.key && (ent.policy.offer)(ent.key)==Some(h.body()),
            None=>(ent.policy.offer)(ent.key).is_none(),
        };
        &&& matches ==> raw(socket as nat,ent,out.1)
        &&& out.0 matches Some(h) ==> crate::server::bound::<S>(h.kept(),&nonce,deployment,q,r) && h.kept().encoded(h.body())
    }),
{
    let out=port::issue(p,socket,context,nonce,deployment,q,r);
    proof {let ghost ret=out;match ret.0 {
        Some(h)=>{crate::server::offered_binding::<S>(h.kept(),&nonce,deployment,q,r,h.body());
            crate::server::body_valid(h.kept(),h.body());},
        None=>{},
    } match ret.1 {port::Reply::Issued(_,_,_,_)=>{},_=>{}}}
    out
}
pub open spec fn no_launch<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)->bool decreases t.len(){
    if t.len()==0{true}else{match a::env(z,l.0.len())(l.2.h){None=>true,Some((b,signal))=>{
        let act=(z.host)(g::host_history(l.2.h),signal);
        !(act is NextLaunch) && no_launch::<D>(a::world::<D>()(l,b,act,()).0,z,t.skip(1))
    }}}
}
pub proof fn before_launch<P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(l:a::State,x:net::State<P>,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>,rules:o::Rules)
    requires l.2.c.len()==0,no_launch::<D>(l,z,t),dispatch::related::<P>(l,x),t.len()==u.len(),
    ensures port::supply::<P,D>(l,x,rules,z,t,u),decreases t.len(),
{
    if t.len()>0{if let Some((b,signal))=a::env(z,l.0.len())(l.2.h){
        let act=(z.host)(g::host_history(l.2.h),signal);
        let n=a::world::<D>()(l,b,act,()).0;let m=net::world::<P,D>(l.1,port::generator::<P>(rules))(x,b,act,u[0]).0;
        match act{s::Action::Read(q)=>{assert(port::query(x.1.0,q).is_none());},_=>{}}
        port::step::<P,D>(l,x,rules,act,u[0],b);net::transition::<P,D>(l,x,port::generator::<P>(rules),act,b,u[0]);
        before_launch::<P,D>(n,m,z,t.skip(1),u.skip(1),rules)
    }}
}

pub proof fn price<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,real_trials:a::Law<pop::Outside<S,C>>,
    ideal:a::Law<pop::Outside<net::State<P>,net::Coin>>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,width:nat,vote:spec_fn(s::Trace)->bool,nonce:Nonces,id:Ids)
    requires ({
        let z=four(width,vote);let ws=s::roster::<D>(sources,idx,q,z,4);let law=pop::rows(ws);
        &&& ws.len()>=2 && weighted::supported::<N>(ws) && roster::support::mass(ws)>0
        &&& g::shared_bit::identical_law(real_trials,pop::source(ws,z,4,x))
        &&& g::shared_bit::identical_law(ideal,pop::source(ws,z,4,bound::exterior(q,y)))
        &&& forall|i:int|0<=i<law.len() ==> {
            let u=#[trigger] law[i].0;
            &&& setup::<N,P>(ws,u,y,rules,nonce,id)
            &&& (y.coins)(u,0).1==nonce(u,0)@ && (y.coins)(u,2).1==nonce(u,1)@
        }
    }),
    ensures ({
        let z=four(width,vote);let ws=s::roster::<D>(sources,idx,q,z,4);let k=two::scale();
        let l=g::shared_bit::loss(deployed,a::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,4,true,x));
        let target=net::world::<P,D>(idx,port::generator::<P>(rules));
        crate::traffic::dist(k*g::shared_bit::accepts(deployed,real_trials),k*g::shared_bit::accepts(target,ideal))
            <=w::cost::<N>(ws,s::tester::<D>(idx,q,z,4))+k*l
    }),
{
    hide(g::shared_bit::accepts);hide(g::shared_bit::loss);hide(w::cost);hide(s::roster);hide(crate::traffic::dist);
    let z=four(width,vote);let ws=s::roster::<D>(sources,idx,q,z,4);
    certificate::<N,P,D>(ws,idx,q,width,vote,y,rules,nonce,id);
    roster::support::roster::<N>(ws);
    bound::application::<N,P,D,S,C>(deployed,real_trials,ideal,x,y,port::generator::<P>(rules),sources,idx,q,z,4);
}
}
