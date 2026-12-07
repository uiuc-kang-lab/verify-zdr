//! Deterministic agreement before the first opening needs no enrolled operands or participant tapes.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,support,workers as w};
use crate::{actors as a,complete as c,designation as des,dynamic as x,dynamic_emission as send,emission as e,
    envelope as fee,frame_backend as fb,hybrid as h,ideal_sender,interleaved as i,joint as g,schedule,timed};
verus! {
pub open spec fn vacant(s:send::State)->bool{
    let roles=s.app.roles;let own=s.own;
    &&& s.app.app.seats.len()==0 && send::starts(own)==0 && roles.len()<=1
    &&& own.contains(send::Move::Mark(0,des::Role::Honest))==(roles==seq![des::Role::Honest])
    &&& own.contains(send::Move::Mark(0,des::Role::Corrupt))==(roles==seq![des::Role::Corrupt])
    &&& forall|k:nat|!(#[trigger] own.contains(send::Move::Honest(k)))
    &&& forall|k:nat|!(#[trigger] own.contains(send::Move::Ordinary(k)))
}
pub open spec fn host_agrees<P:Primitives>(p:send::Platform<P>,z:send::Policy,s:send::State,t:g::Bytes)->bool{
    let hist=g::host_history(s.app.app.history);
    (z.host)(s.app.notes,hist,t)==(x::setup(p,s.app).observer.host)(hist,t)
}
// A dry evaluation uses no roster row or candidate coins. The common environment includes the
// candidate host in its quota guard, so evaluate before either turn-specific launch guard.
pub open spec fn prefix<D:Hash,P:Primitives>(p:send::Platform<P>,z:send::Policy,s:send::State,n:nat)->bool decreases n{
    let u=s.app.app;let cfg=x::setup(p,s.app);
    if n==0 || u.tape.len()==0{true}else{match timed::environment(a::protocol(cfg.config,cfg.observer),cfg.idx.len())(u.history){
        None=>true,Some((b,t))=>{
            let act=(z.host)(s.app.notes,g::host_history(u.history),t);
            let which=send::chosen(z,p,s,t,act);
            (if act matches timed::Action::Ordinary(schedule::Action::NextLaunch) && cfg.idx.len()==0{true}
            else if which is Honest || which is Ordinary{if n==1{true}else{false}}
            else{prefix::<D,_>(p,z,send::apply::<D,_>(seq![],p,s,b,t,act,which), (n-1) as nat)})
            && host_agrees(p,z,s,t)
        }
    }}
}
proof fn ordinary_action<P:Primitives>(p:send::Platform<P>,s:send::State,z:send::Policy,b:g::Bytes,t:g::Bytes,act:e::Action)
    requires vacant(s),
    ensures send::chosen(z,p,s,t,act)==send::expected(s.app,x::task(p,s.app,b,t,act)),
        send::chosen(z,p,s,t,act) is Public || send::chosen(z,p,s,t,act) is Mark || send::chosen(z,p,s,t,act) is Honest || send::chosen(z,p,s,t,act) is Ordinary,
{
    let u=s.app;let roles=u.roles;
    if act matches timed::Action::Ordinary(schedule::Action::NextLaunch){
        if roles.len()==1{assert(roles =~= seq![roles[0]]);match roles[0]{des::Role::Corrupt=>{},des::Role::Honest=>{}}}
    }else{
        let cfg=x::setup(p,u);
        match (cfg.route)(i::phases(u.app),g::host_history(u.app.history),act){_=>{}}
        assert(i::plan(cfg,u.app,b,act)==i::Plan::Show);
        match (z.emit)(u.notes,g::host_history(u.app.history),t,act,s.own){
            send::Move::Send(c,_)=>{assert(!s.own.contains(send::Move::Honest(c.socket)));},
            send::Move::Return(k,_)=>{assert(!s.own.contains(send::Move::Ordinary(k)));},_=>{}
        }
    }
}
proof fn member<T>(s:Seq<T>,v:T,u:T)
    ensures s.push(v).contains(u)==(s.contains(u) || v==u),
{
    if s.push(v).contains(u){let j=choose|j:int|0<=j<s.push(v).len() && s.push(v)[j]==u;
        if j<s.len(){assert(s[j]==u);}else{assert(v==u);}}
    if s.contains(u){let j=choose|j:int|0<=j<s.len() && s[j]==u;assert(s.push(v)[j]==u);}
    if v==u{assert(s.push(v)[s.len() as int]==u);}
}
proof fn remains<D:Hash,P:Primitives>(p:send::Platform<P>,s:send::State,z:send::Policy,b:g::Bytes,t:g::Bytes,act:e::Action)
    requires vacant(s),send::chosen(z,p,s,t,act) is Mark || send::chosen(z,p,s,t,act) is Public,
    ensures vacant(send::apply::<D,_>(seq![],p,s,b,t,act,send::chosen(z,p,s,t,act))),
{
    let v=send::chosen(z,p,s,t,act);
    ordinary_action(p,s,z,b,t,act);
    s.own.lemma_filter_push(v,|v:send::Move|v is Honest || v is Ordinary);
    assert forall|k:nat|!(#[trigger] s.own.push(v).contains(send::Move::Honest(k))) by{member(s.own,v,send::Move::Honest(k));}
    assert forall|k:nat|!(#[trigger] s.own.push(v).contains(send::Move::Ordinary(k))) by{member(s.own,v,send::Move::Ordinary(k));}
    member(s.own,v,send::Move::Mark(0,des::Role::Honest));member(s.own,v,send::Move::Mark(0,des::Role::Corrupt));
    assert(send::starts(s.own.push(v))==0);
    let next=send::apply::<D,_>(seq![],p,s,b,t,act,v);
    assert(next.own==s.own.push(v));
    if let send::Move::Mark(j,r)=v{
        assert(next.app.app.seats==s.app.app.seats);assert(next.app.roles==s.app.roles.push(r));
        assert(s.app.roles.len()==0 && j==0);assert(s.app.roles.push(r) =~= seq![r]);
        assert(!s.own.contains(send::Move::Mark(0,des::Role::Honest)) && !s.own.contains(send::Move::Mark(0,des::Role::Corrupt)));
        assert(seq![des::Role::Corrupt][0]!=seq![des::Role::Honest][0]);
        match r{des::Role::Honest=>{
            assert(next.own.contains(send::Move::Mark(0,des::Role::Honest)) && !next.own.contains(send::Move::Mark(0,des::Role::Corrupt)));
        },des::Role::Corrupt=>{
            assert(next.own.contains(send::Move::Mark(0,des::Role::Corrupt)) && !next.own.contains(send::Move::Mark(0,des::Role::Honest)));
        }}
    }else{
        assert(v is Public);
        assert(next.app.app.seats==s.app.app.seats);assert(next.app.roles==s.app.roles);
    }
    assert(next.app.app.seats.len()==0);
    assert(next.app.roles.len()<=1);
    assert(next.own.contains(send::Move::Mark(0,des::Role::Honest))==(next.app.roles==seq![des::Role::Honest]));
    assert(next.own.contains(send::Move::Mark(0,des::Role::Corrupt))==(next.app.roles==seq![des::Role::Corrupt]));
}
pub proof fn all_epochs<D:Hash,P:Primitives>(p:send::Platform<P>,coins:Seq<x::Bytes>,es:e::Epochs,z:send::Policy,s:send::State,n:nat,cut:nat)
    requires vacant(s),prefix::<D,_>(p,z,s,n),
    ensures send::first::<D,_>(es,x::Platform{coins,..p},s,z,n,cut).is_none(),decreases n,
{
    let q=x::Platform{coins,..p};let u=s.app.app;let cfg=x::setup(p,s.app);
    assert(x::setup(q,s.app)==cfg);
    if n>0 && u.tape.len()>0{
        if let Some((b,t))=timed::environment(a::protocol(cfg.config,cfg.observer),cfg.idx.len())(u.history){
            let act=(z.host)(s.app.notes,g::host_history(u.history),t);
            assert(host_agrees(p,z,s,t));
            if !(act matches timed::Action::Ordinary(schedule::Action::NextLaunch) && cfg.idx.len()==0){
                assert(i::turn(cfg,u)==Some((b,t,act)));assert(send::turn(q,z,s)==Some((b,t,act)));
                ordinary_action(q,s,z,b,t,act);let v=send::chosen(z,p,s,t,act);
                assert(send::chosen(z,q,s,t,act)==v);
                assert(send::labels(q,z,s).0==send::labels(q,z,s).1);
                if n>1{
                    assert(v is Mark || v is Public);
                    let next=send::apply::<D,_>(seq![],p,s,b,t,act,v);
                    assert(send::apply::<D,_>(es,q,s,b,t,act,v)==next);
                    remains::<D,_>(p,s,z,b,t,act);all_epochs::<D,_>(p,coins,es,z,next,(n-1) as nat,cut+1);
                }else{reveal_with_fuel(send::first,2);}
            }else{assert(send::labels(q,z,s)==(None,None));}
        }
    }
}
pub open spec fn saved<D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,choice:c::Choice,z:send::Policy)->bool{
    let p=c::active(params,choice,seq![]);prefix::<D,P>(p,z,send::start(p,v.tape),v.fuel)
}
pub proof fn weighted<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,params:c::Params<P>,choice:c::Choice,z:send::Policy,workers:nat,per_worker:nat)
    ensures ({let ws=h::laws(v.roster);let saved=saved::<D,_,_,_,_,_,_,_>(v,params,choice,z);
        let limit=fee::Limits{workers,per_worker,first:if saved{0nat}else{support::mass(ws)},exhausted:fee::failed_mass(ws,v.plan)};
        des::supported(params.coins,seq![],fee::residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,z,limit))
    }),
{
    let p=c::active(params,choice,seq![]);let begin=send::start(p,v.tape);let ws=h::laws(v.roster);
    let ok=saved::<D,_,_,_,_,_,_,_>(v,params,choice,z);
    let limit=fee::Limits{workers,per_worker,first:if ok{0nat}else{support::mass(ws)},exhausted:fee::failed_mass(ws,v.plan)};
    if !ok{fee::fallback::<N,D,_,_,_,_,_,_,_>(v,params,choice,z,limit);}else{
        assert(vacant(begin)) by{reveal_with_fuel(Seq::filter,2);}
        let good=fee::residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,z,limit);
        assert forall|cs:Seq<x::Bytes>|#[trigger] good(cs) by{
            let q=c::active(params,choice,cs);
            assert(q==x::Platform{coins:cs,..p});assert(send::start(q,v.tape)==begin);
            let gap=|u:w::Rows|send::gap::<N,D,_>(v.roster,q,v.tape,v.fuel,z,u);
            assert(gap =~= (|_:w::Rows|0nat)) by{
                assert forall|u:w::Rows|#[trigger] gap(u)==0 by{
                    all_epochs::<D,_>(p,cs,ideal_sender::retained_epochs(h::channels::<N>(v.roster,u,false)),z,begin,v.fuel,0);
                }
            }
            support::constant(ws,0);
        }
        let full=fee::Limits{first:support::mass(ws),..limit};
        let all=fee::residuals::<N,D,_,_,_,_,_,_,_>(v,params,choice,z,full);
        fee::fallback::<N,D,_,_,_,_,_,_,_>(v,params,choice,z,full);
        des::widen(params.coins,seq![],all,good);
    }
}
}
