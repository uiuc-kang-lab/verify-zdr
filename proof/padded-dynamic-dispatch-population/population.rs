//! A single rich public-dispatch vote on every reserved retry tape.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,support,traffic,two,workers as w};
use crate::{comparison as cmp,complete as c,decoding,designation as des,dynamic as x,dynamic_emission as send,
    dynamic_retry as retry,exhaustion as ex,failed,frame_backend as fb,handles,hybrid as h,joint_law as law,
    population,prices,public_charge as boot,queue_game as queue,setup as outer,stops as f,ticket_weights};
verus! {
pub open spec fn raw<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,p:x::Platform<P,fb::Tickets,fb::Permit>,
    tape:Seq<fb::Permit>,fuel:nat,policy:send::Policy)->spec_fn(f::Tape)->bool{
    |t:f::Tape|send::vote_epochs::<D,P>(handles::bank::<N>(s,t),p,tape,fuel,policy)
}
pub proof fn unread<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,p:x::Platform<P,fb::Tickets,fb::Permit>,
    tape:Seq<fb::Permit>,fuel:nat,policy:send::Policy,t:f::Tape,u:f::Tape)
    requires ex::agrees(h::laws(s),t,u,0),
    ensures raw::<N,D,P>(s,p,tape,fuel,policy)(t)==raw::<N,D,P>(s,p,tape,fuel,policy)(u),
{handles::unread(h::laws(s),t,u,0);}
pub open spec fn all<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,p:x::Platform<P,fb::Tickets,fb::Permit>,policy:send::Policy)->nat{
    let vote=raw::<N,D,P>(v.roster,p,v.tape,v.fuel,policy);
    f::tally(h::laws(v.roster),v.plan,|_:bool,t:f::Tape|w::value(vote(t)))
}
pub open spec fn yes<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,p:x::Platform<P,fb::Tickets,fb::Permit>,policy:send::Policy)->w::Values{
    |u:w::Rows|w::value(send::vote::<N,D,P>(v.roster,p,v.tape,v.fuel,policy,u))
}
pub proof fn partition<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,p:x::Platform<P,fb::Tickets,fb::Permit>,policy:send::Policy)
    requires law::admissible(h::laws(v.roster),v.plan),
    ensures ({let ws=h::laws(v.roster);let no=raw::<N,D,P>(v.roster,p,v.tape,v.fuel,policy);
        all::<N,D,_,_,_,_,_,_,_>(v,p,policy)==law::scale(ws,v.plan)*w::integrate(ws,yes::<N,D,_,_,_,_,_,_,_>(v,p,policy))+f::tally(ws,v.plan,f::stops(no))}),
{
    let ws=h::laws(v.roster);let no=raw::<N,D,P>(v.roster,p,v.tape,v.fuel,policy);
    let good=yes::<N,D,_,_,_,_,_,_,_>(v,p,policy);let direct=|_:bool,t:f::Tape|w::value(no(t));let split=decoding::stopped(ws,good,no);
    handles::width(v.roster);
    assert forall|ok:bool,t:f::Tape|t.len()==ws.len() && ok==ex::passed(ws,t,0) implies #[trigger] direct(ok,t)==split(ok,t) by{
        if ok{handles::installed::<N>(v.roster,t);}
    }
    failed::congruent(ws,v.plan,direct,split);decoding::tally(ws,v.plan,good,no);
    let test=|u:w::Rows|send::vote::<N,D,P>(v.roster,p,v.tape,v.fuel,policy,u);
    let map=|u:w::Rows|u;law::roster(ws,v.plan,map,test);population::image(ws,map,test);
    assert(good =~= (|u:w::Rows|w::value(test(map(u)))));
}
pub open spec fn bounds<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,c:c::Params<P>,
    choice:c::Choice,coins:Seq<x::Bytes>,policy:send::Policy,d:nat)->outer::Counts{
    let p=c::active(c,choice,coins);let s=v.roster;let ws=h::laws(s);let k=law::scale(ws,v.plan);
    let gap=w::integrate(ws,|u:w::Rows|send::gap::<N,D,P>(s,p,v.tape,v.fuel,policy,u));
    let cost=f::tally(ws,v.plan,f::stops(f::disagree(c::left_fail(v,c),raw::<N,D,P>(s,p,v.tape,v.fuel,policy))));
    outer::Counts{real:c::count::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,true),ideal:all::<N,D,_,_,_,_,_,_,_>(v,p,policy),
        fee:k*support::mass(ws)*prices::total(v.caps)+d*(k*gap+cost),tapes:law::all(ws,v.plan)}
}
pub proof fn conditional<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,c:c::Params<P>,
    choice:c::Choice,coins:Seq<x::Bytes>,policy:send::Policy,d:nat)
    requires d>0,two::scale()>0,law::admissible(h::laws(v.roster),v.plan),c::good::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,d),
    ensures ({let z=bounds::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,policy,d);d*traffic::dist(z.real,z.ideal)<=z.fee}),
{
    let p=c::active(c,choice,coins);let s=v.roster;let ws=h::laws(s);let k=law::scale(ws,v.plan);
    let q=queue::fresh(());let b=fb::initial();
    let dl=cmp::count::<N,D,_,_,_>(s,p,q,b,v.tape,v.fuel,true);let dr=cmp::count::<N,D,_,_,_>(s,p,q,b,v.tape,v.fuel,false);
    let r=w::integrate(ws,yes::<N,D,_,_,_,_,_,_,_>(v,p,policy));
    let gap=w::integrate(ws,|u:w::Rows|send::gap::<N,D,P>(s,p,v.tape,v.fuel,policy,u));
    let lvote=c::left_fail(v,c);let rvote=raw::<N,D,P>(s,p,v.tape,v.fuel,policy);
    let cost=f::tally(ws,v.plan,f::stops(f::disagree(lvote,rvote)));
    c::split::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,true);
    partition::<N,D,_,_,_,_,_,_,_>(v,p,policy);
    cmp::fixed::<N,D,_,_,_>(s,p,q,b,v.tape,v.fuel,d,v.caps);
    send::successful::<N,D,P>(s,p,v.tape,v.fuel,policy);
    f::failure_bound(ws,v.plan,lvote,rvote);assert(traffic::dist(dl,dl)==0);
    assert(traffic::dist(r,dr)<=gap);
    retry::numeric(d,k,support::mass(ws),prices::total(v.caps),dl,r,dl,dr,0,gap,
        f::tally(ws,v.plan,f::stops(lvote)),f::tally(ws,v.plan,f::stops(rvote)),cost);
}
pub open spec fn live<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,c:c::Params<P>,choice:c::Choice,policy:send::Policy,d:nat)->outer::Counts{
    let f=|cs:Seq<x::Bytes>|bounds::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,policy,d);
    let base=c::live::<N,D,_,_,_,_,_,_,_>(v,c,choice,d);
    outer::Counts{ideal:des::integrate(c.coins,seq![],|cs:Seq<x::Bytes>|f(cs).ideal),
        fee:des::integrate(c.coins,seq![],|cs:Seq<x::Bytes>|f(cs).fee),..base}
}
pub proof fn participant<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,c:c::Params<P>,choice:c::Choice,policy:send::Policy,d:nat)
    requires d>0,c::priced::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),
    ensures ({let w=live::<N,D,_,_,_,_,_,_,_>(v,c,choice,policy,d);d*traffic::dist(w.real,w.ideal)<=w.fee}),
{
    let f=|cs:Seq<x::Bytes>|bounds::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,policy,d);
    let l=|cs:Seq<x::Bytes>|f(cs).real;let r=|cs:Seq<x::Bytes>| f(cs).ideal;let fee=|cs:Seq<x::Bytes>|f(cs).fee;
    let ok=|cs:Seq<x::Bytes>|c::good::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,d);
    let prop=|cs:Seq<x::Bytes>|d*traffic::dist(l(cs),r(cs))<=fee(cs);
    assert forall|cs:Seq<x::Bytes>|#[trigger] ok(cs) implies prop(cs) by{conditional::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,policy,d);}
    des::widen(c.coins,seq![],ok,prop);
    ticket_weights::weighted(c.coins,seq![],l,r,fee,d);
    assert(l =~= (|cs:Seq<x::Bytes>|c::count::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,true)));
}
pub open spec fn mixture<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),
    prefix:spec_fn(U)->crate::actors::Full,api:boot::Interface<Seed,Y,L>,choice:c::Choice,policy:send::Policy,d:nat)->spec_fn((U,Seed))->outer::Counts{
    |u:(U,Seed)|{let(s,c)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){c::Setup::Live(v)=>live::<N,D,_,_,_,_,_,_,_>(v,c,choice,policy,d),
        c::Setup::Stopped(_)=>c::cases::<N,D,_,_,_,_,_,_,_>(s,c,choice,d)}}
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),
    prefix:spec_fn(U)->crate::actors::Full,api:boot::Interface<Seed,Y,L>,choice:c::Choice,policy:send::Policy,d:nat,common:nat)
    requires d>0,outer::balanced(rows,c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
            let u=rows[j].0;let(s,c)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){c::Setup::Live(v)=>c::priced::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),_=>true}},
    ensures ({
        let get=mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,policy,d);
        let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);
        let censored=|u:(U,Seed)|match make(u.0).0{c::Setup::Stopped(st)=>st.censored,_=>false};
        &&& forall|u:(U,Seed)|get(u).real==(#[trigger] old(u)).real && get(u).tapes==old(u).tapes
        &&& outer::mix(rows,common,get,|b:outer::Counts|b.tapes)==common*outer::weight(rows)
        &&& d*traffic::dist(outer::mix(rows,common,get,|b:outer::Counts|b.real),outer::mix(rows,common,get,|b:outer::Counts|b.ideal))<=outer::mix(rows,common,get,|b:outer::Counts|b.fee)
        &&& outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){outer::copies(w,common,get(u).tapes)*get(u).tapes}else{0})==common*outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){w}else{0})
    }),
{
    let get=mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,policy,d);
    let old=c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);
    assert forall|u:(U,Seed)|get(u).real==(#[trigger] old(u)).real && get(u).tapes==old(u).tapes by{
        let(s,c)=make(u.0);match s{c::Setup::Live(_)=>{},c::Setup::Stopped(_)=>{}}
    }
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let b=get(rows[j].0);d*traffic::dist(b.real,b.ideal)<=b.fee && outer::divides(b.tapes,common)} by{
        let u=rows[j].0;let(s,c)=make(u.0);let conf=boot::configured(s,prefix(u.0),u.1,api);
        match conf{c::Setup::Live(v)=>participant::<N,D,_,_,_,_,_,_,_>(v,c,choice,policy,d),
            c::Setup::Stopped(st)=>{assert(s is Stopped);outer::conditional::<N,D,_,_,_,_,_,_>(boot::select(conf),d);}}
    }
    outer::gather(rows,get,common,d);
    outer::marginal(rows,get,common,|u:(U,Seed)|match make(u.0).0{c::Setup::Stopped(st)=>st.censored,_=>false});
}
}
