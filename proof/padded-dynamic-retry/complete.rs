//! One row decoder, one dynamic role rule, and one independent participant coin per candidate.
use vstd::prelude::*;
use confined_boundary::{noise_nk::Primitives,effects::Hash};
use roster::{noise,support,traffic,two,workers as w};
use crate::{actors as a,comparison as cmp,decoding,designation as des,dynamic as x,dynamic_retry as retry,exhaustion as ex,
    failed,frame_backend as fb,hybrid as h,interleaved as i,joint as g,joint_law as law,mixed_application as mixed,population,
    prices,public_charge as boot,public_failure as fail,queue_game as queue,setup as outer,stops};
verus! {
pub type Case<S,K,T,L,R,Y>=boot::Case<S,K,T,L,R,Y>;
pub type Choice=spec_fn(Seq<x::Notice>,g::HostHistory<a::Event>,x::Bytes,nat)->des::Role;
#[verifier::reject_recursive_types(P)]
pub struct Params<P:Primitives>{pub platform:x::Platform<P,fb::Tickets,fb::Permit>,pub coins:Seq<des::Law<x::Bytes>>}
pub open spec fn active<P:Primitives>(c:Params<P>,rule:Choice,coins:Seq<x::Bytes>)->x::Platform<P,fb::Tickets,fb::Permit>{
    x::Platform{coins,designate:rule,base:i::backed(c.platform.base),..c.platform}
}
pub open spec fn observer<P:Primitives>(c:Params<P>)->a::Observer{
    let l=a::initial(c.platform.base.config);(c.platform.observe)(seq![],l.saved,l.inbox)
}
pub open spec fn left_fail<P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>)->spec_fn(stops::Tape)->bool{
    let cfg=c.platform.base.config;let ws=h::laws(v.roster);let proto=a::protocol(cfg,observer(c));
    mixed::failure(v.deployed,proto,c.platform.base.idx.len(),failed::producer(v.real_base,cfg,ws,v.after_real))
}
pub open spec fn right_fail<P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>)->spec_fn(stops::Tape)->bool{
    boot::ideal_vote(v.boot,c.platform.base.config,observer(c),h::laws(v.roster),c.platform.base.idx.len())
}
pub open spec fn ballot<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,arm:bool)->spec_fn(w::Rows)->bool{
    |u:w::Rows|{let p=active(c,choice,coins);let state=cmp::end::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,arm,u);
        (x::setup(p,state).observer.vote)(state.app.history,state.app.actor.1.saved,state.app.actor.1.inbox).0}
}
pub open spec fn trial<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,arm:bool)->stops::Score{
    let ws=h::laws(v.roster);let vote=ballot::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,arm);
    decoding::stopped(ws,|u:w::Rows|w::value(vote(u)),if arm{left_fail(v,c)}else{right_fail(v,c)})
}
pub open spec fn count<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,arm:bool)->nat{
    stops::tally(h::laws(v.roster),v.plan,trial::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,arm))
}
pub proof fn split<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,arm:bool)
    requires law::admissible(h::laws(v.roster),v.plan),
    ensures ({let ws=h::laws(v.roster);let p=active(c,choice,coins);let failure=if arm{left_fail(v,c)}else{right_fail(v,c)};
        count::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,arm)==law::scale(ws,v.plan)*cmp::count::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,arm)+stops::tally(ws,v.plan,stops::stops(failure))}),
{
    let ws=h::laws(v.roster);let vote=ballot::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,arm);
    let yes=|u:w::Rows|w::value(vote(u));let no=if arm{left_fail(v,c)}else{right_fail(v,c)};
    decoding::tally(ws,v.plan,yes,no);
    let map=|u:w::Rows|u;law::roster(ws,v.plan,map,vote);population::image(ws,map,vote);
    assert(yes =~= (|u:w::Rows|w::value(vote(map(u)))));
    assert(law::product(ws,v.plan,yes)==law::scale(ws,v.plan)*w::integrate(ws,yes));
    let p=active(c,choice,coins);
    let inside=|u:w::Rows|{let st=cmp::end::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,arm,u);
        let obs=x::setup(p,st).observer; w::value((obs.vote)(st.app.history,st.app.actor.1.saved,st.app.actor.1.inbox).0)};
    assert(yes =~= inside);
    assert(cmp::count::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,arm)==w::integrate(ws,inside)) by {reveal(cmp::count);}
    assert(cmp::count::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,arm)==w::integrate(ws,yes));
    assert(trial::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,arm)==decoding::stopped(ws,yes,no));
}
pub open spec fn cap<P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,d:nat)->nat{
    let ws=h::laws(v.roster);let cfg=c.platform.base.config;let obs=observer(c);let full=boot::actual(v.boot,cfg,obs,c.platform.base.idx.len());
    law::scale(ws,v.plan)*support::mass(ws)*prices::total(v.caps)+d*boot::fee(ws,v.plan,left_fail(v,c),(a::protocol(cfg,obs).test)(full))
}
pub open spec fn good<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,d:nat)->bool{
    cmp::priced::<N,D,_,_,_>(v.roster,active(c,choice,coins),queue::fresh(()),fb::initial(),v.tape,v.fuel,d,v.caps)
}
pub proof fn conditional<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,d:nat)
    requires d>0,two::scale()>0,law::admissible(h::laws(v.roster),v.plan),good::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,d),
    ensures d*traffic::dist(count::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,true),count::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,false))<=cap(v,c,d),
{
    hide(traffic::dist);let ws=h::laws(v.roster);let cfg=c.platform.base.config;let obs=observer(c);
    let real_vote=left_fail(v,c);let ideal_vote=right_fail(v,c);let dv=stops::disagree(real_vote,ideal_vote);
    let dfee=stops::tally(ws,v.plan,stops::stops(dv));let quota=c.platform.base.idx.len();
    failed::gates(ws,v.plan,dv);let gated=|_:bool,t:stops::Tape|if failed::failure(ex::scan(ws,t,0)).is_some() && dv(t){1nat}else{0nat};
    assert(gated =~= (|_:bool,t:stops::Tape|if failed::failure(ex::scan(ws,t,0)).is_some() && real_vote(t)!=ideal_vote(t){1nat}else{0nat}));
    boot::charged(v.boot,cfg,obs,ws,v.plan,quota,real_vote);stops::failure_bound(ws,v.plan,real_vote,ideal_vote);
    split::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,true);split::<N,D,_,_,_,_,_,_,_>(v,c,choice,coins,false);
    let p=active(c,choice,coins);cmp::fixed::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,d,v.caps);
    let l=cmp::count::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,true);
    let r=cmp::count::<N,D,_,_,_>(v.roster,p,queue::fresh(()),fb::initial(),v.tape,v.fuel,false);
    assert(traffic::dist(l,l)==0 && traffic::dist(r,r)==0) by{reveal(traffic::dist);}
    assert(dfee==crate::exhausted_application::charged(ws,v.plan,real_vote,ideal_vote));
    assert(dfee==boot::fee(ws,v.plan,real_vote,(a::protocol(cfg,obs).test)(boot::actual(v.boot,cfg,obs,quota))));
    retry::numeric(d,law::scale(ws,v.plan),support::mass(ws),prices::total(v.caps),l,r,l,r,0,0,
        stops::tally(ws,v.plan,stops::stops(real_vote)),stops::tally(ws,v.plan,stops::stops(ideal_vote)),dfee);
    assert(law::scale(ws,v.plan)*(0nat+0nat)+dfee==dfee) by(nonlinear_arith);
}
}
verus! {
pub proof fn public_choice<P:Primitives>(c:Params<P>,choice:Choice,coins:Seq<x::Bytes>,ns:Seq<x::Notice>,host:g::HostHistory<a::Event>,signal:x::Bytes,j:nat)
    ensures (active(c,choice,coins).designate)(ns,host,signal,j)==choice(ns,host,signal,j),
{}
pub proof fn tape_mass(ws:w::Workers,plan:law::Plans)
    requires law::admissible(ws,plan),
    ensures stops::tally(ws,plan,|_:bool,_:stops::Tape|1nat)==law::all(ws,plan),
{
    let f=|_:bool,_:stops::Tape|1nat;stops::population(ws,plan,f,1,1);law::denominator(ws,plan);
}
pub open spec fn fixed_value<C>(unit:nat)->spec_fn(Seq<C>)->nat{|_:Seq<C>|unit}
pub proof fn constant<C>(laws:Seq<des::Law<C>>,prefix:Seq<C>,unit:nat)
    ensures des::integrate(laws,prefix,fixed_value(unit))==des::mass(laws)*unit,
    decreases laws.len(),if laws.len()==0{0nat}else{laws[0].len()},
{
    let one=fixed_value::<C>(unit);
    if laws.len()>0 && laws[0].len()>0{
        let row=laws[0];let (x,w)=row.last();let pre=laws.update(0,row.drop_last());let rest=laws.skip(1);
        assert(pre.skip(1) =~= rest);
        constant(pre,prefix,unit);constant(rest,prefix.push(x),unit);
        let n=des::sum(pre[0],des::units());let m=des::mass(rest);
        assert(des::mass(pre)==n*m);assert(des::mass(laws)==(n+w)*m);
        assert(des::integrate(laws,prefix,one)==des::mass(laws)*unit) by(nonlinear_arith)
            requires des::integrate(laws,prefix,one)==des::integrate(pre,prefix,one)+w*des::integrate(rest,prefix.push(x),one),
                des::integrate(pre,prefix,one)==(n*m)*unit,des::integrate(rest,prefix.push(x),one)==m*unit,des::mass(laws)==(n+w)*m;
    }else if laws.len()==0{
        assert(des::mass(laws)==1);assert(des::integrate(laws,prefix,one)==unit);assert(des::mass(laws)*unit==unit) by(nonlinear_arith) requires des::mass(laws)==1;
    }else{
        assert(des::sum(laws[0],des::units())==0);assert(des::mass(laws)==0);
        assert(des::integrate(laws,prefix,one)==0);assert(des::mass(laws)*unit==0) by(nonlinear_arith) requires des::mass(laws)==0;
    }
    assert(des::integrate(laws,prefix,one)==des::mass(laws)*unit);
}
pub open spec fn live<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,d:nat)->outer::Counts{
    let ws=h::laws(v.roster);let mass=des::mass(c.coins);
    let l=|cs:Seq<x::Bytes>|count::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,true);
    let r=|cs:Seq<x::Bytes>|count::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,false);
    outer::Counts{tapes:mass*law::all(ws,v.plan),real:des::integrate(c.coins,seq![],l),
        ideal:des::integrate(c.coins,seq![],r),fee:mass*cap(v,c,d)}
}
pub open spec fn priced<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,d:nat)->bool{
    c.coins.len()==v.roster.len() && law::admissible(h::laws(v.roster),v.plan) && two::scale()>0
    && des::supported(c.coins,seq![],|cs:Seq<x::Bytes>|good::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,d))
}
pub proof fn participant<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:Case<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,d:nat)
    requires d>0,priced::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),
    ensures ({let b=live::<N,D,_,_,_,_,_,_,_>(v,c,choice,d);d*traffic::dist(b.real,b.ideal)<=b.fee &&
        b.tapes==des::integrate(c.coins,seq![],|_:Seq<x::Bytes>|stops::tally(h::laws(v.roster),v.plan,|_:bool,_:stops::Tape|1nat))}),
{
    let ws=h::laws(v.roster);let bound=cap(v,c,d);
    let l=|cs:Seq<x::Bytes>|count::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,true);
    let r=|cs:Seq<x::Bytes>|count::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,false);
    let ok=|cs:Seq<x::Bytes>|good::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,d);
    let goal=|cs:Seq<x::Bytes>|d*traffic::dist(l(cs),r(cs))<=bound;
    assert forall|cs:Seq<x::Bytes>|#[trigger] ok(cs) implies goal(cs) by{conditional::<N,D,_,_,_,_,_,_,_>(v,c,choice,cs,d);}
    des::widen(c.coins,seq![],ok,goal);des::product(c.coins,seq![],l,r,d,bound);
    assert((|_:Seq<x::Bytes>|stops::tally(ws,v.plan,|_:bool,_:stops::Tape|1nat)) =~= fixed_value(stops::tally(ws,v.plan,|_:bool,_:stops::Tape|1nat)));
    tape_mass(ws,v.plan);constant(c.coins,seq![],stops::tally(ws,v.plan,|_:bool,_:stops::Tape|1nat));
}
}
verus! {
pub type Setup<S,K,T,L,R,Y>=boot::Setup<S,K,T,L,R,Y>;
pub open spec fn cases<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(s:Setup<S,K,T,L,R,Y>,c:Params<P>,choice:Choice,d:nat)->outer::Counts{
    match s{Setup::Live(v)=>live::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),
        Setup::Stopped(_)=>outer::counts::<N,D,_,_,_,_,_,_>(boot::select(s),d)}
}
pub proof fn stopped<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(st:outer::Stop,c:Params<P>,choice:Choice,d:nat)
    ensures ({let b=cases::<N,D,_,_,_,_,_,_,_>(Setup::<S,K,T,L,R,Y>::Stopped(st),c,choice,d);let test=a::protocol(st.config,st.observer).test;
        b.tapes==1 && b.real==w::value(test(st.real)) && b.ideal==w::value(test(st.ideal)) && b.fee==if st.censored{d}else{d*traffic::dist(b.real,b.ideal)}}),
{}
pub open spec fn law_counts<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(make:spec_fn(U)->(Setup<S,K,T,L,R,Y>,Params<P>),
    prefix:spec_fn(U)->a::Full,api:boot::Interface<Seed,Y,L>,choice:Choice,d:nat)->spec_fn((U,Seed))->outer::Counts{
    |u:(U,Seed)|{let(s,c)=make(u.0);cases::<N,D,_,_,_,_,_,_,_>(boot::configured(s,prefix(u.0),u.1,api),c,choice,d)}
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,make:spec_fn(U)->(Setup<S,K,T,L,R,Y>,Params<P>),
    prefix:spec_fn(U)->a::Full,api:boot::Interface<Seed,Y,L>,choice:Choice,d:nat,common:nat)
    requires d>0,outer::balanced(rows,law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
            let u=rows[j].0;let(s,c)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){Setup::Live(v)=>priced::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),_=>true}},
    ensures ({
        let get=law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);
        let censored=|u:(U,Seed)|match make(u.0).0{Setup::Stopped(st)=>st.censored,_=>false};
        &&& outer::mix(rows,common,get,|b:outer::Counts|b.tapes)==common*outer::weight(rows)
        &&& d*traffic::dist(outer::mix(rows,common,get,|b:outer::Counts|b.real),outer::mix(rows,common,get,|b:outer::Counts|b.ideal))<=outer::mix(rows,common,get,|b:outer::Counts|b.fee)
        &&& outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){outer::copies(w,common,get(u).tapes)*get(u).tapes}else{0})==common*outer::sum(rows,|u:(U,Seed),w:nat|if censored(u){w}else{0})
    }),
{
    let get=law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {let b=get(rows[j].0);d*traffic::dist(b.real,b.ideal)<=b.fee} by{
        let u=rows[j].0;let(s,c)=make(u.0);let configured=boot::configured(s,prefix(u.0),u.1,api);
        match configured {Setup::Live(v)=>participant::<N,D,_,_,_,_,_,_,_>(v,c,choice,d),
            Setup::Stopped(st)=>outer::conditional::<N,D,_,_,_,_,_,_>(boot::select(configured),d)}
    }
    outer::gather(rows,get,common,d);
    outer::marginal(rows,get,common,|u:(U,Seed)|match make(u.0).0{Setup::Stopped(st)=>st.censored,_=>false});
}
}
verus! {
pub open spec fn channels<N:noise::Primitives>(s:h::Roster,t:stops::Tape,arm:bool)->Seq<crate::machine::Channel>{
    h::channels::<N>(s,decoding::selected(h::laws(s),t),arm)
}
proof fn unselected<N:noise::Primitives>(s:h::Roster,t:stops::Tape,u:stops::Tape,j:nat,arm:bool)
    requires t.len()==s.len(),des::other(t,u,j),
    ensures des::other(channels::<N>(s,t,arm),channels::<N>(s,u,arm),j),channels::<N>(s,t,arm).len()==s.len(),
    decreases s.len(),
{
    if s.len()>0{
        let a=t.drop_last();let b=u.drop_last();let pre=s.drop_last();
        assert forall|k:int|0<=k<a.len() && k!=j implies #[trigger] a[k]==b[k] by{assert(a[k]==t[k] && b[k]==u[k]);}
        unselected::<N>(pre,a,b,j,arm);
        let ca=channels::<N>(s,t,arm);let cb=channels::<N>(s,u,arm);
        let ws=h::laws(s);let wp=h::laws(pre);
        assert(ws==wp.push(h::carrier(s.last())));assert(ws.drop_last() =~= wp);assert(ws.len()>0 && t.len()>0 && u.len()>0);
        assert(decoding::selected(ws,t)==decoding::selected(wp,a).push(decoding::pick(ws.last().law,t.last().0,t.last().1)));
        assert(decoding::selected(ws,u)==decoding::selected(wp,b).push(decoding::pick(ws.last().law,u.last().0,u.last().1)));
        assert(decoding::selected(h::laws(s),t).drop_last() =~= decoding::selected(h::laws(pre),a));
        assert(decoding::selected(h::laws(s),u).drop_last() =~= decoding::selected(h::laws(pre),b));
        assert forall|k:int|0<=k<s.len() && k!=j implies #[trigger] ca[k]==cb[k] by{
            if k<pre.len(){assert(ca[k]==channels::<N>(pre,a,arm)[k] && cb[k]==channels::<N>(pre,b,arm)[k]);}
            else{assert(t.last()==u.last());}
        }
    }
}
// A changed candidate can have different successful entropy words AND different participant coins.
// Neither can influence the stopped prefix through that candidate's reached role mark.
pub proof fn blind_cut<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,c:Params<P>,choice:Choice,left:Seq<x::Bytes>,right:Seq<x::Bytes>,
    t:stops::Tape,u:stops::Tape,arm:bool,j:nat,permits:Seq<fb::Permit>,fuel:nat)
    requires t.len()==s.len(),s.len()==left.len(),s.len()==c.platform.base.idx.len(),des::other(t,u,j),des::other(left,right,j),
        ex::passed(h::laws(s),t,0),ex::passed(h::laws(s),u,0),
    ensures ({
        let a=active(c,choice,left);let b=active(c,choice,right);
        let init=|p:x::Platform<P,fb::Tickets,fb::Permit>|crate::machine::initial(x::initial(p,queue::fresh(()),fb::initial(),permits),s.len());
        x::before::<D,_,_,_>(channels::<N>(s,t,arm),a,init(a),j,fuel)==x::before::<D,_,_,_>(channels::<N>(s,u,arm),b,init(b),j,fuel)
    }),
{
    unselected::<N>(s,t,u,j,arm);let a=active(c,choice,left);let b=active(c,choice,right);
    let st=crate::machine::initial(x::initial(a,queue::fresh(()),fb::initial(),permits),s.len());
    assert(x::aligned(channels::<N>(s,t,arm),st));
    assert(b==x::Platform{coins:right,..a});
    x::independent::<D,_,_,_>(channels::<N>(s,t,arm),channels::<N>(s,u,arm),a,right,st,j,fuel);
}
}
