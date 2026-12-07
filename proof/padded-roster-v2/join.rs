//! Whole V2 histories for the bounded public reader and its two exterior couplings.
use vstd::prelude::*;
use crate::{mixture as m,noise,routing as r,traffic,two,workers as w};
use joint_game as g;
use g::shared_bit as b;
verus! {
pub type State=(w::Views,Seq<r::Cursor>);
pub type Trial=g::Trial<State,(),r::Event,(),r::Read>;
pub type Pair<S,C>=g::Pair<S,State,C,(),r::Event,(),r::Read>;
pub type Law<X>=Seq<(X,nat)>;
pub open spec fn events(h:g::History<r::Event>)->r::History {h.map(|_:int,row:g::Round<r::Event>|row.public)}
pub open spec fn public_events(h:g::HostHistory<r::Event>)->r::History {h.map(|_:int,row:(g::Bytes,r::Event)|row.1)}
pub open spec fn world()->g::World<State,(),r::Event,(),r::Read> {
    |s:State,_:(),q:r::Read,_:()|{let a=r::answer(s.0,s.1,q);((s.0,r::next(s.1,q,a)),(q,a),seq![])}
}
pub open spec fn env(p:r::Policy)->g::Env<r::Event,()> {
    |h:g::History<r::Event>|if (p.choose)(events(h)).is_some(){Some(((),seq![]))}else{None}
}
pub open spec fn host(p:r::Policy)->g::Host<r::Event,r::Read> {
    |h:g::HostHistory<r::Event>,_:g::Bytes|(p.choose)(public_events(h)).unwrap()
}
pub open spec fn trial(v:w::Views,p:r::Policy,fuel:nat)->Trial {
    g::Trial{state:(v,r::initial(v.len())),env:env(p),host:host(p),
        test:|h:g::History<r::Event>|(p.vote)(events(h)),tape:Seq::new(fuel,|_:int|())}
}
pub proof fn replay(s:State,h:g::History<r::Event>,p:r::Policy,tape:Seq<()>)
    ensures events(g::run(world(),env(p),host(p),s,h,tape))==r::run(s.0,s.1,events(h),p,tape.len()),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(q)=(p.choose)(events(h)) {
            assert(public_events(g::host_history(h)) =~= events(h));
            let a=r::answer(s.0,s.1,q);let state=(s.0,r::next(s.1,q,a));
            let row=g::Round{signal:seq![],public:(q,a),private:seq![]};
            assert(events(h.push(row)) =~= events(h).push((q,a)));
            replay(state,h.push(row),p,tape.skip(1));
        }
    }
}
pub open spec fn local<P:noise::Primitives>(x:m::Case,arm:bool,test:spec_fn(Trial)->bool)->nat {
    w::integrate(x.roster,|u:w::Rows|w::value(test(trial(w::views::<P>(x.roster,u,arm),x.policy,x.fuel))))
}
pub open spec fn selection<P:noise::Primitives>(s:m::Cases,d:nat,arm:bool,test:spec_fn(Trial)->bool)->nat {
    m::sum(s,|x:m::Case|m::copies(x,d)*local::<P>(x,arm,test))
}
pub open spec fn passes(t:Trial)->bool {(t.test)(g::run(world(),t.env,t.host,t.state,seq![],t.tape))}
pub proof fn selected<P:noise::Primitives>(s:m::Cases,d:nat,arm:bool)
    ensures selection::<P>(s,d,arm,|t:Trial|passes(t))==m::count::<P>(s,d,arm),
        selection::<P>(s,d,arm,|_:Trial|true)==m::population(s,d),
{
    let test=|t:Trial|passes(t);
    assert forall|x:m::Case|#[trigger] local::<P>(x,arm,test)==w::endpoint::<P>(x.roster,m::tester(x),arm) by {
        let val=|u:w::Rows|w::value(passes(trial(w::views::<P>(x.roster,u,arm),x.policy,x.fuel)));
        let route=|u:w::Rows|w::value(m::tester(x)(w::views::<P>(x.roster,u,arm)));
        let get=|u:w::Rows|w::value(test(trial(w::views::<P>(x.roster,u,arm),x.policy,x.fuel)));
        let judge=m::tester(x);
        assert(get =~= val);
        assert(local::<P>(x,arm,test)==w::integrate(x.roster,get));
        assert(route =~= (|u:w::Rows|w::value(judge(w::views::<P>(x.roster,u,arm)))));
        assert(w::endpoint::<P>(x.roster,judge,arm)==w::integrate(x.roster,route));
        assert(val =~= route) by {
            assert forall|u:w::Rows| #[trigger] val(u)==route(u) by {
                let v=w::views::<P>(x.roster,u,arm);let t=trial(v,x.policy,x.fuel);
                replay(t.state,seq![],x.policy,t.tape);
                assert(events(seq![]) =~= seq![]);
            }
        }
    }
    assert((|x:m::Case|m::copies(x,d)*local::<P>(x,arm,test)) =~=
        (|x:m::Case|m::copies(x,d)*w::endpoint::<P>(x.roster,m::tester(x),arm)));
    let yes=|_:Trial|true;
    assert forall|x:m::Case|#[trigger] local::<P>(x,arm,yes)==w::integrate(x.roster,|_:w::Rows|1nat) by {
        assert((|u:w::Rows|w::value(yes(trial(w::views::<P>(x.roster,u,arm),x.policy,x.fuel)))) =~= (|_:w::Rows|1nat));
    }
    assert((|x:m::Case|m::copies(x,d)*local::<P>(x,arm,yes)) =~=
        (|x:m::Case|m::copies(x,d)*w::integrate(x.roster,|_:w::Rows|1nat)));
}
pub proof fn both_mass<S,C>(pairs:Law<Pair<S,C>>)
    ensures b::passes(g::pushforward(pairs,|p|g::ltrial(p)),|_|true)==
        b::passes(g::pushforward(pairs,|p|g::rtrial(p)),|_|true),decreases pairs.len(),
{
    if pairs.len()>0 {
        let prior=pairs.drop_last();both_mass(prior);
        assert(g::pushforward(pairs,|p|g::ltrial(p)).drop_last() =~= g::pushforward(prior,|p|g::ltrial(p)));
        assert(g::pushforward(pairs,|p|g::rtrial(p)).drop_last() =~= g::pushforward(prior,|p|g::rtrial(p)));
    }
}
// This is equality of all Boolean tests on complete trials, including policies, initial state and horizon.
pub open spec fn matches<P:noise::Primitives>(rows:Law<Trial>,s:m::Cases,d:nat,arm:bool)->bool {
    forall|test:spec_fn(Trial)->bool| #[trigger] b::passes(rows,test)==selection::<P>(s,d,arm,test)
}
proof fn singleton<X>(x:X,f:spec_fn(X)->bool)
    ensures b::passes(seq![(x,1nat)],f)==(if f(x){1nat}else{0nat}),
{
    let one=seq![(x,1nat)];let zero:Law<X>=seq![];
    assert(one.drop_last() =~= zero);assert(one.last()==(x,1nat));
    assert(b::passes(zero,f)==0);
    assert(b::passes(one,f)==b::passes(one.drop_last(),f)+one.last().1*(if f(one.last().0){1nat}else{0nat}));
}
// Equal total weight cannot certify a coupling that swaps the retained test.
pub proof fn swapped_test<P:noise::Primitives>()
    ensures ({
        let stop=|_:r::History|None::<r::Read>;
        let accept=r::Policy{choose:stop,vote:|_|true};
        let reject=r::Policy{choose:stop,vote:|_|false};
        let cases=seq![m::Case{roster:seq![],policy:accept,fuel:0,weight:1}];
        let wrong=seq![(trial(seq![],reject,0),1nat)];
        b::passes(wrong,|_|true)==selection::<P>(cases,1,false,|_|true)
          && !matches::<P>(wrong,cases,1,false)
    }),
{
    let stop=|_:r::History|None::<r::Read>;
    let accept=r::Policy{choose:stop,vote:|_|true};
    let reject=r::Policy{choose:stop,vote:|_|false};
    let x=m::Case{roster:seq![],policy:accept,fuel:0,weight:1};
    let cases=seq![x];let wrong=seq![(trial(seq![],reject,0),1nat)];
    let vote=|t:Trial|passes(t);
    assert(m::mass(x)==1 && m::copies(x,1)==1);
    assert(wrong.drop_last() =~= seq![]);assert(cases.drop_last() =~= seq![]);
    let empty:w::Workers=seq![];let u:w::Rows=seq![];
    let t=trial(seq![],reject,0);let correct=trial(seq![],accept,0);
    assert(t.tape.len()==0 && correct.tape.len()==0);
    assert(!vote(t) && vote(correct));
    assert(wrong.last()==(t,1nat) && cases.last()==x);
    assert(w::views::<P>(empty,u,false) =~= seq![]);
    assert(local::<P>(x,false,vote)==1);
    assert(local::<P>(x,false,|_|true)==1);
    reveal_with_fuel(m::sum,2);
    assert(selection::<P>(cases,1,false,vote)==1);
    singleton(t,vote);singleton(t,|_:Trial|true);
    assert(b::passes(wrong,vote)==0);
    assert(selection::<P>(cases,1,false,|_:Trial|true)==1);
    if matches::<P>(wrong,cases,1,false) {
        assert(selection::<P>(cases,1,false,vote)==b::passes(wrong,vote));
    }
}
pub proof fn exterior<P:noise::Primitives,S,C>(outside:g::World<S,C,r::Event,(),r::Read>,pairs:Law<Pair<S,C>>,
    actual:Law<g::Trial<S,C,r::Event,(),r::Read>>,s:m::Cases,d:nat,arm:bool)
    requires b::identical_law(actual,g::pushforward(pairs,|p|g::ltrial(p))),
        matches::<P>(g::pushforward(pairs,|p|g::rtrial(p)),s,d,arm),
    ensures ({
        let a=b::accepts(outside,actual);let middle=m::count::<P>(s,d,arm);let cost=b::loss(outside,world(),pairs);
        a<=middle+cost && middle<=a+cost && b::passes(actual,|_|true)==m::population(s,d)
    }),
{
    let l=g::pushforward(pairs,|p|g::ltrial(p));let rr=g::pushforward(pairs,|p|g::rtrial(p));
    let vote=|t:g::Trial<S,C,r::Event,(),r::Read>|(t.test)(g::run(outside,t.env,t.host,t.state,seq![],t.tape));
    assert(b::passes(actual,vote)==b::passes(l,vote));
    assert((|t|if vote(t){1nat}else{0nat}) =~= (|t|g::bit(outside,t)));
    let test=|t:Trial|passes(t);
    assert((|t:Trial|if test(t){1nat}else{0nat}) =~= (|t:Trial|g::bit(world(),t)));
    assert(b::passes(rr,test)==selection::<P>(s,d,arm,test));
    both_mass(pairs);
    assert(b::passes(actual,|_|true)==b::passes(l,|_|true));
    assert(b::passes(rr,|_|true)==selection::<P>(s,d,arm,|_:Trial|true));
    selected::<P>(s,d,arm);
    g::joint_bound(outside,world(),pairs);
}
pub open spec fn budget(k:nat,e:nat,l:nat,r:nat)->nat {e+k*(l+r)}
proof fn add_cost(k:nat,a:nat,x:nat,y:nat,z:nat,e:nat,l:nat,r:nat)
    requires a<=x+l,x<=a+l,y<=z+r,z<=y+r,traffic::dist(k*x,k*y)<=e,
    ensures traffic::dist(k*a,k*z)<=budget(k,e,l,r),
{
    assert(k*a<=k*x+k*l && k*x<=k*a+k*l && k*y<=k*z+k*r && k*z<=k*y+k*r)
        by(nonlinear_arith) requires a<=x+l,x<=a+l,y<=z+r,z<=y+r;
    assert(k*(l+r)==k*l+k*r) by(nonlinear_arith);
}
pub proof fn application<P:noise::Primitives,S,C,R,T>(
    deployed:g::World<S,C,r::Event,(),r::Read>,ideal:g::World<R,T,r::Event,(),r::Read>,
    real_trials:Law<g::Trial<S,C,r::Event,(),r::Read>>,ideal_trials:Law<g::Trial<R,T,r::Event,(),r::Read>>,
    left:Law<Pair<S,C>>,right:Law<Pair<R,T>>,s:m::Cases,d:nat)
    requires m::admissible::<P>(s,d),m::total_weight(s)>0,
        b::identical_law(real_trials,g::pushforward(left,|p|g::ltrial(p))),
        b::identical_law(ideal_trials,g::pushforward(right,|p|g::ltrial(p))),
        matches::<P>(g::pushforward(left,|p|g::rtrial(p)),s,d,true),
        matches::<P>(g::pushforward(right,|p|g::rtrial(p)),s,d,false),
    ensures ({
        let k=two::scale();let a=b::accepts(deployed,real_trials);let z=b::accepts(ideal,ideal_trials);
        let cost=budget(k,m::charge::<P>(s,d),b::loss(deployed,world(),left),b::loss(ideal,world(),right));
        traffic::dist(k*a,k*z)<=cost && m::population(s,d)==d*m::total_weight(s)
          && b::passes(real_trials,|_|true)==m::population(s,d) && b::passes(ideal_trials,|_|true)==m::population(s,d)
    }),
{
    let k=two::scale();let a=b::accepts(deployed,real_trials);let z=b::accepts(ideal,ideal_trials);
    let x=m::count::<P>(s,d,true);let y=m::count::<P>(s,d,false);let e=m::charge::<P>(s,d);
    let l=b::loss(deployed,world(),left);let r=b::loss(ideal,world(),right);
    exterior::<P,S,C>(deployed,left,real_trials,s,d,true);
    exterior::<P,R,T>(ideal,right,ideal_trials,s,d,false);
    m::compare::<P>(s,d);
    add_cost(k,a,x,y,z,e,l,r);
}
}
