//! Failure continuations may consume the reached report, never the reserved tape.
use vstd::prelude::*;
use crate::{actors as a,exhaustion as e,joint as g,joint_law as law,mixed_application as app,
    stops,timed as time,workers as w};

verus! {
pub open spec fn successful_keys(s:Seq<e::Mark>)->nat decreases s.len(){
    if s.len()==0{0}else{successful_keys(s.skip(1))+if s[0].side==e::Side::Key && s[0].accepted{1nat}else{0nat}}
}
pub struct Failure {pub worker:nat,pub earlier:Seq<e::Mark>,pub exhausted:e::Mark}
pub open spec fn failure(cut:e::Cut)->Option<Failure> {
    if cut.end==e::End::Exhausted && cut.seen.len()>0{
        Some(Failure{worker:successful_keys(cut.seen),earlier:cut.seen.drop_last(),exhausted:cut.seen.last()})
    }else{None}
}
// A shared instance can withhold every diagnostic. A richer release is fixed
// at setup and can use only the reached branch/count report.
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(K)]
pub struct Continuation<B,K>{pub fresh:B,pub resume:spec_fn(Failure)->(B,Seq<K>)}
pub open spec fn from_notice<S,B,K>(platform:S,c:a::Config,x:Continuation<B,K>,notice:Option<Failure>)->((S,a::System<B>),Seq<K>){
    let (backend,coins)=match notice{Some(r)=>(x.resume)(r),None=>(x.fresh,seq![])};
    ((platform,(backend,a::initial(c))),coins)
}
pub open spec fn initialize<S,B,K>(platform:S,c:a::Config,x:Continuation<B,K>,cut:e::Cut)->((S,a::System<B>),Seq<K>){
    from_notice(platform,c,x,failure(cut))
}
// A concrete backend initializer retains the reached startup diagnostic and
// uses its preconfigured continuation coins. Neither contains unused words.
pub open spec fn recorded<B,K>(backend:B,coins:Seq<K>)->Continuation<(B,Option<Failure>),K>{
    Continuation{fresh:(backend,None),resume:|f:Failure|((backend,Some(f)),coins)}
}
pub open spec fn producer<S,B,K>(platform:S,c:a::Config,ws:w::Workers,x:Continuation<B,K>)->app::Failure<(S,a::System<B>),K>{
    |t:stops::Tape|initialize(platform,c,x,e::scan(ws,t,0))
}
pub fn reached(inputs:&[e::Input],Ghost(ws):Ghost<w::Workers>,Ghost(t):Ghost<stops::Tape>)->(out:Option<Vec<e::Report>>)
    requires e::valid(ws,t,inputs@),
    ensures out.is_some()==(!e::passed(ws,t,0)),
        out matches Some(reports) ==> {
            let r=failure(e::scan(ws,t,0));
            &&& r.is_some() && e::marks(reports@)==r.unwrap().earlier.push(r.unwrap().exhausted)
            &&& !r.unwrap().exhausted.accepted && forall|j:int|0<=j<r.unwrap().earlier.len() ==> #[trigger] r.unwrap().earlier[j].accepted
        },
{
    let (reports,end)=e::drive(inputs,Ghost(ws),Ghost(t));
    proof{
        e::classified(ws,t,0);let cut=e::scan(ws,t,0);
        if end==e::End::Exhausted{
            assert(cut.seen.drop_last().push(cut.seen.last()) =~= cut.seen);
            assert forall|j:int|0<=j<cut.seen.drop_last().len() implies #[trigger] cut.seen.drop_last()[j].accepted by {
                assert(cut.seen[j]==cut.seen.drop_last()[j]);
            }
        }
    }
    match end{e::End::Exhausted=>Some(reports),_=>None}
}
pub open spec fn index(ws:w::Workers,t:stops::Tape,i:nat)->Option<(nat,e::Side)> decreases ws.len()-i{
    if i>=ws.len() || i>=t.len(){None}else{
        let p=ws[i as int].law;let(x,y)=t[i as int];
        if law::first(law::bound(p),x).is_none(){Some((i,e::Side::Context))}
        else if law::first(roster::product::rows::width(p),y).is_none(){Some((i,e::Side::Key))}
        else{index(ws,t,i+1)}
    }
}
pub proof fn located(ws:w::Workers,t:stops::Tape,i:nat)
    requires t.len()==ws.len(),
    ensures ({
        let rep=failure(e::scan(ws,t,i));index(ws,t,i)==match rep{Some(f)=>Some((i+f.worker,f.exhausted.side)),None=>None}
    }),
    decreases ws.len()-i,
{
    e::classified(ws,t,i);
    if i<ws.len(){
        let cut=e::scan(ws,t,i);
        let(a,b)=t[i as int];let p=ws[i as int].law;
        if stops::pass(p,a,b){
            located(ws,t,i+1);let rest=e::scan(ws,t,i+1);let s=cut.seen;
            assert(s.skip(1).skip(1) =~= rest.seen);
            assert(successful_keys(s)==1+successful_keys(rest.seen)) by{reveal_with_fuel(successful_keys,2);}
            if rest.end==e::End::Exhausted{assert(s.last()==rest.seen.last());}
        }else{reveal_with_fuel(successful_keys,3);}
    }
}
pub open spec fn notice(reports:Option<Vec<e::Report>>)->Option<Failure>{
    match reports{Some(v)=>failure(e::Cut{seen:e::marks(v@),end:e::End::Exhausted}),None=>None}
}
// The actual draw adapter and the application builder meet at this returned
// value. Downstream construction receives no slice or reference to the entropy.
pub fn prepare<S,B,K>(inputs:&[e::Input],Ghost(ws):Ghost<w::Workers>,Ghost(t):Ghost<stops::Tape>,
    Ghost(platform):Ghost<S>,Ghost(c):Ghost<a::Config>,Ghost(x):Ghost<Continuation<B,K>>)->(out:Option<Vec<e::Report>>)
    requires e::valid(ws,t,inputs@),
    ensures notice(out)==failure(e::scan(ws,t,0)),
        (match notice(out){Some(f)=>Some((f.worker,f.exhausted.side)),None=>None})==index(ws,t,0),
        from_notice(platform,c,x,notice(out))==producer(platform,c,ws,x)(t),
        from_notice(platform,c,x,notice(out)).0.1.1==a::initial(c),
{
    let out=reached(inputs,Ghost(ws),Ghost(t));
    proof{
        e::classified(ws,t,0);located(ws,t,0);let cut=e::scan(ws,t,0);
        if let Some(reports)=&out{
            assert(cut.seen.drop_last().push(cut.seen.last()) =~= cut.seen);
            assert(e::marks(reports@)==cut.seen);
        }
    }
    out
}
pub proof fn stopped<S,B,K>(platform:S,c:a::Config,ws:w::Workers,x:Continuation<B,K>,world:app::World<(S,a::System<B>),K>,
    obs:a::Observer,t:stops::Tape,u:stops::Tape)
    requires e::agrees(ws,t,u,0),
    ensures ({
        let run=producer(platform,c,ws,x);let z=a::protocol(c,obs);
        let vote=app::failure(world,z,ws.len(),run);let(st,coins)=run(t);
        &&& run(t)==run(u) && st.0==platform && st.1.1==a::initial(c)
        &&& g::run(world,time::environment(z,ws.len()),z.host,st,seq![],coins)==
            g::run(world,time::environment(z,ws.len()),z.host,run(u).0,seq![],run(u).1)
        &&& vote(t)==vote(u) && vote(t)==(z.test)(g::run(world,time::environment(z,ws.len()),z.host,st,seq![],coins))
    }),
{e::causal(ws,t,u,0);}
pub open spec fn halt<B,K>(fresh:B)->Continuation<B,K>{Continuation{fresh,resume:|_:Failure|(fresh,seq![])}}
pub proof fn immediate<S,B,K>(platform:S,c:a::Config,ws:w::Workers,b:B,world:app::World<(S,a::System<B>),K>,obs:a::Observer,t:stops::Tape)
    ensures app::failure(world,a::protocol(c,obs),ws.len(),producer(platform,c,ws,halt(b)))(t)==(a::protocol(c,obs).test)(seq![]),
{}

// Retry::tally evaluates only the actual cumulative pass flag on complete
// tapes. This lemma reuses its original nested coordinate enumerators.
proof fn extended(ws:w::Workers,t:stops::Tape,i:nat,a:w::Worker,x:Seq<nat>,y:Seq<nat>)
    requires ws.len()==t.len(),i<=ws.len(),
    ensures e::passed(ws.push(a),t.push((x,y)),i)==(e::passed(ws,t,i) && stops::pass(a.law,x,y)),
    decreases ws.len()-i,
{
    reveal_with_fuel(e::passed,2);
    if i<ws.len(){extended(ws,t,i+1,a,x,y);assert(ws.push(a)[i as int]==ws[i as int]);assert(t.push((x,y))[i as int]==t[i as int]);}
    else{assert(t.push((x,y))[i as int]==(x,y));assert(ws.push(a)[i as int]==a);assert(e::passed(ws.push(a),t.push((x,y)),i+1));}
}
pub proof fn congruent(ws:w::Workers,plan:law::Plans,f:stops::Score,g0:stops::Score)
    requires forall|ok:bool,t:stops::Tape|t.len()==ws.len() && ok==e::passed(ws,t,0) ==> #[trigger] f(ok,t)==g0(ok,t),
    ensures stops::tally(ws,plan,f)==stops::tally(ws,plan,g0),decreases ws.len(),
{
    if ws.len()>0{
        let prev=ws.drop_last();let p=ws.last().law;let q=plan((ws.len()-1) as nat);
        let a=stops::step(p,q,f);let b=stops::step(p,q,g0);
        assert forall|flag:bool,t:stops::Tape| t.len()==prev.len() && flag==e::passed(prev,t,0) implies #[trigger] a(flag,t)==b(flag,t) by{
            assert(stops::context_score(p,q,f,flag,t) =~= stops::context_score(p,q,g0,flag,t)) by{
                assert forall|x:Seq<nat>|#[trigger] stops::context_score(p,q,f,flag,t)(x)==stops::context_score(p,q,g0,flag,t)(x) by{
                    assert(stops::key_score(p,f,flag,t,x) =~= stops::key_score(p,g0,flag,t,x)) by {
                        assert forall|y:Seq<nat>|#[trigger] stops::key_score(p,f,flag,t,x)(y)==stops::key_score(p,g0,flag,t,x)(y) by{
                            assert(prev.push(ws.last()) =~= ws);extended(prev,t,0,ws.last(),x,y);
                            let tx=t.push((x,y));let reached=e::passed(ws,tx,0);
                            assert(tx.len()==ws.len());assert(f(reached,tx)==g0(reached,tx));
                        }
                    }
                }
            }
        }
        congruent(prev,plan,a,b);
    }else{assert(e::passed(ws,seq![],0));assert(f(true,seq![])==g0(true,seq![]));}
}
pub proof fn gates(ws:w::Workers,plan:law::Plans,vote:spec_fn(stops::Tape)->bool)
    ensures stops::tally(ws,plan,stops::stops(vote))==stops::tally(ws,plan,|_:bool,t:stops::Tape|
        if failure(e::scan(ws,t,0)).is_some() && vote(t){1nat}else{0nat}),
{
    let f=stops::stops(vote);let g0=|_:bool,t:stops::Tape|if failure(e::scan(ws,t,0)).is_some() && vote(t){1nat}else{0nat};
    assert forall|ok:bool,t:stops::Tape|t.len()==ws.len() && ok==e::passed(ws,t,0) implies #[trigger] f(ok,t)==g0(ok,t) by{
        e::classified(ws,t,0);
    }
    congruent(ws,plan,f,g0);
}
}
