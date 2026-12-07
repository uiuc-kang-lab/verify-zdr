//! The public decision and private preparation at the original padded response cut.
use crate::{common, dynamic, dynamic_emission as send, emission, ideal_sender as sender,
    interleaved as app, joint, machine as m, ordinary, raw_driver as raw, raw_history,
    schedule, timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::duplex::Frame;
use vstd::prelude::*;

verus! {

pub type Route = spec_fn(raw::Public,joint::Bytes,emission::Action)->Option<usize>;
pub type Pick<Seed> = spec_fn(Seed,raw::Public,joint::Bytes,emission::Action,Seq<send::Move>,usize)->bool;

pub open spec fn public_move(address: usize, enabled: bool) -> send::Move {
    send::Move::Send(emission::response(address as nat),enabled)
}

// An installed threshold may admit all words or an exact integer prefix.
// Drawing a qualified word and routing the addressed action are separate.
pub open spec fn below(word: u64, limit: Option<u64>) -> bool {
    match limit { None => true, Some(n) => word < n }
}

pub struct Actuation {
    pub address: usize,
    pub enabled: bool,
}

impl Actuation {
    pub open spec fn model(self) -> send::Move { public_move(self.address,self.enabled) }
}

pub fn pick(address: usize, word: u64, limit: Option<u64>) -> (choice: Actuation)
    ensures choice.model() == public_move(address,below(word,limit)),
{
    Actuation { address, enabled: match limit { None => true, Some(n) => word < n } }
}

pub open spec fn threshold(limit: Option<u64>) -> Pick<u64> {
    |word: u64, _:raw::Public, _:joint::Bytes, _:emission::Action, _:Seq<send::Move>, _:usize| below(word,limit)
}

pub open spec fn with_response<Seed,G>(base: common::Program<Seed,G>, route: Route, rule: Pick<Seed>)
    -> common::Program<Seed,G> {
    common::Program {
        emit: |seed, h, signal, act, own| match route(h,signal,act) {
            Some(address) => public_move(address,rule(seed,h,signal,act,own,address)),
            None => (base.emit)(seed,h,signal,act,own),
        },
        ..base
    }
}

pub open spec fn installed<A,Seed,G>(
    base: common::Installation<A,Seed,G>, routes: spec_fn(A)->Route, rules: spec_fn(A)->Pick<Seed>,
) -> common::Installation<A,Seed,G> {
    common::Installation {
        code: |a: A| with_response((base.code)(a),routes(a),rules(a)),
        coins: base.coins,
    }
}

pub proof fn other_action<Seed,G>(base: common::Program<Seed,G>, route: Route, rule: Pick<Seed>,
    seed: Seed, h: raw::Public, signal: joint::Bytes, act: emission::Action, own: Seq<send::Move>)
    requires route(h,signal,act).is_none(),
    ensures common::ask(with_response(base,route,rule),seed,h,signal,act,own)
        == common::ask(base,seed,h,signal,act,own),
{}

pub open spec fn registered(own: Seq<send::Move>, address: usize) -> bool {
    let i = address as nat;
    &&& own.contains(send::Move::Honest(i))
    &&& (own.contains(send::Move::Send(emission::request(i),true))
        || own.contains(send::Move::Send(emission::request(i),false)))
    &&& !own.contains(public_move(address,true)) && !own.contains(public_move(address,false))
}

pub open spec fn routed<P:Primitives,G>(p: common::Source<P,G>, s: common::State<G>,
    turn: ordinary::Turn, address: usize, presented: Frame) -> bool {
    let local = s.app.src;
    let source = dynamic::setup(p.src,local);
    let i = address as nat;
    &&& !(turn.act is Halt)
    &&& !(turn.act matches timed::Action::Ordinary(schedule::Action::NextLaunch))
    &&& i < local.app.seats.len() && i < source.idx.len()
    &&& local.app.seats[i as int].phase is Response
    &&& dynamic::honest(local,i)
    &&& (source.route)(app::phases(local.app),joint::host_history(local.app.history),turn.act)
        == app::Job::Response(i,presented)
}

pub open spec fn prepared<P:Primitives,G>(p: common::Source<P,G>, s: common::State<G>,
    address: usize, presented: Frame) -> bool {
    let local = s.app.src;
    let source = dynamic::setup(p.src,local);
    let i = address as nat;
    let row = local.app.seats[i as int];
    let owner = source.idx[i as int];
    let key = crate::addressed::key(owner);
    let queue = local.app.app.queue;
    &&& owner.socket == i && row.view.traffic.is_some()
    &&& presented.is_some() && presented == row.view.traffic.unwrap().0
    &&& row.request.is_some()
    &&& !queue.0.0.used.contains(key) && !queue.0.0.awaiting_receipt.contains_key(key)
    &&& !queue.0.0.parked.contains_key(key) && !queue.1.contains_key(key)
    &&& match (source.handler)(owner,row.request.unwrap().skip(9)) {
        Some(r) => app::response_ok(row.request.unwrap(),r),
        None => false,
    }
}

pub proof fn original_move<P:Primitives,G>(p: common::Source<P,G>, s: common::State<G>,
    turn: ordinary::Turn, address: usize, presented: Frame)
    requires routed(p,s,turn,address,presented),
    ensures send::expected(s.app.src,dynamic::task(p.src,s.app.src,turn.input,turn.signal,turn.act))
        == public_move(address,prepared(p,s,address,presented)),
{
    let local = s.app.src;
    let source = dynamic::setup(p.src,local);
    let i = address as nat;
    let plan = app::plan(source,local.app,turn.input,turn.act);
    assert(plan matches app::Plan::Response(j,r) && j == i && r.is_some() == prepared(p,s,address,presented));
}

pub proof fn installed_move<Seed,G>(base: common::Program<Seed,G>, route: Route, rule: Pick<Seed>,
    seed: Seed, h: raw::Public, signal: joint::Bytes, act: emission::Action, own: Seq<send::Move>, address: usize)
    requires route(h,signal,act) == Some(address), registered(own,address),
        !(act is Halt), !(act matches timed::Action::Ordinary(schedule::Action::NextLaunch)),
    ensures common::ask(with_response(base,route,rule),seed,h,signal,act,own)
        == public_move(address,rule(seed,h,signal,act,own,address)),
{}

pub proof fn opposite_preparations<Seed,P:Primitives,G>(
    base:common::Program<Seed,G>, route:Route, rule:Pick<Seed>, seed:Seed,
    p:common::Source<P,G>, s:common::State<G>, turn:ordinary::Turn, shown:Frame,
    other:common::Source<P,G>, v:common::State<G>, next:ordinary::Turn, other_shown:Frame, address:usize,
)
    requires routed(p,s,turn,address,shown), routed(other,v,next,address,other_shown),
        ordinary::choice(p,s.app) == Some((turn.input,turn.signal,raw_history::Choice::Original(turn.act))),
        ordinary::choice(other,v.app) == Some((next.input,next.signal,raw_history::Choice::Original(next.act))),
        common::record(s,turn.signal).history == common::record(v,next.signal).history,
        turn.signal == next.signal, turn.act == next.act, s.own == v.own,
        prepared(p,s,address,shown) != prepared(other,v,address,other_shown),
    ensures ({
        let a = with_response(base,route,rule);
        let h = common::record(s,turn.signal).history;
        let selected = common::ask(a,seed,h,turn.signal,turn.act,s.own);
        let want = send::expected(s.app.src,dynamic::task(p.src,s.app.src,turn.input,turn.signal,turn.act));
        let other_want = send::expected(v.app.src,dynamic::task(other.src,v.app.src,next.input,next.signal,next.act));
        &&& selected == common::ask(a,seed,common::record(v,next.signal).history,next.signal,next.act,v.own)
        &&& (selected != want || selected != other_want)
    }),
{
    original_move(p,s,turn,address,shown);
    original_move(other,v,next,address,other_shown);
}

pub proof fn response_cut<Seed,D:Hash,P:Primitives,G>(
    base: common::Program<Seed,G>, route: Route, rule: Pick<Seed>, seed: Seed,
    p: common::Source<P,G>, st: m::State<common::App<G>>, s: common::State<G>, turn: ordinary::Turn,
    channels: Seq<m::Channel>, address: usize, presented: Frame, fuel: nat, cut: nat,
)
    requires routed(p,s,turn,address,presented), registered(s.own,address),
        route(common::record(s,turn.signal).history,turn.signal,turn.act) == Some(address),
        st.local == s.app, fuel > 0,
        ordinary::choice(p,s.app) == Some((turn.input,turn.signal,raw_history::Choice::Original(turn.act))),
        ordinary::admissible(p,s.app,turn),
        dynamic::aligned(channels,m::State { local:s.app.src, phases:st.phases }),
        send::keyed(channels,st.phases),
        channels.len() == p.src.base.idx.len(), channels.len() == p.src.coins.len(),
        forall|j:int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit,
    ensures ({
        let a = with_response(base,route,rule);
        let h = common::record(s,turn.signal).history;
        let predicts = rule(seed,h,turn.signal,turn.act,s.own,address);
        let actual = prepared(p,s,address,presented);
        let next = common::step::<_,D,_,_>(a,seed,sender::retained_epochs(channels),p,s);
        let driver = ordinary::driver::<D,_,_,_,_>(p);
        &&& next.own == s.own.push(public_move(address,predicts))
        &&& next.attempts == common::journal(sender::retained_epochs(channels),public_move(address,predicts),s.attempts)
        &&& (!predicts ==> next.attempts == s.attempts)
        &&& (predicts != actual ==> common::first::<_,D,_,_>(a,seed,channels,p,st,s,fuel,cut)
            == Some(common::First { cut, cause:common::Cause::Control }))
        &&& (predicts == actual ==> next.app == m::step(channels,driver,st,(driver.choose)(st.local).unwrap()).local)
    }),
{
    let a = with_response(base,route,rule);
    let h = common::record(s,turn.signal).history;
    original_move(p,s,turn,address,presented);
    installed_move(base,route,rule,seed,h,turn.signal,turn.act,s.own,address);
    ordinary::reached::<D,_,_,_,_>(channels,p,st,turn);
    if rule(seed,h,turn.signal,turn.act,s.own,address) == prepared(p,s,address,presented) {
        common::matched::<_,D,_,_>(a,seed,channels,p,st,s,turn);
    }
}

pub proof fn original_vote_charge<A,Seed,N:roster::noise::Primitives,D:Hash,P:Primitives,G>(
    base: common::Installation<A,Seed,G>, routes: spec_fn(A)->Route, rules: spec_fn(A)->Pick<Seed>,
    adversary:A, seed:Seed, setup:common::Setup<P,G>, environment:common::Environment,
    roster:crate::hybrid::Roster, row:roster::workers::Rows,
)
    ensures ({
        let fixed = installed(base,routes,rules);
        let a = (fixed.code)(adversary);
        let p = common::connect(a,seed,environment,setup.service);
        let s = common::fresh(p,setup);
        let cs = crate::hybrid::channels::<N>(roster,row,false);
        let epochs = sender::retained_epochs(cs);
        let start = m::initial(s.app,cs.len());
        let source = crate::hybrid::vote(cs,ordinary::driver::<D,_,_,_,_>(p),s.app,setup.fuel);
        let candidate = roster::workers::value(common::session::<_,_,D,_,_>(
            fixed,adversary,seed,setup,environment,epochs));
        let first = common::first::<_,D,_,_>(a,seed,cs,p,start,s,setup.fuel,0);
        &&& (fixed.coins)(adversary) == (base.coins)(adversary)
        &&& roster::traffic::dist(source,candidate) <= roster::workers::value(first.is_some())
    }),
{
    common::fresh_session::<_,_,N,D,_,_>(installed(base,routes,rules),adversary,seed,setup,environment,roster,row);
}

} // verus!
