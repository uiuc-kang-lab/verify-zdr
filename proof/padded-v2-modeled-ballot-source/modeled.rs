//! Recover packet ballots from fully qualified optional modeled attachments.
use crate::{adaptive_law as law, envelope as host, hybrid as h, machine as m,
    optional_arm as arm, packet_chunks as chunks, population as pop,
    raw_application as raw, silent_stop as silent, tester, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use crate::{direct_receive as direct, native_scored as native, optional_application as app,
    prepending_terminal as terminal_step, serial_timing as serial, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, product::rows, support, traffic, workers as w};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Source<S, M, A, H, E> {
    pub table: silent::Table<M, A, H, E>,
    pub missing: law::Missing<M, host::Round<A, H, E>>,
    pub guide: silent::Guide<S, M, A, H, E>,
    pub model: M,
    pub history: host::History<A, H, E>,
    pub width: nat,
    pub depth: nat,
}

pub open spec fn qualified<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    channels: Seq<m::Channel>, tape: C, source: Source<S, M, A, H, E>,
) -> bool {
    &&& source.width > 0
    &&& (source.guide.cursor)(source.model) == (chunks::Cursor {
        state: m::initial(game.initial, channels.len()), remaining: game.fuel,
    })
    &&& silent::covered(game, source.guide, source.table, source.missing, channels, tape, source.model,
        source.history, source.width, source.depth)
}

pub open spec fn tally<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>, tape: C,
    source: Source<S, M, A, H, E>,
) -> nat {
    law::votes(silent::world(source.table, game.policy, tape), source.model, host::stop(game.policy, tape),
        |hist| (game.test)(tape, hist), source.missing, source.history, source.width, source.depth)
}

pub open spec fn ballot<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    channels: Seq<m::Channel>, tape: C, evidence: Option<Source<S, M, A, H, E>>,
) -> Option<bool> {
    match evidence {
        Some(source) if qualified(game, channels, tape, source) => Some(tally(game, tape, source) > 0),
        _ => None,
    }
}

proof fn positive_volume(width: nat, depth: nat)
    requires width > 0,
    ensures law::volume(width, depth) > 0,
    decreases depth,
{
    if depth > 0 {
        let prior = (depth - 1) as nat;
        positive_volume(width, prior);
        assert(width * law::volume(width, prior) > 0) by(nonlinear_arith)
            requires width > 0, law::volume(width, prior) > 0;
    }
}

pub proof fn exact_ballot<S, M, C, A, H, E>(game: typed::Experiment<S, C, A, H, E>,
    channels: Seq<m::Channel>, tape: C, source: Source<S, M, A, H, E>,
)
    requires qualified(game, channels, tape, source),
    ensures ({
        let b = (game.driver.vote)(m::run(channels, game.driver, m::initial(game.initial, channels.len()), game.fuel));
        &&& tally(game, tape, source) == if b { law::volume(source.width, source.depth) } else { 0nat }
        &&& ballot(game, channels, tape, Some(source)) == Some(b)
        &&& h::vote(channels, game.driver, game.initial, game.fuel) == w::value(b)
    }),
{
    silent::stopped_count(game, source.guide, source.table, source.missing, channels, tape,
        source.model, source.history, source.width, source.depth);
    positive_volume(source.width, source.depth);
}

pub open spec fn from_attachment<L, M, C, A, H, E, X, S>(
    a: arm::Arm<L, M, A, H, E>, x: (w::Rows, X),
    map: rate::MapStart<(w::Rows, X), L, M, C>,
    guides: arm::Guides<(w::Rows, X), S, M, A, H, E>,
) -> Source<S, M, A, H, E> {
    Source { table: a.right, missing: a.right_missing, guide: guides(x),
        model: map(x).1, history: a.history, width: a.width, depth: a.depth }
}

pub proof fn licensed_attachment<N: noise::Primitives, L, M, C, A, H, E, X, S>(
    a: arm::Arm<L, M, A, H, E>, kernel: raw::Kernel<X>, copies: nat,
    map: rate::MapStart<(w::Rows, X), L, M, C>,
    guides: arm::Guides<(w::Rows, X), S, M, A, H, E>, licensed: spec_fn((w::Rows, X)) -> bool,
    game: typed::Experiment<S, C, A, H, E>, index: int, tape: C, bit: bool,
)
    requires arm::qualified::<N, _, _, _, _, _, _, _, _>(a, kernel, map, copies, guides, licensed,
        game, game.roster, game.initial, game.fuel, bit),
        ({
            let rs = raw::paired(pop::rows(h::laws(game.roster)), kernel);
            &&& 0 <= index < rs.len() && rs[index].1 > 0
            &&& licensed(rs[index].0) && map(rs[index].0).2 == tape
        }),
    ensures ({
        let x = raw::paired(pop::rows(h::laws(game.roster)), kernel)[index].0;
        let cs = h::channels::<N>(game.roster, x.0, bit) + seq![];
        let source = from_attachment(a, x, map, guides);
        let b = (game.driver.vote)(m::run(cs, game.driver, m::initial(game.initial, cs.len()), game.fuel));
        &&& qualified(game, cs, tape, source)
        &&& ballot(game, cs, tape, Some(source)) == Some(b)
        &&& w::value(b) == rate::original_vote::<N, S>(game.roster, game.driver, game.initial, game.fuel, bit, x.0)
    }),
{
    let x = raw::paired(pop::rows(h::laws(game.roster)), kernel)[index].0;
    let cs = h::channels::<N>(game.roster, x.0, bit) + seq![];
    exact_ballot(game, cs, tape, from_attachment(a, x, map, guides));
}

pub open spec fn conservative(ideal: Option<bool>, real_ballot: Option<bool>) -> nat {
    match (ideal, real_ballot) {
        (Some(i), Some(r)) => w::value(i != r),
        _ => 1,
    }
}

pub open spec fn focused_charge<N: noise::Primitives, S, I, R, C, A, H, E>(
    pre: h::Roster, last: tester::Worker, after: Seq<m::Channel>, game: typed::Experiment<S, C, A, H, E>,
    tape: C, u: w::Rows, j: nat, ideal: Option<Source<S, I, A, H, E>>, real_source: Option<Source<S, R, A, H, E>>,
) -> nat {
    let l = h::sensitive::channels::<N>(pre, last, after, u, j, false);
    let r = h::sensitive::channels::<N>(pre, last, after, u, j, true);
    conservative(ballot(game, l, tape, ideal), ballot(game, r, tape, real_source))
}

pub proof fn focused_pair<N: noise::Primitives, S, I, R, C, A, H, E>(
    pre: h::Roster, last: tester::Worker, after: Seq<m::Channel>, game: typed::Experiment<S, C, A, H, E>,
    tape: C, u: w::Rows, j: nat, ideal: Option<Source<S, I, A, H, E>>, real_source: Option<Source<S, R, A, H, E>>,
)
    ensures ({
        let l = h::sensitive::channels::<N>(pre, last, after, u, j, false);
        let r = h::sensitive::channels::<N>(pre, last, after, u, j, true);
        let li = ballot(game, l, tape, ideal);
        let ri = ballot(game, r, tape, real_source);
        let lv = h::point::<N,S>(pre,last,after,game.driver,game.initial,game.fuel,u,j,true,false);
        let rv = h::point::<N,S>(pre,last,after,game.driver,game.initial,game.fuel,u,j,true,true);
        let charge = focused_charge::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,j,ideal,real_source);
        &&& li.is_some() ==> lv == w::value(li.unwrap())
        &&& ri.is_some() ==> rv == w::value(ri.unwrap())
        &&& traffic::dist(lv, rv) <= charge
        &&& li.is_some() && ri.is_some() ==> traffic::dist(lv, rv) == charge
        &&& li.is_none() || ri.is_none() ==> charge == 1
    }),
{
    let l = h::sensitive::channels::<N>(pre, last, after, u, j, false);
    let r = h::sensitive::channels::<N>(pre, last, after, u, j, true);
    if ballot(game, l, tape, ideal).is_some() {
        exact_ballot(game, l, tape, ideal.unwrap());
    }
    if ballot(game, r, tape, real_source).is_some() {
        exact_ballot(game, r, tape, real_source.unwrap());
    }
}

pub type Sources<S, I, R, A, H, E> =
    spec_fn(nat) -> (Option<Source<S, I, A, H, E>>, Option<Source<S, R, A, H, E>>);

pub open spec fn stratum_mass<N: noise::Primitives, S, I, R, C, A, H, E>(
    pre: h::Roster, last: tester::Worker, after: Seq<m::Channel>, game: typed::Experiment<S, C, A, H, E>,
    tape: C, u: w::Rows, sources: Sources<S, I, R, A, H, E>,
) -> nat {
    rows::sum(last.start.law, |j: nat| {
        let (left, right) = sources(j);
        focused_charge::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,j,left,right)
    })
}

pub proof fn weighted_stratum<N: noise::Primitives, S, I, R, C, A, H, E>(
    pre: h::Roster, last: tester::Worker, after: Seq<m::Channel>, game: typed::Experiment<S, C, A, H, E>,
    tape: C, u: w::Rows, sources: Sources<S, I, R, A, H, E>,
)
    ensures h::ballots::disagreements::<N,S>(pre,last,after,game.driver,game.initial,game.fuel,u)
        <= stratum_mass::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,sources),
{
    let p = last.start.law;
    let d = |j: nat| h::ballots::disagreement::<N,S>(pre,last,after,game.driver,game.initial,game.fuel,u,j);
    let q = |j: nat| {
        let (left, right) = sources(j);
        focused_charge::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,j,left,right)
    };
    assert forall|j: nat| h::active(p,j) implies traffic::dist(1*d(j),1*0nat) <= #[trigger] q(j) by {
        let (left, right) = sources(j);
        focused_pair::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,j,left,right);
    }
    h::collect(p, d, |_: nat| 0nat, q, 1);
    support::constant_row(p, 0);
}

pub type Table<S, I, R, A, H, E> =
    spec_fn(nat, Seq<m::Channel>, w::Rows) -> Sources<S, I, R, A, H, E>;

pub open spec fn masses<N: noise::Primitives, S, I, R, C, A, H, E>(
    game: typed::Experiment<S, C, A, H, E>, tape: C, table: Table<S, I, R, A, H, E>,
) -> h::ballots::Masses {
    |i: nat, after: Seq<m::Channel>, u: w::Rows| stratum_mass::<N,S,I,R,C,A,H,E>(
        game.roster.take(i as int), game.roster[i as int], after, game, tape, u, table(i,after,u))
}

pub proof fn qualifies_masses<N: noise::Primitives, S, I, R, C, A, H, E>(
    game: typed::Experiment<S, C, A, H, E>, n: nat, after: Seq<m::Channel>,
    tape: C, table: Table<S, I, R, A, H, E>,
)
    requires n <= game.roster.len(),
    ensures h::ballots::qualified::<N,S>(game.roster.take(n as int), after, game.driver, game.initial, game.fuel,
        masses::<N,S,I,R,C,A,H,E>(game,tape,table)),
    decreases n,
{
    if n > 0 {
        let focus = (n - 1) as nat;
        let roster = game.roster.take(n as int);
        let pre = roster.drop_last();
        let last = roster.last();
        assert(pre =~= game.roster.take(focus as int));
        assert(last == game.roster[focus as int] && pre.len() == focus);
        assert forall|u: w::Rows| #[trigger] h::supported(pre,u) implies
            h::ballots::disagreements::<N,S>(pre,last,after,game.driver,game.initial,game.fuel,u)
            <= masses::<N,S,I,R,C,A,H,E>(game,tape,table)(focus,after,u) by {
            weighted_stratum::<N,S,I,R,C,A,H,E>(pre,last,after,game,tape,u,table(focus,after,u));
        }
        assert forall|j: nat| #[trigger] h::active(last.start.law,j) implies
            h::ballots::qualified::<N,S>(pre, seq![tester::channel::<N>(last,j,false)] + after,
                game.driver,game.initial,game.fuel,masses::<N,S,I,R,C,A,H,E>(game,tape,table)) by {
            qualifies_masses::<N,S,I,R,C,A,H,E>(game,focus,seq![tester::channel::<N>(last,j,false)] + after,
                tape,table);
        }
    }
}

pub proof fn packet<N: noise::Primitives, S, I, R, C, A, H, E>(
    game: typed::Experiment<S, C, A, H, E>, tape: C, table: Table<S, I, R, A, H, E>, precision: nat,
)
    requires precision > 0, support::mass(h::laws(game.roster)) > 0,
    ensures crate::host_composition::middle(h::ballots::packet::<N,S>(game.roster,game.driver,
        game.initial,game.fuel,precision,masses::<N,S,I,R,C,A,H,E>(game,tape,table))),
{
    assert(game.roster.take(game.roster.len() as int) =~= game.roster);
    qualifies_masses::<N,S,I,R,C,A,H,E>(game,game.roster.len(),seq![],tape,table);
    h::ballots::packet_bound::<N,S>(game.roster,game.driver,game.initial,game.fuel,precision,
        masses::<N,S,I,R,C,A,H,E>(game,tape,table));
}

pub proof fn paired_singleton_attachments<N: noise::Primitives, D: Hash, P: Primitives,
    L, R, X, Y, I, M, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, returns: direct::Source<Q,V>,
    terminal: terminal_step::Source<Q, V>, roster: h::Roster, body: native::Body<B, C, G, K, Q, V>,
    epoch: nat, address: nat, fuel: nat, j: nat,
    ideal_arm: app::Arm<L,I,Q,V>, ideal: app::Attachment<X,L,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>, li: int,
    real_arm: app::Arm<R,M,Q,V>, real_arm_source: app::Attachment<Y,R,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>, ri: int,
)
    requires ({
        let game = terminal_step::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,terminal,roster,body,epoch,address,fuel);
        let base = pop::rows(h::laws(roster));
        let l = raw::paired(base, ideal.kernel);
        let r = raw::paired(base, real_arm_source.kernel);
        let l_covered = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p, terminal, game, ideal.claimed, false);
        let r_covered = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p, terminal, game, real_arm_source.claimed, true);
        &&& roster.len() == 1
        &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,terminal,game,ideal_arm,ideal,false)
        &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,terminal,game,real_arm,real_arm_source,true)
        &&& 0 <= li < l.len() && l[li].1 > 0 && l_covered(l[li].0)
        &&& 0 <= ri < r.len() && r[ri].1 > 0 && r_covered(r[ri].0)
        &&& l[li].0.0 == seq![j] && r[ri].0.0 == seq![j]
        &&& (ideal.map)(l[li].0).2 == p.native.tape && (real_arm_source.map)(r[ri].0).2 == p.native.tape
    }),
    ensures ({
        let game = terminal_step::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,terminal,roster,body,epoch,address,fuel);
        let base = pop::rows(h::laws(roster));
        let l = raw::paired(base, ideal.kernel);
        let r = raw::paired(base, real_arm_source.kernel);
        let left = from_attachment(ideal_arm, l[li].0, ideal.map, ideal.guides);
        let right = from_attachment(real_arm, r[ri].0, real_arm_source.map, real_arm_source.guides);
        let lc = h::sensitive::channels::<N>(seq![], roster[0], seq![], seq![], j, false);
        let rc = h::sensitive::channels::<N>(seq![], roster[0], seq![], seq![], j, true);
        let b0 = ballot(game, lc, p.native.tape, Some(left));
        let b1 = ballot(game, rc, p.native.tape, Some(right));
        &&& b0.is_some() && b1.is_some()
        &&& w::value(b0.unwrap()) == h::point::<N,_>(seq![],roster[0],seq![],game.driver,game.initial,fuel,seq![],j,true,false)
        &&& w::value(b1.unwrap()) == h::point::<N,_>(seq![],roster[0],seq![],game.driver,game.initial,fuel,seq![],j,true,true)
    }),
{
    let game = terminal_step::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,terminal,roster,body,epoch,address,fuel);
    let l_covered = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p, terminal, game, ideal.claimed, false);
    let r_covered = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p, terminal, game, real_arm_source.claimed, true);
    licensed_attachment::<N,_,_,_,_,_,_,_,_>(ideal_arm, ideal.kernel, ideal.copies, ideal.map, ideal.guides,
        l_covered, game, li, p.native.tape, false);
    licensed_attachment::<N,_,_,_,_,_,_,_,_>(real_arm, real_arm_source.kernel, real_arm_source.copies,
        real_arm_source.map, real_arm_source.guides, r_covered, game, ri, p.native.tape, true);
    assert(roster.drop_last() =~= seq![] && roster.last() == roster[0]);
    assert(seq![j].drop_last() =~= seq![]);
    assert forall|bit: bool| #[trigger] h::sensitive::channels::<N>(seq![], roster[0], seq![], seq![], j, bit)
        == h::channels::<N>(roster, seq![j], bit) + seq![] by {
        reveal_with_fuel(h::channels, 2);
        let selected = seq![tester::channel::<N>(roster[0],j,bit)];
        assert(h::channels::<N>(roster, seq![j], bit) =~= selected);
        assert(h::sensitive::channels::<N>(seq![], roster[0], seq![], seq![], j, bit) =~= selected);
    }
}

} // verus!
