//! Compare exact optional ballots when every allowed action preserves synchronization.
use crate::{adaptive_law as law, envelope as host, hybrid, machine as m, modeled,
    silent_stop as silent, tester, typed_application as typed};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub type History<A,H,E> = host::History<A,H,E>;
pub type Round<A,H,E> = host::Round<A,H,E>;
pub type Original<S,H,E> = (S, Option<host::Reply<H,E>>);
pub type Allowed<A,H> = spec_fn(host::HostView<A,H>, A) -> bool;
pub type Related<L,R,A,H,E> = spec_fn(L, R, History<A,H,E>, History<A,H,E>, nat) -> bool;
pub type Pairs<L,R,A,H,E> =
    spec_fn(L, R, History<A,H,E>, History<A,H,E>, A) -> Seq<(Original<L,H,E>, Original<R,H,E>)>;
pub type Input<A,H,E,J> = spec_fn(History<A,H,E>) -> J;

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(J)]
pub struct Certificate<L,R,A,H,E,J> {
    pub left: silent::Table<L,A,H,E>,
    pub right: silent::Table<R,A,H,E>,
    pub left_missing: law::Missing<L,Round<A,H,E>>,
    pub right_missing: law::Missing<R,Round<A,H,E>>,
    pub allowed: Allowed<A,H>,
    pub related: Related<L,R,A,H,E>,
    pub pairs: Pairs<L,R,A,H,E>,
    pub input: Input<A,H,E,J>,
    pub width: nat,
}

pub open spec fn scored_by<C,A,H,E,J>(test: host::Test<C,A,H,E>, tape: C, input: Input<A,H,E,J>,
    evaluate: spec_fn(C,J) -> bool,
) -> bool {
    forall|history: History<A,H,E>| #[trigger] test(tape,history) == evaluate(tape,input(history))
}

pub open spec fn allowed_step<L,R,A,H,E,J>(c: Certificate<L,R,A,H,E,J>,
    left: L, right: R, lh: History<A,H,E>, rh: History<A,H,E>, action: A, remaining: nat,
) -> bool {
    let pairs = (c.pairs)(left,right,lh,rh,action);
    &&& law::columns((c.left)(left,lh,action), (c.right)(right,rh,action), pairs, c.width)
    &&& forall|i: int| 0 <= i < pairs.len() ==> ({
        let (l,r) = #[trigger] pairs[i];
        match (l.1,r.1) {
            (Some(l_reply),Some(r_reply)) => (c.related)(l.0,r.0,
                lh.push(host::Round { action, reply: l_reply }),
                rh.push(host::Round { action, reply: r_reply }), remaining),
            (None,None) => (c.left_missing)(l.0,lh) == (c.right_missing)(r.0,rh),
            _ => false,
        }
    })
}

pub open spec fn synchronized<L,R,A,H,E,J>(c: Certificate<L,R,A,H,E,J>) -> bool {
    forall|left: L, right: R, lh: History<A,H,E>, rh: History<A,H,E>, d: nat|
        #[trigger] (c.related)(left,right,lh,rh,d) ==> ({
            &&& host::host_view(lh) == host::host_view(rh)
            &&& (c.input)(lh) == (c.input)(rh)
            &&& forall|a: A| d > 0 && #[trigger] (c.allowed)(host::host_view(lh),a)
                ==> allowed_step(c,left,right,lh,rh,a,(d-1) as nat)
        })
}

pub open spec fn pack<S,A,H,E>(action: A, row: Original<S,H,E>) -> law::Ticket<S,Round<A,H,E>> {
    (row.0, match row.1 {
        Some(reply) => Some(host::Round { action, reply }),
        None => None,
    })
}

proof fn sum_map<X,Y>(seq: Seq<X>, convert: spec_fn(X)->Y, score: spec_fn(Y)->nat)
    ensures law::sum(seq.map_values(convert), score) == law::sum(seq, |x:X| score(convert(x))),
    decreases seq.len(),
{
    if seq.len() > 0 {
        let prior = seq.drop_last();
        sum_map(prior,convert,score);
        assert(seq.map_values(convert).drop_last() =~= prior.map_values(convert));
        assert(seq.map_values(convert).last() == convert(seq.last()));
    }
}

proof fn sum_equal<T>(seq: Seq<T>, l: spec_fn(T)->nat, r: spec_fn(T)->nat)
    requires forall|i:int| 0 <= i < seq.len() ==> #[trigger] l(seq[i]) == r(seq[i]),
    ensures law::sum(seq,l) == law::sum(seq,r),
    decreases seq.len(),
{
    if seq.len() > 0 {
        let prior = seq.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies #[trigger] l(prior[i]) == r(prior[i]) by {
            assert(prior[i] == seq[i]);
        }
        sum_equal(prior,l,r);
        assert(seq.last() == seq[seq.len()-1]);
    }
}

pub open spec fn count<S,C,A,H,E>(table: silent::Table<S,A,H,E>, missing: law::Missing<S,Round<A,H,E>>,
    policy: host::Policy<C,A,H>, tape: C, test: host::Test<C,A,H,E>, model: S,
    history: History<A,H,E>, width: nat, depth: nat,
) -> nat {
    law::votes(silent::world(table,policy,tape),model,host::stop(policy,tape),
        |h| test(tape,h),missing,history,width,depth)
}

pub proof fn exact_counts<L,R,C,A,H,E,J>(c: Certificate<L,R,A,H,E,J>,
    policy: host::Policy<C,A,H>, tape: C, test: host::Test<C,A,H,E>, evaluate: spec_fn(C,J)->bool,
    left: L, right: R, lh: History<A,H,E>, rh: History<A,H,E>, depth: nat,
)
    requires synchronized(c), host::lawful(policy,tape,c.allowed), scored_by(test,tape,c.input,evaluate),
        (c.related)(left,right,lh,rh,depth),
    ensures count(c.left,c.left_missing,policy,tape,test,left,lh,c.width,depth)
        == count(c.right,c.right_missing,policy,tape,test,right,rh,c.width,depth),
    decreases depth,
{
    host::same_choice(policy,tape,lh,rh);
    let pick = host::host_action(policy,tape,lh);
    if depth > 0 && pick.is_some() {
        let a = pick.unwrap();
        let remaining = (depth - 1) as nat;
        let w = host::host_view(lh);
        assert((c.allowed)(w,a));
        assert(allowed_step(c,left,right,lh,rh,a,remaining));
        let paired = (c.pairs)(left,right,lh,rh,a);
        let old_l = (c.left)(left,lh,a);
        let old_r = (c.right)(right,rh,a);
        let l = silent::world(c.left,policy,tape);
        let r = silent::world(c.right,policy,tape);
        let pack_l = |row:Original<L,H,E>| pack(a,row);
        let pack_r = |row:Original<R,H,E>| pack(a,row);
        assert(l(left,lh) =~= old_l.map_values(pack_l));
        assert(r(right,rh) =~= old_r.map_values(pack_r));
        let done = host::stop(policy,tape);
        let t = |h| test(tape,h);
        let f = law::ballot(l,done,t,c.left_missing,lh,c.width,remaining);
        let g = law::ballot(r,done,t,c.right_missing,rh,c.width,remaining);
        let ls = |row:Original<L,H,E>| f(pack_l(row));
        let rs = |row:Original<R,H,E>| g(pack_r(row));
        let lp = |row:(Original<L,H,E>,Original<R,H,E>)| ls(row.0);
        let rp = |row:(Original<L,H,E>,Original<R,H,E>)| rs(row.1);
        assert forall|i:int| 0 <= i < paired.len() implies #[trigger] lp(paired[i]) == rp(paired[i]) by {
            let (l_row,r_row) = paired[i];
            match (l_row.1,r_row.1) {
                (Some(p),Some(q)) => {
                    let next_l = lh.push(host::Round { action: a, reply: p });
                    let next_r = rh.push(host::Round { action: a, reply: q });
                    exact_counts(c,policy,tape,test,evaluate,l_row.0,r_row.0,next_l,next_r,remaining);
                },
                (None,None) => {},
                _ => { assert(false); },
            }
        }
        sum_equal(paired,lp,rp);
        assert(law::columns(old_l,old_r,paired,c.width));
        assert(law::sum(old_l,ls) == law::sum(paired,lp));
        assert(law::sum(old_r,rs) == law::sum(paired,rp));
        sum_map(old_l,pack_l,f);
        sum_map(old_r,pack_r,g);
        assert(law::sum(l(left,lh),f) == law::sum(r(right,rh),g));
    } else {
        assert(test(tape,lh) == test(tape,rh));
    }
}

pub proof fn exact_guides<S,L,R,C,A,H,E,J>(c: Certificate<L,R,A,H,E,J>,
    game: typed::Experiment<S,C,A,H,E>, tape: C, evaluate: spec_fn(C,J)->bool,
    left: modeled::Source<S,L,A,H,E>, right: modeled::Source<S,R,A,H,E>,
    lc: Seq<m::Channel>, rc: Seq<m::Channel>,
)
    requires synchronized(c), host::lawful(game.policy,tape,c.allowed), scored_by(game.test,tape,c.input,evaluate),
        modeled::qualified(game,lc,tape,left), modeled::qualified(game,rc,tape,right),
        left.table == c.left, right.table == c.right,
        left.missing == c.left_missing, right.missing == c.right_missing,
        left.width == c.width, right.width == c.width, left.depth == right.depth,
        (c.related)(left.model,right.model,left.history,right.history,left.depth),
    ensures
        modeled::ballot(game,lc,tape,Some(left)) == modeled::ballot(game,rc,tape,Some(right)),
        hybrid::vote(lc,game.driver,game.initial,game.fuel)
            == hybrid::vote(rc,game.driver,game.initial,game.fuel),
{
    exact_counts(c,game.policy,tape,game.test,evaluate,left.model,right.model,
        left.history,right.history,left.depth);
    assert(modeled::tally(game,tape,left) == modeled::tally(game,tape,right));
    modeled::exact_ballot(game,lc,tape,left);
    modeled::exact_ballot(game,rc,tape,right);
}

pub proof fn across_policies<L,R,C,A,H,E,J>(c: Certificate<L,R,A,H,E,J>,
    tape: C, test: host::Test<C,A,H,E>, evaluate: spec_fn(C,J)->bool,
    left: L, right: R, lh: History<A,H,E>, rh: History<A,H,E>, depth: nat,
)
    requires synchronized(c), scored_by(test,tape,c.input,evaluate), (c.related)(left,right,lh,rh,depth),
    ensures forall|policy: host::Policy<C,A,H>| host::lawful(policy,tape,c.allowed) ==>
        #[trigger] count(c.left,c.left_missing,policy,tape,test,left,lh,c.width,depth)
        == count(c.right,c.right_missing,policy,tape,test,right,rh,c.width,depth),
{
    assert forall|policy: host::Policy<C,A,H>| host::lawful(policy,tape,c.allowed) implies
        #[trigger] count(c.left,c.left_missing,policy,tape,test,left,lh,c.width,depth)
        == count(c.right,c.right_missing,policy,tape,test,right,rh,c.width,depth) by {
        exact_counts(c,policy,tape,test,evaluate,left,right,lh,rh,depth);
    }
}

pub proof fn focused_agrees<N: noise::Primitives,S,L,R,C,A,H,E,J>(c: Certificate<L,R,A,H,E,J>,
    game: typed::Experiment<S,C,A,H,E>, tape: C, evaluate: spec_fn(C,J)->bool,
    left: modeled::Source<S,L,A,H,E>, right: modeled::Source<S,R,A,H,E>,
    pre: hybrid::Roster, worker: tester::Worker, after: Seq<m::Channel>, prefix: w::Rows, row: nat,
)
    requires synchronized(c), host::lawful(game.policy,tape,c.allowed), scored_by(game.test,tape,c.input,evaluate),
        ({
            let lc = hybrid::sensitive::channels::<N>(pre,worker,after,prefix,row,false);
            let rc = hybrid::sensitive::channels::<N>(pre,worker,after,prefix,row,true);
            &&& modeled::qualified(game,lc,tape,left) &&& modeled::qualified(game,rc,tape,right)
        }),
        left.table == c.left, right.table == c.right,
        left.missing == c.left_missing, right.missing == c.right_missing,
        left.width == c.width, right.width == c.width, left.depth == right.depth,
        (c.related)(left.model,right.model,left.history,right.history,left.depth),
    ensures
        hybrid::ballots::disagreement::<N,S>(pre,worker,after,game.driver,game.initial,game.fuel,prefix,row) == 0,
        modeled::focused_charge::<N,S,L,R,C,A,H,E>(pre,worker,after,game,tape,prefix,row,Some(left),Some(right)) == 0,
{
    let lc = hybrid::sensitive::channels::<N>(pre,worker,after,prefix,row,false);
    let rc = hybrid::sensitive::channels::<N>(pre,worker,after,prefix,row,true);
    exact_guides(c,game,tape,evaluate,left,right,lc,rc);
}

} // verus!
