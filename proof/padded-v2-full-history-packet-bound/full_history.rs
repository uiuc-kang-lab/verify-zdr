//! Deterministic original transitions preserve the full terminal history.
use vstd::prelude::*;

verus! {

pub struct Reply<H,E> {
    pub public: H,
    pub private: E,
}

pub struct Round<A,H,E> {
    pub action: A,
    pub reply: Reply<H,E>,
}

pub type History<A,H,E> = Seq<Round<A,H,E>>;
pub type View<A,H> = Seq<(A,H)>;
pub type Policy<C,A,H> = spec_fn(C,View<A,H>) -> Option<A>;
pub type Allowed<A,H> = spec_fn(View<A,H>,A) -> bool;
pub type Test<C,A,H,E> = spec_fn(C,History<A,H,E>) -> bool;

pub struct Position<S,A,H,E> {
    pub state: S,
    pub journal: History<A,H,E>,
    pub fuel: nat,
}

pub enum Result<H,E> {
    Returned(Reply<H,E>),
    Silent,
}

pub struct Transition<S,H,E> {
    pub next: S,
    pub steps: nat,
    pub result: Result<H,E>,
}

pub type Table<S,A,H,E> = spec_fn(Position<S,A,H,E>,A) -> Option<Transition<S,H,E>>;

pub open spec fn view<A,H,E>(h: History<A,H,E>) -> View<A,H> {
    h.map(|_, row: Round<A,H,E>| (row.action,row.reply.public))
}

pub open spec fn lawful<C,A,H>(policy: Policy<C,A,H>, tape: C, allowed: Allowed<A,H>) -> bool {
    forall|v:View<A,H>| #[trigger] policy(tape,v) matches Some(a) ==> allowed(v,a)
}

pub open spec fn valid<S,A,H,E>(at: Position<S,A,H,E>, transition: Transition<S,H,E>) -> bool {
    0 < transition.steps <= at.fuel
}

pub open spec fn after<S,A,H,E>(at: Position<S,A,H,E>, a:A, t:Transition<S,H,E>) -> Position<S,A,H,E> {
    Position {
        state: t.next,
        journal: match t.result {
            Result::Returned(reply) => at.journal.push(Round { action:a, reply }),
            Result::Silent => at.journal,
        },
        fuel: (at.fuel - t.steps) as nat,
    }
}

// None is an invalid or omitted transition, distinct from an actual stop.
pub open spec fn terminal<S,C,A,H,E>(table: Table<S,A,H,E>, policy: Policy<C,A,H>,
    tape: C, at: Position<S,A,H,E>,
) -> Option<History<A,H,E>>
    decreases at.fuel,
{
    if at.fuel == 0 {
        Some(at.journal)
    } else {
        match policy(tape,view(at.journal)) {
            None => Some(at.journal),
            Some(a) => match table(at,a) {
                Some(t) if valid(at,t) => {
                    let next = after(at,a,t);
                    match t.result {
                        Result::Returned(_) => terminal(table,policy,tape,next),
                        Result::Silent => Some(next.journal),
                    }
                },
                _ => None,
            },
        }
    }
}

pub type Related<L,R,A,H,E> = spec_fn(Position<L,A,H,E>,Position<R,A,H,E>) -> bool;

pub open spec fn supported_step<L,R,A,H,E>(
    left: Table<L,A,H,E>, right: Table<R,A,H,E>, related: Related<L,R,A,H,E>,
    l: Position<L,A,H,E>, r: Position<R,A,H,E>, a:A,
) -> bool {
    match (left(l,a),right(r,a)) {
        (Some(x),Some(y)) => {
            &&& valid(l,x) && valid(r,y)
            &&& match (x.result,y.result) {
                (Result::Silent,Result::Silent) => true,
                (Result::Returned(_),Result::Returned(_)) => related(after(l,a,x),after(r,a,y)),
                _ => false,
            }
        },
        _ => false,
    }
}

pub open spec fn closed<L,R,A,H,E>(
    left: Table<L,A,H,E>, right: Table<R,A,H,E>, allowed: Allowed<A,H>, related: Related<L,R,A,H,E>,
) -> bool {
    forall|l:Position<L,A,H,E>,r:Position<R,A,H,E>| #[trigger] related(l,r) ==> {
        &&& l.journal == r.journal
        &&& forall|a:A| (l.fuel > 0 || r.fuel > 0) && #[trigger] allowed(view(l.journal),a)
            ==> supported_step(left,right,related,l,r,a)
    }
}

pub proof fn terminal_history<L,R,C,A,H,E>(
    left: Table<L,A,H,E>, right: Table<R,A,H,E>, allowed: Allowed<A,H>, related: Related<L,R,A,H,E>,
    policy: Policy<C,A,H>, tape: C, l: Position<L,A,H,E>, r: Position<R,A,H,E>,
)
    requires closed(left,right,allowed,related), related(l,r), lawful(policy,tape,allowed),
    ensures terminal(left,policy,tape,l).is_some(),
        terminal(left,policy,tape,l) == terminal(right,policy,tape,r),
    decreases l.fuel,
{
    assert(l.journal == r.journal);
    let w = view(l.journal);
    if l.fuel > 0 || r.fuel > 0 {
        if let Some(a) = policy(tape,w) {
            assert(allowed(w,a));
            assert(supported_step(left,right,related,l,r,a));
            let x = left(l,a).unwrap();
            let y = right(r,a).unwrap();
            assert(l.fuel > 0 && r.fuel > 0);
            match (x.result,y.result) {
                (Result::Returned(_),Result::Returned(_)) => {
                    terminal_history(left,right,allowed,related,policy,tape,after(l,a,x),after(r,a,y));
                },
                (Result::Silent,Result::Silent) => {},
                _ => { assert(false); },
            }
        }
    }
}

pub open spec fn ballot<C,A,H,E>(test: Test<C,A,H,E>, tape:C, end: Option<History<A,H,E>>) -> Option<bool> {
    match end {
        Some(h) => Some(test(tape,h)),
        None => None,
    }
}

pub proof fn every_common_test<L,R,C,A,H,E>(
    left: Table<L,A,H,E>, right: Table<R,A,H,E>, allowed: Allowed<A,H>, related: Related<L,R,A,H,E>,
    policy: Policy<C,A,H>, tape: C, l: Position<L,A,H,E>, r: Position<R,A,H,E>, test: Test<C,A,H,E>,
)
    requires closed(left,right,allowed,related), related(l,r), lawful(policy,tape,allowed),
    ensures ballot(test,tape,terminal(left,policy,tape,l)).is_some(),
        ballot(test,tape,terminal(left,policy,tape,l)) == ballot(test,tape,terminal(right,policy,tape,r)),
{
    terminal_history(left,right,allowed,related,policy,tape,l,r);
}

pub open spec fn weight<X>(rows: Seq<(X,nat)>, flag: spec_fn(X) -> bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let row = rows.last();
        weight(rows.drop_last(),flag) + if flag(row.0) { row.1 } else { 0 }
    }
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Certificate<L,R,A,H,E> {
    pub left: Table<L,A,H,E>,
    pub right: Table<R,A,H,E>,
    pub related: Related<L,R,A,H,E>,
    pub start_left: Position<L,A,H,E>,
    pub start_right: Position<R,A,H,E>,
}

proof fn weight_monotone<X>(rows: Seq<(X,nat)>, a: spec_fn(X) -> bool, b: spec_fn(X) -> bool)
    requires forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && a(rows[i].0) ==> b(rows[i].0),
    ensures weight(rows,a) <= weight(rows,b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i:int| 0 <= i < prior.len() && (#[trigger] prior[i]).1 > 0 && a(prior[i].0) implies
            b(prior[i].0) by {
            assert(prior[i] == rows[i]);
        }
        weight_monotone(prior,a,b);
        assert(rows.last() == rows[rows.len()-1]);
    }
}

// Keep each occurrence and its original weight, including repeats.
// A credited atom binds both tables and start positions to its original scores.
pub proof fn weighted_disagreement<X,L,R,C,A,H,E>(
    rows: Seq<(X,nat)>, credited: spec_fn(X) -> bool,
    certificate: spec_fn(X) -> Certificate<L,R,A,H,E>, allowed: Allowed<A,H>,
    policy: Policy<C,A,H>, tape: C, test: Test<C,A,H,E>,
    original_left: spec_fn(X) -> bool, original_right: spec_fn(X) -> bool,
)
    requires lawful(policy,tape,allowed),
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && credited(rows[i].0) ==> {
            let row = rows[i].0;
            let c = certificate(row);
            &&& closed(c.left,c.right,allowed,c.related)
            &&& (c.related)(c.start_left,c.start_right)
            &&& ballot(test,tape,terminal(c.left,policy,tape,c.start_left)) == Some(original_left(row))
            &&& ballot(test,tape,terminal(c.right,policy,tape,c.start_right)) == Some(original_right(row))
        },
    ensures weight(rows,|x| original_left(x) != original_right(x)) <= weight(rows,|x| !credited(x)),
{
    let different = |x| original_left(x) != original_right(x);
    let uncovered = |x| !credited(x);
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && different(rows[i].0)
        implies uncovered(rows[i].0) by {
        let row = rows[i].0;
        if credited(row) {
            let c = certificate(row);
            every_common_test(c.left,c.right,allowed,c.related,policy,tape,c.start_left,c.start_right,test);
        }
    }
    weight_monotone(rows,different,uncovered);
}

}
