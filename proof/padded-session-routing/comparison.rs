//! On a common roster the first unequal public answer is exactly a readiness discrepancy.
use vstd::prelude::*;
use confined_boundary::noise_nk::Primitives;
use crate::{joint::shared_bit as b, port, workers as w, session_routing::{self as route, Event, Observation, Reader}};

verus! {

pub type Log = Seq<Observation>;
pub type Policy = spec_fn(Log) -> Option<port::Read>;

pub open spec fn follows<P: Primitives>(log: Log, workers: w::Workers, rows: w::Rows, policy: Policy, limit: nat) -> bool {
    &&& log.len() <= limit
    &&& log.len() < limit ==> policy(log).is_none()
    &&& forall|i:int| 0 <= i < log.len() ==> {
        let (cmd,answer) = #[trigger] log[i];
        let socket = cmd.socket as int;
        &&& policy(log.take(i)) == Some(cmd)
        &&& answer.is_some() ==> socket < workers.len() && port::worker_part(
            w::view::<P>(workers[socket],route::prior::<P>(workers,rows,socket),rows[socket],false),cmd,answer)
    }
}

pub proof fn from_run<P: Primitives, A: Reader>(events: Seq<Event>, workers: w::Workers, rows: w::Rows, reader: &A, limit: nat)
    requires events.len() <= limit, events.len() < limit ==> reader.choice(route::visible(events)).is_none(),
        forall|j:int| 0 <= j < events.len() ==> {
            let event = #[trigger] events[j];
            reader.choice(route::visible(events.take(j))) == Some(event.0) && route::attributed::<P>(event,workers,rows)
        },
    ensures follows::<P>(route::visible(events),workers,rows,|h:Log|reader.choice(h),limit),
{
    let log = route::visible(events);
    assert forall|i:int| 0 <= i < log.len() implies {
        let (cmd,answer) = #[trigger] log[i];
        let socket = cmd.socket as int;
        &&& reader.choice(log.take(i)) == Some(cmd)
        &&& answer.is_some() ==> socket < workers.len() && port::worker_part(
            w::view::<P>(workers[socket],route::prior::<P>(workers,rows,socket),rows[socket],false),cmd,answer)
    } by {
        assert(log.take(i) =~= route::visible(events.take(i)));
        assert(route::attributed::<P>(events[i],workers,rows));
    }
}

pub open spec fn mismatch(left: Log, right: Log) -> bool {
    exists|i:int| 0 <= i < left.len() && i < right.len() &&
        left.take(i) == right.take(i) && (#[trigger] left[i]).0 == (#[trigger] right[i]).0 &&
        left[i].1.is_none() != right[i].1.is_none()
}

pub proof fn first<P: Primitives>(left: Log, right: Log, workers: w::Workers, rows: w::Rows, policy: Policy, limit: nat, i: nat)
    requires follows::<P>(left,workers,rows,policy,limit), follows::<P>(right,workers,rows,policy,limit),
        i <= left.len(), i <= right.len(), left.take(i as int) == right.take(i as int),
    ensures left == right || mismatch(left,right),
    decreases left.len()-i,
{
    let j = i as int;
    if i == left.len() || i == right.len() {
        if i == left.len() { assert(left.take(j) =~= left); }
        if i == right.len() { assert(right.take(j) =~= right); }
        if i < left.len() { assert(policy(left.take(j)) == Some(left[j].0)); }
        if i < right.len() { assert(policy(right.take(j)) == Some(right[j].0)); }
    } else {
        assert(policy(left.take(j)) == Some(left[j].0));
        assert(policy(right.take(j)) == Some(right[j].0));
        if left[j].1.is_none() != right[j].1.is_none() {
            assert(mismatch(left,right));
        } else {
            assert(left[j] == right[j]);
            assert(left.take(j+1) =~= right.take(j+1));
            first::<P>(left,right,workers,rows,policy,limit,i+1);
        }
    }
}

pub struct Pair {
    pub left: Log, pub right: Log, pub workers: w::Workers, pub rows: w::Rows,
    pub policy: Policy, pub limit: nat,
}

pub proof fn acceptance<P: Primitives>(law: Seq<(Pair,nat)>, vote: spec_fn(Log)->bool)
    requires forall|i:int| 0 <= i < law.len() && #[trigger] law[i].1 > 0 ==> {
        let p = law[i].0;
        follows::<P>(p.left,p.workers,p.rows,p.policy,p.limit) && follows::<P>(p.right,p.workers,p.rows,p.policy,p.limit)
    },
    ensures ({
        let l = b::passes(law,|p:Pair|vote(p.left));
        let r = b::passes(law,|p:Pair|vote(p.right));
        let loss = b::passes(law,|p:Pair|mismatch(p.left,p.right));
        l <= r+loss && r <= l+loss
    }),
    decreases law.len(),
{
    if law.len()>0 {
        let prefix = law.drop_last();
        assert forall|i:int| 0 <= i < prefix.len() && #[trigger] prefix[i].1 > 0 implies {
            let p = prefix[i].0;
            follows::<P>(p.left,p.workers,p.rows,p.policy,p.limit) && follows::<P>(p.right,p.workers,p.rows,p.policy,p.limit)
        } by { assert(law[i]==prefix[i]); }
        acceptance::<P>(prefix,vote);
        let p = law.last().0;
        if law.last().1>0 {
            assert(law[law.len()-1]==law.last());
            assert(p.left.take(0) =~= p.right.take(0));
            first::<P>(p.left,p.right,p.workers,p.rows,p.policy,p.limit,0);
        }
    }
}
}
