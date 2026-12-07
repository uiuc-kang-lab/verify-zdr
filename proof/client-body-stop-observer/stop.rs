use vstd::prelude::*;
use crate::graph::{self, Edge, Step, Cursor};
use crate::monitor::{self, Action, Monitor, Native, ObserverState, Public};

verus! {

pub const BODY: u64 = 0x38432c;
pub const BODY_FAILURE: u8 = 13;

pub open spec fn hit(v: ObserverState, msg: Public) -> bool {
    msg == Public::Access(BODY) && (v.current matches Some(i)
        && i < v.slots.len() && v.slots[i as int] == 5)
}

pub fn feed(m: &mut Monitor, msg: Public) -> (out: Option<u8>)
    ensures match monitor::response(old(m).view(), msg) {
        None => out.is_none() && final(m).view() == old(m).view(),
        Some((v, mark)) => final(m).view() == v &&
            out == Some(if hit(old(m).view(), msg) { BODY_FAILURE } else { mark }),
    },
{
    let failed = match (msg, m.current) {
        (Public::Access(pc), Some(i)) => pc == BODY && i < m.slots.len() && m.slots[i] == 5,
        _ => false,
    };
    match m.feed(msg) {
        Some(mark) => Some(if failed { BODY_FAILURE } else { mark }),
        None => None,
    }
}

pub open spec fn edge_ok(ts: Seq<[bool;13]>, pcs: Seq<u64>, after: Seq<bool>, e: Edge) -> bool {
    &&& e.src < ts.len() && e.dst < ts.len() && ts.len() == pcs.len() && pcs.len() == after.len()
    &&& pcs[e.dst as int] == BODY ==> after[e.dst as int] && e.mark == 0
        && (forall|p: int| 0 <= p < 13 && #[trigger] ts[e.src as int][p] ==> p == 5)
    &&& after[e.src as int] ==> after[e.dst as int] && pcs[e.dst as int] != BODY && e.mark == 0
}

pub fn certify(ts: &Vec<[bool;13]>, pcs: &Vec<u64>, after: &Vec<bool>, es: &Vec<Edge>, start: usize)
    -> (ok: bool)
    ensures ok ==> monitor::ready(ts@, es@, pcs@, start)
        && forall|j: int| 0 <= j < es.len() ==> edge_ok(ts@, pcs@, after@, #[trigger] es@[j]),
{
    if !monitor::inspect(ts, pcs, es, start) || after.len() != pcs.len() { return false; }
    let mut j = 0;
    while j < es.len()
        invariant j <= es.len(), monitor::ready(ts@, es@, pcs@, start), after.len() == pcs.len(),
            forall|k: int| 0 <= k < j ==> edge_ok(ts@, pcs@, after@, #[trigger] es@[k]),
        decreases es.len() - j,
    {
        let e = &es[j];
        assert(graph::row_ok(ts@, *e));
        if pcs[e.dst] == BODY {
            if !after[e.dst] || e.mark != 0 { return false; }
            let mut p = 0;
            while p < 13
                invariant p <= 13, e.src < ts.len(),
                    forall|i: int| 0 <= i < p && #[trigger] ts@[e.src as int][i] ==> i == 5,
                decreases 13 - p,
            {
                if p != 5 && ts[e.src][p] { return false; }
                p += 1;
            }
        }
        if after[e.src] && (!after[e.dst] || pcs[e.dst] == BODY || e.mark != 0) { return false; }
        j += 1;
    }
    true
}

// The original native transition determines precisely which selected, enrolled
// invocation reached the new address, including when the same PC is seen in a preamble.
pub proof fn exact(ts: Seq<[bool;13]>, es: Seq<Edge>, pcs: Seq<u64>, after: Seq<bool>, start: usize,
    n: Native, v: ObserverState, a: Action)
    requires monitor::ready(ts, es, pcs, start), graph::represented(ts, n.cursors), monitor::denotes(v,n),
        forall|j: int| 0 <= j < es.len() ==> edge_ok(ts, pcs, after, #[trigger] es[j]),
    ensures monitor::transition(n,a,es,pcs,start) matches Some((end,msg,step)) ==> {
        &&& monitor::response(v,msg) matches Some((w,m)) && monitor::denotes(w,end)
            && graph::represented(ts,end.cursors)
        &&& hit(v,msg) == (step matches Some(s) && pcs[es[s.edge as int].dst as int] == BODY)
    },
{
    monitor::exact_step(ts,es,pcs,start,n,v,a);
    if let Action::Transfer(j) = a {
        if let Some((end,msg,step)) = monitor::transition(n,a,es,pcs,start) {
            let i = n.current.unwrap() as int;
            let e = es[j as int];
            assert(edge_ok(ts,pcs,after,e));
            assert(ts[e.src as int][n.cursors[i].phase]);
            assert(v.slots[i] == n.cursors[i].phase as u8);
        }
    }
}

pub open spec fn quiet_for(who: nat, es: Seq<Edge>, pcs: Seq<u64>, xs: Seq<Step>) -> bool {
    forall|j:int| 0 <= j < xs.len() && (#[trigger] xs[j]).owner == who ==> {
        let e = es[xs[j].edge as int];
        e.mark == 0 && pcs[e.dst as int] != BODY
    }
}

// A different owner can still issue, return, or reach a failure mark.
pub proof fn later(ts: Seq<[bool;13]>, es: Seq<Edge>, pcs: Seq<u64>, after: Seq<bool>,
    w: Seq<Cursor>, xs: Seq<Step>, who: nat)
    requires who < w.len(), w[who as int].pc < after.len(), after[w[who as int].pc as int],
        forall|j:int| 0 <= j < es.len() ==> edge_ok(ts,pcs,after,#[trigger] es[j]),
    ensures graph::walk(es,w,xs).is_some() ==> quiet_for(who,es,pcs,xs),
    decreases xs.len(),
{
    if xs.len() > 0 && graph::walk(es,w,xs).is_some() {
        let s = xs.first();
        let e = es[s.edge as int];
        let v = graph::advance(w,s.owner,e);
        assert(edge_ok(ts,pcs,after,e));
        if s.owner != who { assert(v[who as int] == w[who as int]); }
        later(ts,es,pcs,after,v,xs.drop_first(),who);
        assert forall|j:int| 0 <= j < xs.len() && (#[trigger] xs[j]).owner == who implies {
            let row = es[xs[j].edge as int]; row.mark == 0 && pcs[row.dst as int] != BODY
        } by {
            if j>0 { assert(xs[j] == xs.drop_first()[j-1]); }
        }
    }
}

pub proof fn dropped(v: ObserverState, msg: Public)
    requires !monitor::keep(msg), msg != Public::Access(BODY),
        v.current matches Some(i) ==> i < v.slots.len(),
    ensures monitor::response(v,msg) == Some((v,0u8)), !hit(v,msg),
{ monitor::invisible(v,msg); }
}
