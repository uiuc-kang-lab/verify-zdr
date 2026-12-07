//! Deadlines armed by the first public client EOF return in the observer clock.
use crate::{addressed::Address,deferred_publication as dep,jittered_recipient::Clock,
    staged_output as st,write_continuation::weighted};
use crate::{distance as d,history_distance::Bins,prefix_distance as pd};
use vstd::prelude::*;

verus! {
pub type Anchor=Option<nat>;

pub open spec fn advance(anchor:Anchor,event:Anchor)->Anchor {
    if anchor.is_some() {anchor} else {event}
}

pub open spec fn opportunities(anchor:Anchor,now:nat)->(bool,bool) {
    match anchor {
        Some(eof)=>(now>=eof+1_000_000_000,now>=eof+1_100_000_000),
        None=>(false,false),
    }
}

pub open spec fn backend<S,A,C,P>(net:Clock<S,A,C,P>,eof:spec_fn(P)->Anchor)
    ->st::Backend<(S,Anchor),A,C,P> {
    |s:(S,Anchor),a:A,c:C| {
        let (next,p,now,w,k)=net(s.0,a,c);
        let anchor=advance(s.1,eof(p));
        let (write,close)=opportunities(anchor,now);
        ((next,anchor),p,w && write,k && close)
    }
}

pub open spec fn from_public<P>(history:Seq<P>,eof:spec_fn(P)->Anchor)->Anchor
    decreases history.len(),
{
    if history.len()==0 {None}
    else {advance(from_public(history.drop_last(),eof),eof(history.last()))}
}

// On equal public prefixes, only crossing a deadline or a dispatch decision
// can split the gates. The raw local clock readings can differ arbitrarily.
pub proof fn prefix<S,R,A,C,T,P>(left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,eof:spec_fn(P)->Anchor,
    h:Seq<P>,s:S,r:R,a:A,c:C,t:T)
    requires left(s,a,c).1==right(r,a,t).1,
    ensures ({
        let anchor=from_public(h,eof);
        let l=backend(left,eof)((s,anchor),a,c);let v=backend(right,eof)((r,anchor),a,t);
        let next=from_public(h.push(l.1),eof);
        let (wl,cl)=opportunities(next,left(s,a,c).2);let (wr,cr)=opportunities(next,right(r,a,t).2);
        &&& l.0.1==next && v.0.1==next
        &&& l.2!=v.2 ==> wl!=wr || left(s,a,c).3!=right(r,a,t).3
        &&& l.3!=v.3 ==> cl!=cr || left(s,a,c).4!=right(r,a,t).4
        &&& next.is_none() ==> !l.2 && !v.2 && !l.3 && !v.3
    }),
{
    let p=left(s,a,c).1;
    assert(h.push(p).drop_last()==h);
}

pub open spec fn nominal<P>(h:pd::Hist<P>,eof:spec_fn(P)->Anchor)->Option<(nat,nat)> {
    match from_public(h.map(|i:int,row:crate::joint::Round<P>| row.public),eof) {
        Some(t)=>Some((t+1_000_000_000,t+1_100_000_000)),
        None=>None,
    }
}

// Exact independent-law statement, including stops before arming. The tests
// can see the entire stopped history, including addressed recipient replies.
pub proof fn zero_increment<P>(rows:Bins<pd::Hist<P>>,eof:spec_fn(P)->Anchor,n:nat)
    requires d::left_total(rows)>0,d::right_total(rows)>0,
    ensures d::variation(pd::group(rows,|h:pd::Hist<P>| {
        let cut=pd::prefix(h,n); (cut,nominal(cut,eof))
    }))==pd::seen(rows,n),
{
    let cut=|h:pd::Hist<P>| pd::prefix(h,n);
    let extend=|h:pd::Hist<P>| (h,nominal(h,eof));
    let pair=|h:pd::Hist<P>| {let cut=pd::prefix(h,n); (cut,nominal(cut,eof))};
    pd::coarsen(rows,pair,cut,|x:(pd::Hist<P>,Option<(nat,nat)>)| x.0);
    pd::coarsen(rows,cut,pair,extend);
}

// Both backends compute their own anchor even on different histories.
pub proof fn application<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,left:Clock<S,A,C,P>,
    right:Clock<R,A,T,P>,eof:spec_fn(P)->Anchor,rows:Seq<(dep::Trial<(S,Anchor),(R,Anchor),A,C,T,P>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> ({
        let z=(#[trigger] rows[i]).0;
        dep::qualified(owner,page,slots,z) && z.ls.1.is_none() && z.rs.1.is_none()
    }),
    ensures ({
        let l=backend(left,eof);let r=backend(right,eof);
        let x=weighted(rows,|z:dep::Trial<(S,Anchor),(R,Anchor),A,C,T,P>|
            dep::vote(owner,page,slots,l,z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test));
        let y=weighted(rows,|z:dep::Trial<(S,Anchor),(R,Anchor),A,C,T,P>|
            dep::vote(owner,page,slots,r,z.right,z.rs,z.rp,z.rc,z.env,z.host,z.test));
        let risk=weighted(rows,|z:dep::Trial<(S,Anchor),(R,Anchor),A,C,T,P>|
            dep::charge(owner,page,slots,l,r,z));
        &&& x<=y+risk && y<=x+risk
    }),
{
    dep::acceptance(owner,page,slots,backend(left,eof),backend(right,eof),rows);
}
}
