use vstd::prelude::*;
use crate::blind::{accepts,Candidate,Offset,Observer};
use crate::reduction::run;
use crate::primitive::{chunks,input};
verus! {

pub struct Work {pub attempts:nat,pub queries:nat,pub mac_blocks:nat,pub wire:nat,pub ad:nat}
pub open spec fn empty()->Work {Work{attempts:0,queries:0,mac_blocks:0,wire:0,ad:0}}
pub open spec fn add(a:Work,b:Work)->Work {Work{attempts:a.attempts+b.attempts,queries:a.queries+b.queries,
    mac_blocks:a.mac_blocks+b.mac_blocks,wire:a.wire+b.wire,ad:a.ad+b.ad}}
pub open spec fn single(c:Candidate,active:bool)->Work {
    if active {Work{attempts:1,queries:1,mac_blocks:input(c).len()/16,wire:c.text.len()+16,ad:c.ad.len()}}
    else {Work{attempts:1,..empty()}}
}
// Counts only work by the first-success tester. The wire/AD columns are
// bytes authenticated on full-tag queries; public length checks count separately.
pub open spec fn spent(m:nat,s:Seq<nat>,h:Offset,o:Observer,hist:Seq<bool>,q:nat)->Work decreases q {
    if q==0 || o(hist).is_none() {empty()} else {
        let c=o(hist).unwrap();let issue=c.nonce<s.len() && c.tag.is_some();
        let here=single(c,issue);
        if issue && accepts(m,s,h,c) {here}
        else {add(here,spent(m,s,h,o,hist.push(false),(q-1) as nat))}
    }
}
pub open spec fn domain(o:Observer,hist:Seq<bool>,q:nat,cipher:nat,ad:nat)->bool decreases q {
    if q==0 || o(hist).is_none() {true} else {
        let c=o(hist).unwrap();
        (c.tag.is_some() ==> c.text.len()+16<=cipher && c.ad.len()<=ad)
            && domain(o,hist.push(false),(q-1) as nat,cipher,ad)
    }
}
pub open spec fn limit(cipher:nat,ad:nat)->nat {
    if cipher<16 {0} else {(ad+15)/16+((cipher-16) as nat+15)/16+1}
}
pub proof fn one(c:Candidate,cipher:nat,ad:nat)
    requires c.text.len()+16<=cipher,c.ad.len()<=ad,
    ensures input(c).len()/16<=limit(cipher,ad) {
    chunks(c);
    assert((c.ad.len()+15)/16<=(ad+15)/16) by(nonlinear_arith) requires c.ad.len()<=ad;
    assert((c.text.len()+15)/16<=((cipher-16) as nat+15)/16) by(nonlinear_arith)
        requires c.text.len()+16<=cipher,cipher>=16;
}
pub open spec fn bounded(w:Work,cipher:nat,ad:nat)->bool {
    w.queries<=w.attempts && w.mac_blocks<=w.queries*limit(cipher,ad)
        && w.wire<=w.queries*cipher && w.ad<=w.queries*ad
}
proof fn sum_upper(a:nat,b:nat,u:nat,v:nat,k:nat)
    requires a<=u*k,b<=v*k, ensures a+b<=(u+v)*k {
    assert((u+v)*k==u*k+v*k) by(nonlinear_arith);
}
proof fn combined(a:Work,b:Work,cipher:nat,ad:nat)
    requires bounded(a,cipher,ad),bounded(b,cipher,ad),
    ensures bounded(add(a,b),cipher,ad) {
    sum_upper(a.mac_blocks,b.mac_blocks,a.queries,b.queries,limit(cipher,ad));
    sum_upper(a.wire,b.wire,a.queries,b.queries,cipher);
    sum_upper(a.ad,b.ad,a.queries,b.queries,ad);
}
proof fn no_work(cipher:nat,ad:nat)
    ensures bounded(empty(),cipher,ad) {
    assert(0nat*limit(cipher,ad)==0 && 0nat*cipher==0 && 0nat*ad==0) by(nonlinear_arith);
}
proof fn contribution(c:Candidate,issue:bool,cipher:nat,ad:nat)
    requires issue ==> c.text.len()+16<=cipher && c.ad.len()<=ad,
    ensures bounded(single(c,issue),cipher,ad) {
    if issue {
        one(c,cipher,ad);
        assert(1nat*limit(cipher,ad)==limit(cipher,ad) && 1nat*cipher==cipher && 1nat*ad==ad) by(nonlinear_arith);
    } else {no_work(cipher,ad);}
}
pub proof fn totals(m:nat,s:Seq<nat>,h:Offset,o:Observer,hist:Seq<bool>,q:nat,cipher:nat,ad:nat)
    requires domain(o,hist,q,cipher,ad),
    ensures ({
        let w=spent(m,s,h,o,hist,q);
        &&& w.queries==run(m,s,h,o,hist,q).1
        &&& w.attempts<=q && bounded(w,cipher,ad)
    }),decreases q {
    if q==0 || o(hist).is_none() {no_work(cipher,ad);} else {
        let c=o(hist).unwrap();let issue=c.nonce<s.len() && c.tag.is_some();
        contribution(c,issue,cipher,ad);
        if !(issue && accepts(m,s,h,c)) {
            let j=(q-1) as nat; let next=hist.push(false);
            totals(m,s,h,o,next,j,cipher,ad);
            combined(single(c,issue),spent(m,s,h,o,next,j),cipher,ad);
        }
    }
}
pub proof fn selected()
    ensures limit(16,32)==3,limit(61466,0)==3842,limit(16417,0)==1027,
        4*(4*limit(16,32))+2*(limit(16,32)+limit(61466,0)+limit(16,32)+limit(61466,0))==15428 {}
}
