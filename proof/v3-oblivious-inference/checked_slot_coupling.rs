//! Cross-arm partial coupling for one enrolled direct-slot recipient.
use crate::{checked_slot_reconstruction as rec,checked_slot_reads as reads,
    joint as j,mailbox_pipe as fifo,read_risk as risk};
use vstd::prelude::*;

verus! {

pub struct Atom<H> {
    pub history:fifo::History<Option<H>>,pub address:j::Address,pub private_body:Seq<u8>,
}
pub open spec fn full<H>(a:Atom<H>)->rec::View<H> {rec::bind(a.history,a.address)}
pub open spec fn summary<H>(a:Atom<H>)->rec::Summary<H> {rec::pack(a.history,a.address)}
pub open spec fn coherent<H>(a:Atom<H>)->bool {reads::collected(a.history).is_prefix_of(a.private_body)}
pub open spec fn consumed<H>(a:Atom<H>)->Seq<u8> {
    a.private_body.take(rec::amount(summary(a)) as int)
}

// Each atom can have its own prompt, body, stop, address and schedule. A
// selected-image body is also valid whenever checked_slot_reads::checked_prefix
// proves coherence. No unobserved suffix is provided to the test.
pub open spec fn actual<H>(ticks:Seq<reads::Tick<H>>,frozen:Option<Seq<u8>>,address:j::Address)->Atom<H> {
    Atom{history:reads::run(ticks,frozen).history,address,private_body:reads::body(frozen)}
}
pub proof fn stopped_atom<H>(ticks:Seq<reads::Tick<H>>,f:Option<Seq<u8>>,addr:j::Address)
    ensures coherent(actual(ticks,f,addr)),
{
    reads::stopped_reads(ticks,f);
    assert(reads::run(ticks,f).seen.is_prefix_of(reads::body(f)));
}

// The reduced observations and consumed payload belong to the very same
// original trial. In particular the joint law is never a product of marginals.
pub open spec fn agrees<H>(a:Atom<H>,b:Atom<H>)->bool {
    summary(a)==summary(b) && consumed(a)==consumed(b)
}
pub open spec fn shape_of<H>(v:rec::View<H>)->rec::Summary<H> {
    v.map(|_:int,row:(Option<H>,Option<(j::Address,fifo::Reply)>)|
        (row.0,match row.1 {Some((a,r))=>Some((a,rec::shape(r))),None=>None}))
}
pub open spec fn payload_of<H>(v:rec::View<H>)->Seq<u8> decreases v.len() {
    if v.len()==0 {Seq::empty()} else {
        let b=match v.last().1 {Some((_,fifo::Reply::Bytes(bytes)))=>bytes,_=>Seq::empty()};
        payload_of(v.drop_last())+b
    }
}
proof fn projections<H>(h:fifo::History<Option<H>>,addr:j::Address)
    ensures shape_of(rec::bind(h,addr))==rec::pack(h,addr),
        payload_of(rec::bind(h,addr))==reads::collected(h),
    decreases h.len()
{
    assert(shape_of(rec::bind(h,addr)) =~= rec::pack(h,addr));
    if h.len()>0 {
        let p=h.drop_last();projections(p,addr);
        assert(rec::bind(h,addr).drop_last() =~= rec::bind(p,addr));
        assert(rec::bind(h,addr).last()==rec::bind(h,addr)[h.len() as int-1]);
    }
}

pub proof fn exact_pair<H>(a:Atom<H>,b:Atom<H>)
    requires coherent(a),coherent(b),
    ensures (full(a)==full(b))==agrees(a,b),
{
    rec::lossless(a.history,a.address,a.private_body);
    rec::lossless(b.history,b.address,b.private_body);
    assert(consumed(a) =~= reads::collected(a.history));
    assert(consumed(b) =~= reads::collected(b.history));
    if agrees(a,b) {
        rec::unread_suffix(summary(a),a.private_body,b.private_body);
    }
    if full(a)==full(b) {
        projections(a.history,a.address);projections(b.history,b.address);
    }
}

// A common policy can inspect any visited prefix, including choosing to stop.
// Equal credited histories reproduce those original decisions and final tests.
pub proof fn paired_stops<H,A>(a:Atom<H>,b:Atom<H>,policy:spec_fn(rec::View<H>)->Option<A>,
    test:spec_fn(rec::View<H>)->bool)
    requires coherent(a),coherent(b),agrees(a,b),
    ensures full(a).len()==full(b).len(), forall|k:nat|k<=full(a).len() ==>
        policy(#[trigger] full(a).take(k as int))==policy(full(b).take(k as int)) &&
        test(full(a).take(k as int))==test(full(b).take(k as int)),
{exact_pair(a,b);}

#[verifier::auto_ext_equal(assert, ensures)]
proof fn matched_credit(m:nat,w:spec_fn(nat)->real,good:spec_fn(nat)->bool)
    ensures risk::avg(m,w,|i:nat|1real-(if good(i) {0real} else {1real}))==
        risk::sum(m,w)-risk::event_mass(m,w,|i:nat|!good(i)),
    decreases m,
{
    if m>0 {
        let k=(m-1) as nat;
        matched_credit(k,w,good);
        let f=|i:nat|1real-(if good(i) {0real} else {1real});
        let bad=|i:nat|!good(i);
        assert(risk::avg(m,w,f)==risk::avg(k,w,f)+w(k)*f(k));
        assert(risk::event_mass(m,w,bad)==risk::event_mass(k,w,bad)+(if bad(k) {w(k)} else {0real}));
        if good(k) {
            assert(f(k)==1real);
            assert(w(k)*f(k)==w(k)) by(nonlinear_arith) requires f(k)==1real;
        } else {
            assert(f(k)==0real);
            assert(w(k)*f(k)==0real) by(nonlinear_arith) requires f(k)==0real;
        }
    }
}

// The original test retains its private environment state (including coins,
// prompt, or other side information). Its association with each stopped
// history is preserved on each arm. The host projection gains no field.
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn private_case_advantage<H,C>(a:nat,b:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,
    left:spec_fn(nat)->Atom<H>,right:spec_fn(nat)->Atom<H>,
    left_case:spec_fn(nat)->C,right_case:spec_fn(nat)->C,test:spec_fn(C,rec::View<H>)->bool)
    requires risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        forall|i:nat|i<a ==> risk::projected_mass(m,w,l,i)<=#[trigger] p(i),
        forall|i:nat|i<b ==> risk::projected_mass(m,w,r,i)<=#[trigger] q(i),
        forall|k:nat|k<m ==> #[trigger] w(k)>=0real && l(k)<a && r(k)<b &&
            (w(k)>0real ==> coherent(left(l(k))) && coherent(right(r(k)))),
    ensures ({
        let x=|i:nat|if test(left_case(i),full(left(i))) {1real} else {0real};
        let y=|i:nat|if test(right_case(i),full(right(i))) {1real} else {0real};
        let gap=risk::avg(a,p,x)-risk::avg(b,q,y);
        let unmatched=1real-risk::sum(m,w);
        let discrepancies=risk::event_mass(m,w,|k:nat|!(left_case(l(k))==right_case(r(k)) && agrees(left(l(k)),right(r(k)))));
        - (unmatched+discrepancies)<=gap<=unmatched+discrepancies
    })
{
    let x=|i:nat|if test(left_case(i),full(left(i))) {1real} else {0real};
    let y=|i:nat|if test(right_case(i),full(right(i))) {1real} else {0real};
    let good=|k:nat|left_case(l(k))==right_case(r(k)) && agrees(left(l(k)),right(r(k)));
    // An unvalidated zero-weight row gives no credit; the numerical unit
    // discrepancy changes neither the expense nor either test marginal.
    let e=|k:nat|if good(k) && w(k)>0real {0real} else {1real};
    assert forall|k:nat|k<m implies #[trigger] w(k)>=0real && l(k)<a && r(k)<b
        && -e(k)<=x(l(k))-y(r(k))<=e(k) by {
        assert(w(k)>=0real);
        if w(k)>0real && good(k) {exact_pair(left(l(k)),right(r(k)));}
    }
    risk::transport_bound(a,b,m,p,q,w,l,r,x,y,e);
    zero_rows(m,w,good);
    matched_credit(m,w,good);
    assert((|k:nat|1real-e(k)) =~= (|k:nat|1real-(if good(k) && w(k)>0real {0real} else {1real})));
    assert((|k:nat|!good(k)) =~= (|k:nat|!(left_case(l(k))==right_case(r(k)) && agrees(left(l(k)),right(r(k))))));
    assert(risk::avg(m,w,|k:nat|1real-e(k))==risk::sum(m,w)-risk::event_mass(m,w,|k:nat|!good(k)));
}
// l and r select original trial indices for each proposed assignment. Several
// rows may use one index, up to its original marginal mass on each arm.
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn stopped_advantage<H>(a:nat,b:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,
    left:spec_fn(nat)->Atom<H>,right:spec_fn(nat)->Atom<H>,test:spec_fn(rec::View<H>)->bool)
    requires risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        forall|i:nat|i<a ==> risk::projected_mass(m,w,l,i)<=#[trigger] p(i),
        forall|i:nat|i<b ==> risk::projected_mass(m,w,r,i)<=#[trigger] q(i),
        forall|k:nat|k<m ==> #[trigger] w(k)>=0real && l(k)<a && r(k)<b &&
            (w(k)>0real ==> coherent(left(l(k))) && coherent(right(r(k)))),
    ensures ({
        let x=|i:nat|if test(full(left(i))) {1real} else {0real};
        let y=|i:nat|if test(full(right(i))) {1real} else {0real};
        let gap=risk::avg(a,p,x)-risk::avg(b,q,y);
        let unmatched=1real-risk::sum(m,w);
        let discrepancies=risk::event_mass(m,w,|k:nat|!agrees(left(l(k)),right(r(k))));
        - (unmatched+discrepancies)<=gap<=unmatched+discrepancies
    })
{
    let unit=|_:nat|();
    let lifted=|_:(),v:rec::View<H>|test(v);
    private_case_advantage(a,b,m,p,q,w,l,r,left,right,unit,unit,lifted);
    assert((|i:nat|if lifted(unit(i),full(left(i))) {1real} else {0real})
        =~= (|i:nat|if test(full(left(i))) {1real} else {0real}));
    assert((|i:nat|if lifted(unit(i),full(right(i))) {1real} else {0real})
        =~= (|i:nat|if test(full(right(i))) {1real} else {0real}));
    assert((|k:nat|!(unit(l(k))==unit(r(k)) && agrees(left(l(k)),right(r(k)))))
        =~= (|k:nat|!agrees(left(l(k)),right(r(k)))));
}
proof fn zero_rows(m:nat,w:spec_fn(nat)->real,good:spec_fn(nat)->bool)
    requires forall|k:nat|k<m ==> #[trigger] w(k)>=0real,
    ensures risk::avg(m,w,|k:nat|1real-(if good(k) && w(k)>0real {0real} else {1real}))==
        risk::avg(m,w,|k:nat|1real-(if good(k) {0real} else {1real})),
    decreases m,
{
    if m>0 {
        let k=(m-1) as nat;
        zero_rows(k,w,good);
        assert(w(k)>=0real);
        if good(k) && w(k)==0real {}
    }
}

} // verus!
