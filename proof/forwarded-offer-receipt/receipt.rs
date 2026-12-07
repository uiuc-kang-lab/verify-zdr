use vstd::prelude::*;
use crate::{forward_bank as bank, packet_events as cv, public_key_sampling as curve};

verus! {
pub type Bytes = Seq<u8>;

pub struct Owner {pub key:Bytes,pub binding:Bytes}
pub open spec fn for_owner(e:cv::Event,owner:Owner)->bool {
    e.site==cv::Site::SendR && e.fields.static_key==owner.key && e.fields.prologue==owner.binding
}

pub open spec fn frozen(es:Seq<cv::Event>,owner:Owner)->Seq<Bytes> decreases es.len() {
    if es.len()==0 {Seq::empty()} else {
        let tail=frozen(es.drop_last(),owner);
        if for_owner(es.last(),owner) {tail.push(es.last().fields.ei)} else {tail}
    }
}

proof fn enrolled(es:Seq<cv::Event>,owner:Owner,j:int)
    requires 0<=j<es.len(), for_owner(es[j],owner),
    ensures frozen(es,owner).contains(es[j].fields.ei),
    decreases es.len(),
{
    if j<es.len()-1 {
        let s=es.drop_last();assert(s[j]==es[j]);
        enrolled(s,owner,j);
        let a=frozen(s,owner); let key=es[j].fields.ei;
        let k=choose|k:int| 0<=k<a.len() && a[k]==key;
        assert(frozen(es,owner)[k]==a[k]);
    } else {
        assert(es[j]==es.last());
        assert(frozen(es,owner).last()==es[j].fields.ei);
    }
}

// The association specifies only the receipt-side observation. It never supplies a sender.
pub open spec fn observed(es:Seq<cv::Event>,owner:Owner,first:Bytes,ct:Bytes,digest:Bytes)->bool {
    es.len()>0 && es.last().site==cv::Site::Receipt
        && es.last().fields.static_key==owner.key && es.last().fields.prologue==owner.binding
        && first.len()==48 && es.last().fields.ei==first.take(32)
        && es.last().fields.payload1_enc==first.skip(32)
        && es.last().fields.counter==0 && es.last().fields.ciphertext==ct && es.last().receipt==Some(digest)
}

pub open spec fn later(es:Seq<cv::Event>,cut:int)->bool {
    exists|j:int| cut<=j<es.len()-1 && #[trigger] cv::sender(cv::Query::Receipt,es[j])
        && es[j].fields==es.last().fields
}

pub proof fn terminal_origin(es:Seq<cv::Event>,past:Seq<cv::Event>,owner:Owner,first:Bytes,ct:Bytes,
                            digest:Bytes,fd:spec_fn(Bytes)->Bytes)
    requires past.len()<es.len(), es.take(past.len() as int)==past,
        observed(es,owner,first,ct,digest), cv::counts(cv::Query::Receipt,es,fd),
    ensures frozen(past,owner).contains(first.take(32)) || later(es,past.len() as int),
        digest==fd(ct),
{
    let end=es.len()-1;
    assert(es[end]==es.last());
    let j=cv::whole(cv::Query::Receipt,es,end,fd);
    assert(j<end);
    if j<past.len() {
        assert(past[j]==es[j]);enrolled(past,owner,j);
    } else {assert(later(es,past.len() as int));}
}

pub struct Row {pub credited:bool,pub owner:Owner,pub events:Seq<cv::Event>,pub first:Bytes,pub ct:Bytes,pub digest:Bytes}

pub open spec fn associated(row:Row,owner:Owner,past:Seq<cv::Event>,ei:Bytes)->bool {
    row.owner.key==owner.key && row.owner.binding==owner.binding
        && past.len()<row.events.len() && row.events.take(past.len() as int)==past
        && row.first.take(32)==ei && observed(row.events,owner,row.first,row.ct,row.digest)
}

// Disjoint exceptions use this priority. A credited unassociated row consumes its own ticket.
pub open spec fn exception(row:Row,owner:Owner,past:Seq<cv::Event>,ei:Bytes,fd:spec_fn(Bytes)->Bytes)->bool {
    row.credited && (!associated(row,owner,past,ei) || !cv::counts(cv::Query::Receipt,row.events,fd)
        || later(row.events,past.len() as int))
}

proof fn tally(public:bank::Public,owner:Owner,past:Seq<cv::Event>,rows:spec_fn(nat)->Row,fd:spec_fn(Bytes)->Bytes,n:nat)
    ensures bank::tickets(|i:nat|rows(i).credited,n) <=
        bank::tickets(|i:nat|bank::hit(public,frozen(past,owner),i),n) +
        bank::tickets(|i:nat|exception(rows(i),owner,past,bank::drawn(public,i),fd),n),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        tally(public,owner,past,rows,fd,i);
        let r=rows(i); let ei=bank::drawn(public,i);
        if r.credited && !exception(r,owner,past,ei,fd) {
            terminal_origin(r.events,past,owner,r.first,r.ct,r.digest,fd);
            assert(bank::hit(public,frozen(past,owner),i));
        }
    }
}

pub proof fn offline_forwarder(public:bank::Public,owner:Owner,past:Seq<cv::Event>,rows:spec_fn(nat)->Row,
                              fd:spec_fn(Bytes)->Bytes)
    requires curve::standard_quotient(public),
    ensures bank::tickets(|i:nat|rows(i).credited,curve::alphabet()) <= 2*frozen(past,owner).len()
        + bank::tickets(|i:nat|exception(rows(i),owner,past,bank::drawn(public,i),fd),curve::alphabet()),
{
    tally(public,owner,past,rows,fd,curve::alphabet());
    bank::archive_bound(public,frozen(past,owner),curve::alphabet());
}
}

verus! {
pub struct History {
    pub weight:nat,pub owner:Owner,pub past:Seq<cv::Event>,pub outcomes:spec_fn(nat)->Row,
}
pub struct Totals {pub denominator:nat,pub completed:nat,pub exceptions:nat,pub bank_capacity:nat}

pub open spec fn totals(hist:Seq<History>,public:bank::Public,fd:spec_fn(Bytes)->Bytes)->Totals
    decreases hist.len(),
{
    if hist.len()==0 {Totals{denominator:0,completed:0,exceptions:0,bank_capacity:0}} else {
        let t=totals(hist.drop_last(),public,fd);
        let h=hist.last();let n=curve::alphabet();
        let cap=2*frozen(h.past,h.owner).len();
        Totals{
            denominator:t.denominator+h.weight*n,
            completed:t.completed+h.weight*bank::tickets(|i:nat|(h.outcomes)(i).credited,n),
            exceptions:t.exceptions+h.weight*bank::tickets(|i:nat|exception((h.outcomes)(i),h.owner,h.past,bank::drawn(public,i),fd),n),
            bank_capacity:t.bank_capacity+h.weight*cap,
        }
    }
}

pub proof fn conditioned(hist:Seq<History>,public:bank::Public,fd:spec_fn(Bytes)->Bytes)
    requires curve::standard_quotient(public),
    ensures ({let t=totals(hist,public,fd);t.completed<=t.exceptions+t.bank_capacity}),
    decreases hist.len(),
{
    if hist.len()>0 {
        conditioned(hist.drop_last(),public,fd);
        let h=hist.last();let n=curve::alphabet();
        offline_forwarder(public,h.owner,h.past,h.outcomes,fd);
        let w=h.weight;
        let wins=bank::tickets(|i:nat|(h.outcomes)(i).credited,n);
        let exceptions=bank::tickets(|i:nat|exception((h.outcomes)(i),h.owner,h.past,bank::drawn(public,i),fd),n);
        let cap=2*frozen(h.past,h.owner).len();
        assert(w*wins<=w*exceptions+w*cap) by(nonlinear_arith) requires wins<=exceptions+cap,w>=0;
    }
}

// Bound the public binary observer's advantage by a cross-multiplied lower bound.
// Empirical workloads and cryptographic failure probabilities are separate inputs.
pub proof fn distinguish(hist:Seq<History>,public:bank::Public,fd:spec_fn(Bytes)->Bytes,real_yes:nat,real_total:nat)
    requires curve::standard_quotient(public),0<real_total,real_yes<=real_total,
        totals(hist,public,fd).denominator>0,
    ensures ({let t=totals(hist,public,fd);
       (real_yes*t.denominator) as int-(real_total*t.completed) as int >=
       (real_yes*t.denominator) as int-(real_total*(t.exceptions+t.bank_capacity)) as int}),
{
    conditioned(hist,public,fd);
    let t=totals(hist,public,fd);
    assert(real_total*t.completed<=real_total*(t.exceptions+t.bank_capacity)) by(nonlinear_arith)
        requires t.completed<=t.exceptions+t.bank_capacity,real_total>=0;
}
}
