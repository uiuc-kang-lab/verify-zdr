use vstd::prelude::*;
use crate::{binding_game as g,binding_monitor::Query,fork_mass as f,fork_population::{self as pop,Prefix,Row},
    fork_source as s,nitro_client::{Authority,Initiator}};

verus! {
// Each cell is a possible complete reduction run for that ordered pair.
// Absence is allowed: it costs weight when an actual matched pair needs credit.
pub struct Run {pub calls:Seq<g::Call>,pub at:int,pub verify:g::Verify,pub hash:g::Hash256}
pub type Kernel = spec_fn(Row,Row)->Option<Run>;

pub open spec fn charge(x:Row,y:Row,inv:Seq<Seq<u8>>)->bool {
    x.outcome.is_some() && y.outcome.is_some() && s::charged(x.outcome.unwrap(),y.outcome.unwrap(),inv)
}
pub open spec fn matches<N:Initiator>(r:Run,x:Row,y:Row)->bool {
    let a=x.outcome.unwrap().report.unwrap().preimage@;let b=y.outcome.unwrap().report.unwrap().preimage@;
    &&& 0<=r.at<r.calls.len() && r.calls[r.at]==g::Call::Submit(Query::Compare(a,b))
    &&& (r.hash)(a)==N::digest(a) && (r.hash)(b)==N::digest(b)
}
pub open spec fn paid<N:Initiator>(x:Row,y:Row,inv:Seq<Seq<u8>>,run:Option<Run>)->bool {
    (run.is_some() && g::lost(run.unwrap().calls,run.unwrap().verify,run.unwrap().hash))
    || (charge(x,y,inv) && (run.is_none() || !matches::<N>(run.unwrap(),x,y)))
}
pub proof fn cell<A:Authority,N:Initiator>(x:Row,y:Row,inv:Seq<Seq<u8>>,run:Option<Run>)
    requires x.outcome.is_some()==>x.outcome.unwrap().sound::<A,N>(),
        y.outcome.is_some()==>y.outcome.unwrap().sound::<A,N>(),
    ensures charge(x,y,inv)==>paid::<N>(x,y,inv,run),
{
    if charge(x,y,inv) && run.is_some() && matches::<N>(run.unwrap(),x,y) {
        let a=x.outcome.unwrap();let b=y.outcome.unwrap();let w=run.unwrap();
        s::charged_reuses(a,b,inv);
        let l=a.report.unwrap();let r=b.report.unwrap();
        crate::extraction::common_statement::<A,N>(l,r,a.trial@,b.trial@);
        crate::extraction::distinct_inputs::<A,N>(l,r,a.trial@,b.trial@);
        s::loss::<N>(w.calls,w.at,l.preimage@,r.preimage@,w.verify,w.hash);
    }
}
pub open spec fn right<N:Initiator>(x:Row,b:Seq<Row>,inv:Seq<Seq<u8>>,law:Kernel)->nat decreases b.len() {
    if b.len()==0 {0} else {let y=b.last();right::<N>(x,b.drop_last(),inv,law)+
        if paid::<N>(x,y,inv,law(x,y)){y.weight}else{0}}
}
pub open spec fn weighted<N:Initiator>(a:Seq<Row>,b:Seq<Row>,inv:Seq<Seq<u8>>,law:Kernel)->f::Rows decreases a.len() {
    if a.len()==0 {Seq::empty()} else {let x=a.last();
        weighted::<N>(a.drop_last(),b,inv,law).push(s::ticket(x.outcome,inv,x.weight*right::<N>(x,b,inv,law)))}
}
pub open spec fn budget<N:Initiator>(a:Seq<Row>,b:Seq<Row>,inv:Seq<Seq<u8>>,law:Kernel)->nat decreases a.len() {
    if a.len()==0 {0} else {let x=a.last();budget::<N>(a.drop_last(),b,inv,law)+x.weight*right::<N>(x,b,inv,law)}
}
pub open spec fn ok<A:Authority,N:Initiator>(rows:Seq<Row>)->bool {
    forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).outcome.is_some() ==> rows[i].outcome.unwrap().sound::<A,N>()
}
proof fn right_bound<A:Authority,N:Initiator>(x:Row,b:Seq<Row>,inv:Seq<Seq<u8>>,i:nat,law:Kernel)
    requires ok::<A,N>(b),x.outcome.is_some(),x.outcome.unwrap().sound::<A,N>(),
        s::ticket(x.outcome,inv,x.weight).slot==Some(i),
    ensures f::different(pop::draws(b,inv),i,x.outcome.unwrap().nonce)<=right::<N>(x,b,inv,law),
    decreases b.len(),
{
    if b.len()>0 {
        let prev=b.drop_last();let y=b.last();let t=s::ticket(y.outcome,inv,y.weight);
        assert(forall|j:int|0<=j<prev.len() ==> #[trigger]prev[j]==b[j]);
        right_bound::<A,N>(x,prev,inv,i,law);
        assert(pop::draws(b,inv).drop_last() =~= pop::draws(prev,inv));
        if t.slot==Some(i) && t.nonce!=x.outcome.unwrap().nonce {
            assert(charge(x,y,inv));cell::<A,N>(x,y,inv,law(x,y));
        }
    }
}
proof fn slot_bound<A:Authority,N:Initiator>(a:Seq<Row>,b:Seq<Row>,inv:Seq<Seq<u8>>,i:nat,law:Kernel)
    requires ok::<A,N>(a),ok::<A,N>(b),
    ensures f::pair_at(pop::draws(a,inv),pop::draws(b,inv),i)<=f::count(weighted::<N>(a,b,inv,law),i),
    decreases a.len(),
{
    if a.len()>0 {
        let old=a.drop_last();let x=a.last();let t=s::ticket(x.outcome,inv,x.weight);
        assert(forall|j:int|0<=j<old.len() ==> #[trigger]old[j]==a[j]);
        slot_bound::<A,N>(old,b,inv,i,law);
        assert(pop::draws(a,inv).drop_last() =~= pop::draws(old,inv));
        assert(weighted::<N>(a,b,inv,law).drop_last() =~= weighted::<N>(old,b,inv,law));
        if t.slot==Some(i) {
            right_bound::<A,N>(x,b,inv,i,law);
            let d=f::different(pop::draws(b,inv),i,x.outcome.unwrap().nonce);let v=right::<N>(x,b,inv,law);
            assert(x.weight*d<=x.weight*v) by(nonlinear_arith) requires d<=v;
        }
    }
}
proof fn bucket_sum<A:Authority,N:Initiator>(a:Seq<Row>,inv:Seq<Seq<u8>>,m:nat,law:Kernel)
    requires ok::<A,N>(a),
    ensures f::comparisons(pop::draws(a,inv),m)<=f::covered(weighted::<N>(a,a,inv,law),m),
    decreases m,
{ if m>0 {let i=(m-1) as nat;bucket_sum::<A,N>(a,inv,i,law);slot_bound::<A,N>(a,a,inv,i,law);} }

proof fn single_payment<N:Initiator>(a:Seq<Row>,b:Seq<Row>,inv:Seq<Seq<u8>>,m:nat,law:Kernel)
    ensures f::covered(weighted::<N>(a,b,inv,law),m)<=budget::<N>(a,b,inv,law),
    decreases a.len(),
{
    if a.len()>0 {
        let old=a.drop_last();let x=a.last();single_payment::<N>(old,b,inv,m,law);
        f::add_ticket(weighted::<N>(old,b,inv,law),s::ticket(x.outcome,inv,x.weight*right::<N>(x,b,inv,law)),m);
    } else {empty(m);}
}
proof fn empty(m:nat) ensures f::covered(Seq::empty(),m)==0, decreases m,
{if m>0 {empty((m-1) as nat);}}

pub open spec fn total<N:Initiator>(p:Seq<Prefix>,kernels:Seq<Kernel>)->nat decreases p.len() {
    if p.len()==0 {0} else {let h=p.last();total::<N>(p.drop_last(),kernels.drop_last())+
        h.weight*budget::<N>(h.rows,h.rows,h.inventory,kernels.last())}
}
pub proof fn cap<A:Authority,N:Initiator>(p:Seq<Prefix>,kernels:Seq<Kernel>,m:nat,d:nat,c:nat)
    requires kernels.len()==p.len(),pop::admitted::<A,N>(p,m,d,c),
    ensures f::alarms(pop::forest(p),m)<=total::<N>(p,kernels),
    decreases p.len(),
{
    if p.len()>0 {
        let old=p.drop_last();let h=p.last();let w=h.weight;let law=kernels.last();
        assert(forall|j:int|0<=j<old.len() ==> #[trigger]old[j]==p[j]);
        cap::<A,N>(old,kernels.drop_last(),m,d,c);
        let f=f::comparisons(pop::draws(h.rows,h.inventory),m);
        let price=budget::<N>(h.rows,h.rows,h.inventory,law);
        if w>0 {
            assert(ok::<A,N>(h.rows));bucket_sum::<A,N>(h.rows,h.inventory,m,law);
            single_payment::<N>(h.rows,h.rows,h.inventory,m,law);
        }
        assert(w*f<=w*price) by(nonlinear_arith) requires w==0 || f<=price;
        assert(pop::forest(p).drop_last() =~= pop::forest(old));
    }
}

// All candidates use the same real acceptance bit and the same claimed epsilon.
// Candidate laws and the common-prefix denominators can vary across programs.
pub struct Certificate {
    pub prefixes:Seq<Prefix>,pub games:Seq<Kernel>,pub slots:nat,pub draw_total:nat,
    pub nonce_cap:nat,pub outside_cap:nat,pub loss_cap:nat,pub threshold:nat,
}
pub open spec fn cert<A:Authority,N:Initiator>(x:Certificate,a:nat,r:nat,en:nat,ed:nat)->bool {
    let p=x.prefixes;let w=f::outer(pop::forest(p));let k=x.threshold;
    &&& x.games.len()==p.len() && pop::admitted::<A,N>(p,x.slots,x.draw_total,x.nonce_cap)
    &&& x.draw_total>0 && w>0 && r>0 && ed>0 && a<=r
    &&& pop::residual(p)<=x.outside_cap && total::<N>(p,x.games)<=x.loss_cap
    &&& k*k>w*x.slots*(x.nonce_cap*k+x.loss_cap)
    &&& (x.outside_cap+k)*r*ed+en*r*(w*x.draw_total)<=a*(w*x.draw_total)*ed
}
pub open spec fn separates(x:Certificate,a:nat,r:nat,en:nat,ed:nat)->bool {
    let p=x.prefixes;let total=f::outer(pop::forest(p))*x.draw_total;
    a*total*ed>pop::votes(p)*r*ed+en*r*total
}
pub proof fn every<S,A:Authority,N:Initiator>(allowed:spec_fn(S)->bool,
    witness:spec_fn(S)->Certificate,real_yes:nat,real_total:nat,en:nat,ed:nat)
    requires forall|s:S| #[trigger]allowed(s) ==> cert::<A,N>(witness(s),real_yes,real_total,en,ed),
    ensures forall|s:S| #[trigger]allowed(s) ==> separates(witness(s),real_yes,real_total,en,ed),
{
    assert forall|s:S| #[trigger]allowed(s) implies separates(witness(s),real_yes,real_total,en,ed) by {
        let x=witness(s);let p=x.prefixes;
        cap::<A,N>(p,x.games,x.slots,x.draw_total,x.nonce_cap);
        pop::exclude::<A,N>(p,x.slots,x.draw_total,x.nonce_cap,x.outside_cap,x.loss_cap,
                           x.threshold,real_yes,real_total,en,ed);
    }
}
}
