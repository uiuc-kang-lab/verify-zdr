use vstd::prelude::*;
use crate::{binding_game as g,binding_monitor::Query,extraction::Report,fork_game::{self as pair,Certificate},
    fork_population::{self as pop,Prefix,Row},fork_source::Seen,nitro_client::{Authority,Initiator},probe::Port};

verus! {
pub fn verify<G:Port>(g:&mut G,x:&Seen)->(sent:bool)
    ensures sent==x.report.is_some(),
        sent ==> final(g).calls()==old(g).calls().push(g::Call::Submit(Query::Verify(x.report.unwrap().raw()))),
        !sent ==> final(g).calls()==old(g).calls(),
{
    match &x.report {None=>false,Some(r)=>{g.verify(&r.key,&r.message,&r.signature);true}}
}

pub struct Original {pub run:pair::Run,pub draw_cut:int}
pub type One = spec_fn(Row)->Option<Original>;

pub open spec fn outside(x:Row,inv:Seq<Seq<u8>>)->bool {
    pop::approved(x.outcome) && !inv.contains(x.outcome.unwrap().report.unwrap().message@)
}
pub open spec fn aligned(x:Row,b:Original)->bool {
    let r=x.outcome.unwrap().report.unwrap().raw();let h=b.run;
    &&& 0<=b.draw_cut<=h.at<h.calls.len() && h.calls[h.at]==g::Call::Submit(Query::Verify(r))
    &&& g::before(h.calls,h.at).keys.contains(r.leaf)
    &&& (h.verify)(r.leaf,r.input,r.signature)
}
pub open spec fn sign_at(c:Seq<g::Call>,i:int,r:Report)->bool {
    0<=i<c.len() && c[i]==g::Call::Sign(r.key@,r.message@) && g::before(c,i).keys.contains(r.key@)
}
pub open spec fn issued(c:Seq<g::Call>,lo:int,hi:int,r:Report)->bool {
    exists|i:int|lo<=i<hi && #[trigger] sign_at(c,i,r)
}
proof fn issued_before(c:Seq<g::Call>,r:Report)
    requires g::tables(c).signed.contains((r.key@,r.message@)),
    ensures issued(c,0,c.len() as int,r),
    decreases c.len(),
{
    if c.len()>0 {
        let p=c.drop_last();
        if g::tables(p).signed.contains((r.key@,r.message@)) {
            issued_before(p,r);
            let i=choose|i:int|0<=i<p.len() && #[trigger]sign_at(p,i,r);
            assert(p.take(i) =~= c.take(i));
            assert(sign_at(c,i,r));
        } else {
            let i=c.len()-1;assert(c.take(i) =~= p);
            match c.last() {g::Call::Sign(k,m)=>{assert(k==r.key@ && m==r.message@);},_=>{}}
            assert(sign_at(c,i,r));
        }
    }
}

// A successful non-inventory statement is charged to a chronological cryptographic loss
// or one of three model discrepancies: attribution/verdict, omitted pre-draw signature,
// or a legitimate enrolled signing during this continuation before this verification.
pub open spec fn priced(x:Row,inv:Seq<Seq<u8>>,run:Option<Original>)->bool {
    (run.is_some() && g::lost(run.unwrap().run.calls,run.unwrap().run.verify,run.unwrap().run.hash)) ||
    (outside(x,inv) && (run.is_none() || !aligned(x,run.unwrap()) || {
        let b=run.unwrap();let r=x.outcome.unwrap().report.unwrap();
        issued(b.run.calls,0,b.draw_cut,r) || issued(b.run.calls,b.draw_cut,b.run.at,r)
    }))
}
pub proof fn classify(x:Row,inv:Seq<Seq<u8>>,run:Option<Original>)
    ensures outside(x,inv)==>priced(x,inv,run),
{
    if outside(x,inv) && run.is_some() && aligned(x,run.unwrap()) {
        let b=run.unwrap();let h=b.run;let c=h.calls;let j=h.at;let r=x.outcome.unwrap().report.unwrap();
        let q=Query::Verify(r.raw());
        if g::before(c,j).signed.contains((r.key@,r.message@)) {
            let prefix=c.take(j);issued_before(prefix,r);
            let i=choose|i:int|0<=i<prefix.len() && #[trigger] sign_at(prefix,i,r);
            assert(prefix.take(i) =~= c.take(i));assert(sign_at(c,i,r));
            if i<b.draw_cut {assert(issued(c,0,b.draw_cut,r));}else{assert(issued(c,b.draw_cut,j,r));}
        } else {assert(g::alarm(g::before(c,j),q,h.verify,h.hash));assert(g::lost(c,h.verify,h.hash));}
    }
}

pub open spec fn cost(rows:Seq<Row>,inv:Seq<Seq<u8>>,law:One)->nat decreases rows.len() {
    if rows.len()==0 {0} else {let x=rows.last();cost(rows.drop_last(),inv,law)+if priced(x,inv,law(x)){x.weight}else{0}}
}
proof fn row_cost(r:Seq<Row>,inv:Seq<Seq<u8>>,law:One)
    ensures pop::outside(r,inv)<=cost(r,inv,law), decreases r.len(),
{ if r.len()>0 {row_cost(r.drop_last(),inv,law);classify(r.last(),inv,law(r.last()));} }

pub open spec fn total(p:Seq<Prefix>,laws:Seq<One>)->nat decreases p.len() {
    if p.len()==0 {0} else {let h=p.last();total(p.drop_last(),laws.drop_last())+h.weight*cost(h.rows,h.inventory,laws.last())}
}
pub proof fn bound(p:Seq<Prefix>,laws:Seq<One>) requires p.len()==laws.len(),
    ensures pop::residual(p)<=total(p,laws), decreases p.len(),
{
    if p.len()>0 {
        bound(p.drop_last(),laws.drop_last());let h=p.last();let w=h.weight;let inv=h.inventory;
        row_cost(h.rows,inv,laws.last());let a=pop::outside(h.rows,inv);let b=cost(h.rows,inv,laws.last());
        assert(w*a<=w*b) by(nonlinear_arith) requires a<=b;
    }
}
pub open spec fn accounted<A:Authority,N:Initiator>(x:Certificate,one:Seq<One>,a:nat,r:nat,en:nat,ed:nat)->bool {
    let p=x.prefixes;let w=crate::fork_mass::outer(pop::forest(p));let k=x.threshold;
    &&& one.len()==p.len() && x.games.len()==p.len() && pop::admitted::<A,N>(p,x.slots,x.draw_total,x.nonce_cap)
    &&& x.draw_total>0 && w>0 && r>0 && ed>0 && a<=r
    &&& total(p,one)<=x.outside_cap && pair::total::<N>(p,x.games)<=x.loss_cap
    &&& k*k>w*x.slots*(x.nonce_cap*k+x.loss_cap)
    &&& (x.outside_cap+k)*r*ed+en*r*(w*x.draw_total)<=a*(w*x.draw_total)*ed
}
pub proof fn excludes_class<S,A:Authority,N:Initiator>(eligible:spec_fn(S)->bool,
    witness:spec_fn(S)->Certificate,single:spec_fn(S)->Seq<One>,a:nat,r:nat,en:nat,ed:nat)
    requires forall|s:S| #[trigger]eligible(s) ==> accounted::<A,N>(witness(s),single(s),a,r,en,ed),
    ensures forall|s:S| #[trigger]eligible(s) ==> pair::separates(witness(s),a,r,en,ed),
{
    assert forall|s:S| #[trigger]eligible(s) implies pair::cert::<A,N>(witness(s),a,r,en,ed) by {
        bound(witness(s).prefixes,single(s));
    }
    pair::every::<S,A,N>(eligible,witness,a,r,en,ed);
}
}
