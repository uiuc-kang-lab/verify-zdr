//! A fixed, unfitted rank table bounds any Boolean test of one addressed header sample.
use super::*;
use crate::{uniform_policy,weighted};
use vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator;

verus! {

/// On every word mapping to this rank, the proposed ballot has the test result
/// for the rank. The game's separate publication decision changes only the return.
proof fn word_prefix<C:Primitives,K:committed_application::Checkpoint,S>(
    target:Target<K,S>,p:&Policy,f:Test,s:usize,q:nat,j:nat,n:nat,i:usize,
)
    requires uniform::<C,K,S>(target,p,q,s),j<q,n<=65536,
        0<p.tickets().len()<=65536,i<p.tickets().len(),
    ensures ({
        let r=target_block(target,p,f,j,n);let hits=weighted::draws(p.tickets(),i,n);
        &&& shift(r,f(Seq::empty())) && r.proposed<=n && r.returned<=n && r.absent<=n
        &&& if ranks(p,f)(i as nat) { hits<=r.proposed } else { hits+r.proposed<=n }
    }),
    decreases n,
{
    if n>0 {
        let w=(n-1) as nat;
        word_prefix::<C,K,S>(target,p,f,s,q,j,w,i);
        let t=target(j,w);let rec=t.record();let printed=rec.result()==Some(committed_application::Outcome::Published);
        let rank=p.chosen(w as u16);let h=full_record::header(p.support().lengths()[rank as int]);
        assert(t.sound::<C>(p) && t.word()==w as u16);
        assert(rec.cut().bytes==if printed{h}else{Seq::empty()});
        assert(weighted::draws(p.tickets(),i,n)==weighted::draws(p.tickets(),i,w)+if rank==i{1nat}else{0nat});
        shifted(target_block(target,p,f,j,w),row(f,h,rec.cut().bytes,printed),f(Seq::empty()));
    }
}

proof fn independent_blocks<C:Primitives,K:committed_application::Checkpoint,S>(
    target:Target<K,S>,p:&Policy,f:Test,s:usize,q:nat,k:nat,i:usize,
)
    requires uniform::<C,K,S>(target,p,q,s),k<=q,uniform_policy::ordered(p.tickets(),p.tickets().len()),
        0<p.tickets().len()<=65536,i<p.tickets().len(),
    ensures ({
        let r=target_totals(target,p,f,k);let d=65536*k;let a=(65536nat/p.tickets().len())*k;
        &&& shift(r,f(Seq::empty())) && r.proposed<=d && r.returned<=d && r.absent<=d
        &&& if ranks(p,f)(i as nat) { a<=r.proposed } else { a+r.proposed<=d }
    }),
    decreases k,
{
    if k>0 {
        let j=(k-1) as nat;let floor=65536nat/p.tickets().len();
        independent_blocks::<C,K,S>(target,p,f,s,q,j,i);
        word_prefix::<C,K,S>(target,p,f,s,q,j,65536,i);
        uniform_policy::rank_words(p.tickets(),i);
        assert(floor*k==floor*j+floor) by(nonlinear_arith) requires k==j+1;
        shifted(target_totals(target,p,f,j),target_block(target,p,f,j,65536),f(Seq::empty()));
    }
}

/// A positive proposed vote has a supporting rank; a missing vote has an
/// opposing rank. Source counts can otherwise have any shape, including zeroes.
proof fn witnesses(c:Seq<u32>,keep:spec_fn(nat)->bool,k:nat)
    requires k<=c.len(),calibrated::prefix(c,c.len())>0,
    ensures ({
        let v=calibrated::event(c,keep,k).1;let m=calibrated::prefix(c,k);
        &&& v<=m
        &&& v>0 ==> exists|i:nat| i<k && #[trigger] keep(i)
        &&& v<m ==> exists|i:nat| i<k && !(#[trigger] keep(i))
    }),
    decreases k,
{
    if k>0 {
        let j=(k-1) as nat;witnesses(c,keep,j);
        if keep(j) {assert(exists|i:nat| i<k && #[trigger] keep(i));}
        else {assert(exists|i:nat| i<k && !(#[trigger] keep(i)));}
    }
}

proof fn thresholds(a:nat,b:nat,m:nat,d:nat,hit:nat)
    requires a<=m,b<=d,hit<=d,a>0 ==> hit<=b,a<m ==> b+hit<=d,
    ensures a*d<=b*m+(d-hit)*m,b*m<=a*d+(d-hit)*m,
{
    if a>0 {
        assert(a*d<=b*m+(d-hit)*m) by(nonlinear_arith) requires a<=m,hit<=b,hit<=d;
    } else {assert(a*d<=b*m+(d-hit)*m) by(nonlinear_arith) requires a==0,hit<=d;}
    if a<m {
        assert(b*m<=a*d+(d-hit)*m) by(nonlinear_arith) requires b+hit<=d;
    } else {assert(b*m<=a*d+(d-hit)*m) by(nonlinear_arith) requires a==m,b<=d,hit<=d;}
}

/// Source rows are weighed by their genuine parked rank; each independent
/// comparison block enumerates all public words. The same test receives the
/// actual bytes, including an empty return. Full-run enrollment and coverage
/// of these two finite populations at this fixed cut are application premises.
pub proof fn returned_header<C:Primitives,H:real::Checkpoint,K:committed_application::Checkpoint,S>(
    source:Source<H>,target:Target<K,S>,p:&Policy,c:Seq<u32>,socket:usize,q:nat,f:Test,
)
    requires 0<q,0<calibrated::prefix(c,c.len()),0<c.len()<=145,
        c.len()==p.support().eligible(p.cap()),uniform_policy::ordered(p.tickets(),c.len()),
        reference::<C,H>(source,p,c,socket),uniform::<C,K,S>(target,p,q,socket),
    ensures ({
        let m=calibrated::prefix(c,c.len());let d=65536*q;
        let l=source_totals(source,p,c,f,c.len());let r=target_totals(target,p,f,q);
        let missing=maximum(l.absent*d,r.absent*m);
        let loss=(65536-65536nat/c.len())*q*m+missing;
        &&& l.returned<=m && l.absent<=m && r.returned<=d && r.absent<=d
        &&& l.returned*d<=r.returned*m+loss && r.returned*m<=l.returned*d+loss
        &&& c.len()<=93 ==> (
            l.returned*d<=r.returned*m+64832*q*m+missing &&
            r.returned*m<=l.returned*d+64832*q*m+missing)
    }),
{
    let n=c.len();let m=calibrated::prefix(c,n);let d=65536*q;let floor=65536nat/n;
    let keep=ranks(p,f);let l=source_totals(source,p,c,f,n);let r=target_totals(target,p,f,q);
    source_count::<C,H>(source,p,c,f,socket,n);
    witnesses(c,keep,n);
    independent_blocks::<C,K,S>(target,p,f,socket,q,q,0);
    if l.proposed>0 {
        let i=choose|i:nat| i<n && #[trigger] keep(i);
        independent_blocks::<C,K,S>(target,p,f,socket,q,q,i as usize);
    }
    if l.proposed<m {
        let i=choose|i:nat| i<n && !(#[trigger] keep(i));
        independent_blocks::<C,K,S>(target,p,f,socket,q,q,i as usize);
    }
    lemma_div_is_ordered_by_denominator(65536,1,n as int);
    scale(floor,65536,q);
    thresholds(l.proposed,r.proposed,m,d,floor*q);
    assert(d-floor*q==(65536-floor)*q) by(nonlinear_arith) requires floor<=65536,d==65536*q;
    scaled_shift(l,f(Seq::empty()),d);scaled_shift(r,f(Seq::empty()),m);
    if n<=93 {
        lemma_div_is_ordered_by_denominator(65536,n as int,93);
        assert(65536nat/93==704) by(compute);
        scale((65536-floor) as nat,64832,q);
        scale(((65536-floor)*q) as nat,64832*q,m);
    }
}

}
