// A single bijective parametrization of full tables, including repeated chain inputs.
// The first unused slot provides a dummy query only after all three answers are known.
use vstd::prelude::*;
use crate::{expose::*,permutation::{self,Perm},support::b};
verus! {
pub open spec fn next(s:Partial,x:nat)->nat {
    if !known(s,x) {x} else {let y=read(s,x);
        if !known(s,y) {y} else {let z=read(s,y);if !known(s,z) {z}else{(s.input.f)(s.h)}}}
}
pub open spec fn step(s:Partial,x:nat,i:nat)->Partial {advance(s,next(s,x),i)}
pub open spec fn remaining(s:Partial,x:nat,f:Perm)->nat {index(s,(f.f)(next(s,x)))}
pub struct Tickets {pub i:nat,pub j:nat,pub r:nat}
pub open spec fn padded(s:Partial,x:nat,t:Tickets)->Partial {step(step(step(s,x,t.i),x,t.j),x,t.r)}
pub open spec fn indices(s:Partial,x:nat,f:Perm)->Tickets {
    let i=remaining(s,x,f);let a=step(s,x,i);
    let j=remaining(a,x,f);let c=step(a,x,j);Tickets{i,j,r:remaining(c,x,f)}
}
pub proof fn fresh_input(s:Partial,x:nat)
    requires good(s),x<b(),d(s)>0,
    ensures next(s,x)<b(),!known(s,next(s,x))
{
    if known(s,x) {let y=read(s,x);assert((s.input.inv)(x)<b());assert(y<b());
        if known(s,y) {let z=read(s,y);assert((s.input.inv)(y)<b());assert(z<b());
            if known(s,z) {assert((s.input.inv)((s.input.f)(s.h))==s.h);}}}
}
pub proof fn classify(s:Partial,x:nat,i:nat,f:Perm)
    requires good(s),x<b(),i<d(s),
    ensures good(step(s,x,i)),step(s,x,i).h==s.h+1,
        extends(step(s,x,i),f) ==> extends(s,f),
        extends(s,f) ==> remaining(s,x,f)<d(s) && (extends(step(s,x,i),f) <==> remaining(s,x,f)==i)
{
    fresh_input(s,x);exposure(s,next(s,x),i);
    if extends(step(s,x,i),f) {preserve(s,next(s,x),i,f);}
    if extends(s,f) {new_query(s,next(s,x),f,i);}
}
pub proof fn choose_cell(s:Partial,x:nat,f:Perm)
    requires good(s),x<b(),extends(s,f),d(s)>0,
    ensures remaining(s,x,f)<d(s),good(step(s,x,remaining(s,x,f))),
            step(s,x,remaining(s,x,f)).h==s.h+1,extends(step(s,x,remaining(s,x,f)),f)
{
    classify(s,x,0,f);classify(s,x,remaining(s,x,f),f);
}
// A full table belongs to exactly one equal-size prefix class. The residual
// permutation fixes the same first h+3 slots in every class.
pub proof fn partition(s:Partial,x:nat,t:Tickets,f:Perm)
    requires good(s),x<b(),d(s)>=3,t.i<d(s),t.j<d(s)-1,t.r<d(s)-2,
    ensures good(padded(s,x,t)),padded(s,x,t).h==s.h+3,
        extends(padded(s,x,t),f) <==> extends(s,f) && indices(s,x,f)==t
{
    let a=step(s,x,t.i);let c=step(a,x,t.j);
    classify(s,x,t.i,f);classify(a,x,t.j,f);classify(c,x,t.r,f);
}
pub proof fn representation(s:Partial,x:nat,f:Perm)
    requires good(s),x<b(),d(s)>=3,extends(s,f),
    ensures ({let t=indices(s,x,f);let end=padded(s,x,t);
        t.i<d(s) && t.j<d(s)-1 && t.r<d(s)-2 && end.h==s.h+3 && fixes(end,residual(end,f)) &&
        forall|k:nat| k<b() ==> #[trigger] (fill(end,residual(end,f)).f)(k)==(f.f)(k)})
{
    choose_cell(s,x,f);let a=step(s,x,remaining(s,x,f));choose_cell(a,x,f);
    let c=step(a,x,remaining(a,x,f));choose_cell(c,x,f);
    let t=indices(s,x,f);partition(s,x,t,f);let end=padded(s,x,t);
    let p=permutation::id();assert(fixes(end,p));completions(end,p,f);
}
pub proof fn unpack(s:Partial,x:nat,t:Tickets,p:Perm)
    requires good(s),x<b(),d(s)>=3,t.i<d(s),t.j<d(s)-1,t.r<d(s)-2,
        permutation::valid(p),forall|k:nat| k<s.h+3 ==> #[trigger] (p.f)(k)==k,
    ensures ({let end=padded(s,x,t);let f=fill(end,p);extends(s,f) && indices(s,x,f)==t &&
        forall|k:nat| k<b() ==> #[trigger] (residual(end,f).f)(k)==(p.f)(k)})
{
    partition(s,x,t,permutation::id());let end=padded(s,x,t);filled(end,p);let f=fill(end,p);
    partition(s,x,t,f);completions(end,p,f);
}
// Filling the dummy cells never changes the answers observed by the native chain.
pub proof fn matches(s:Partial,x:nat,t:Tickets,f:Perm)
    requires good(s),x<b(),d(s)>=3,t.i<d(s),t.j<d(s)-1,t.r<d(s)-2,extends(padded(s,x,t),f),
    ensures extends(chain(s,x,t.i,t.j,t.r).table,f)
{
    let a=step(s,x,t.i);let c=step(a,x,t.j);let end=step(c,x,t.r);
    classify(s,x,t.i,f);classify(a,x,t.j,f);classify(c,x,t.r,f);
    let y=answer(s,x,t.i);let u=advance(s,x,t.i);exposure(s,x,t.i);
    let j=second_index(s,x,t.i,t.j);let z=answer(u,y,j);let v=advance(u,y,j);exposure(u,y,j);
    if known(s,x) {
        if known(s,y) {
            if !known(s,z) {assert(next(s,x)==z);}
        } else {
            assert(next(s,x)==y && v==a);old_query(s,x,f);old_query(a,x,f);old_query(a,y,f);
            assert(known(a,x) && read(a,x)==y && read(a,y)==z);
            if !known(a,z) {assert(next(a,x)==z);}
        }
    } else {
        assert(next(s,x)==x && u==a && known(a,x) && read(a,x)==y);
        if known(a,y) {
            if !known(a,z) {assert(next(a,x)==z);}
        } else {
            assert(next(a,x)==y && v==c);old_query(a,x,f);old_query(c,x,f);old_query(c,y,f);
            assert(known(c,x) && read(c,x)==y && read(c,y)==z);
            if !known(c,z) {assert(next(c,x)==z);}
        }
    }
}
} // verus!
