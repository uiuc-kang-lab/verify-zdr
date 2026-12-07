// Lazy sampling from any finite partial table. The old key can have a history.
use vstd::prelude::*;
use crate::{permutation::{Perm,valid,switched,switch,compose,composed,id},support::b};
verus! {
pub struct Partial {pub input:Perm,pub output:Perm,pub h:nat}
pub open spec fn good(s:Partial)->bool {valid(s.input) && valid(s.output) && s.h<=b()}
pub open spec fn d(s:Partial)->nat {(b()-s.h) as nat}
pub open spec fn known(s:Partial,x:nat)->bool {(s.input.inv)(x)<s.h}
pub open spec fn used(s:Partial,y:nat)->bool {(s.output.inv)(y)<s.h}
pub open spec fn read(s:Partial,x:nat)->nat {(s.output.f)((s.input.inv)(x))}
pub open spec fn index(s:Partial,y:nat)->nat {((s.output.inv)(y)-s.h) as nat}
pub open spec fn answer(s:Partial,x:nat,i:nat)->nat {
    if known(s,x) {read(s,x)} else {(s.output.f)(s.h+i)}
}
pub open spec fn advance(s:Partial,x:nat,i:nat)->Partial {
    if known(s,x){s} else {Partial{input:switch(s.input,s.h,(s.input.inv)(x)),
        output:switch(s.output,s.h,s.h+i),h:s.h+1}}
}
pub open spec fn extends(s:Partial,f:Perm)->bool {
    valid(f) && forall|k:nat| k<s.h ==> #[trigger] (f.f)((s.input.f)(k))==(s.output.f)(k)
}
pub open spec fn fixes(s:Partial,p:Perm)->bool {
    valid(p) && forall|k:nat| k<s.h ==> #[trigger] (p.f)(k)==k
}
pub open spec fn reverse(p:Perm)->Perm {Perm{f:p.inv,inv:p.f}}
pub open spec fn fill(s:Partial,t:Perm)->Perm {compose(s.output,compose(t,reverse(s.input)))}
pub open spec fn residual(s:Partial,f:Perm)->Perm {compose(reverse(s.output),compose(f,s.input))}
pub proof fn filled(s:Partial,t:Perm)
    requires good(s),fixes(s,t),
    ensures extends(s,fill(s,t))
{
    assert(valid(reverse(s.input)));composed(t,reverse(s.input));composed(s.output,compose(t,reverse(s.input)));
}
pub proof fn completions(s:Partial,t:Perm,f:Perm)
    requires good(s),fixes(s,t),extends(s,f),
    ensures extends(s,fill(s,t)),fixes(s,residual(s,f)),
        forall|k:nat| k<b() ==> #[trigger] (fill(s,residual(s,f)).f)(k)==(f.f)(k),
        forall|k:nat| k<b() ==> #[trigger] (residual(s,fill(s,t)).f)(k)==(t.f)(k)
{
    let i=s.input;let o=s.output;
    assert(valid(reverse(i)) && valid(reverse(o)));
    composed(t,reverse(i));composed(o,compose(t,reverse(i)));
    composed(f,i);composed(reverse(o),compose(f,i));
}
pub proof fn exposure(s:Partial,x:nat,i:nat)
    requires good(s),x<b(),i<d(s),
    ensures good(advance(s,x,i)),answer(s,x,i)<b(),known(advance(s,x,i),x),
        read(advance(s,x,i),x)==answer(s,x,i),
        forall|k:nat| k<s.h ==> #[trigger] (advance(s,x,i).input.f)(k)==(s.input.f)(k)
                            && (advance(s,x,i).output.f)(k)==(s.output.f)(k)
{
    if !known(s,x) {switched(s.input,s.h,(s.input.inv)(x));switched(s.output,s.h,s.h+i);}
}
pub proof fn old_query(s:Partial,x:nat,f:Perm)
    requires good(s),x<b(),extends(s,f),known(s,x),
    ensures (f.f)(x)==read(s,x)
{let k=(s.input.inv)(x);assert((s.input.f)(k)==x);assert((f.f)((s.input.f)(k))==(s.output.f)(k));}
// This is the partition of all full completions on a previously unseen input.
// Every resulting subview has the same h+1, hence the same residual set.
pub proof fn new_query(s:Partial,x:nat,f:Perm,i:nat)
    requires good(s),x<b(),extends(s,f),!known(s,x),i<d(s),
    ensures !used(s,(f.f)(x)),index(s,(f.f)(x))<d(s),
        extends(advance(s,x,i),f) <==> index(s,(f.f)(x))==i
{
    let y=(f.f)(x);let k=(s.output.inv)(y);
    if k<s.h {assert((f.f)((s.input.f)(k))==(s.output.f)(k));assert((f.inv)(y)==x);
        assert((f.inv)((f.f)((s.input.f)(k)))==(s.input.f)(k));}
    let a=advance(s,x,i);exposure(s,x,i);
    if i==index(s,y) {
        assert forall|j:nat| j<a.h implies #[trigger] (f.f)((a.input.f)(j))==(a.output.f)(j) by {
            if j<s.h {assert((f.f)((s.input.f)(j))==(s.output.f)(j));}
        }
    }
    if extends(a,f) {old_query(a,x,f);}
}
pub proof fn ticket(s:Partial,x:nat,y:nat,i:nat)
    requires good(s),x<b(),y<b(),!known(s,x),i<d(s),
    ensures answer(s,x,i)==y <==> !used(s,y) && i==index(s,y),
            !used(s,y) ==> index(s,y)<d(s)
{
    assert((s.output.inv)((s.output.f)(s.h+i))==s.h+i);
}
pub struct Chain {pub y:nat,pub z:nat,pub w:nat,pub table:Partial}
pub open spec fn second_index(s:Partial,x:nat,i:nat,j:nat)->nat {if known(s,x){i}else{j}}
pub open spec fn chain(s:Partial,x:nat,i:nat,j:nat,k:nat)->Chain {
    let y=answer(s,x,i);let a=advance(s,x,i);let m=second_index(s,x,i,j);
    let z=answer(a,y,m);let c=advance(a,y,m);
    let u=if c.h==s.h {i} else if c.h==s.h+1 {j} else {k};
    Chain{y,z,w:answer(c,z,u),table:advance(c,z,u)}
}
pub proof fn preserve(s:Partial,x:nat,i:nat,f:Perm)
    requires good(s),x<b(),i<d(s),extends(advance(s,x,i),f),
    ensures extends(s,f),(f.f)(x)==answer(s,x,i)
{
    exposure(s,x,i);let a=advance(s,x,i);old_query(a,x,f);
    assert forall|j:nat| j<s.h implies #[trigger] (f.f)((s.input.f)(j))==(s.output.f)(j) by {
        assert((a.input.f)(j)==(s.input.f)(j));assert((f.f)((a.input.f)(j))==(a.output.f)(j));
    }
}
pub proof fn real_chain(s:Partial,x:nat,i:nat,j:nat,k:nat,f:Perm)
    requires good(s),x<b(),3<=d(s),i<d(s),j<d(s)-1,k<d(s)-2,
    ensures good(chain(s,x,i,j,k).table),
        ({let c=chain(s,x,i,j,k); c.y<b() && c.z<b() && c.w<b() &&
          (extends(c.table,f) ==> extends(s,f) && (f.f)(x)==c.y && (f.f)(c.y)==c.z && (f.f)(c.z)==c.w)})
{
    exposure(s,x,i);let a=advance(s,x,i);let y=answer(s,x,i);let m=second_index(s,x,i,j);
    exposure(a,y,m);let c=advance(a,y,m);let z=answer(a,y,m);
    let u=if c.h==s.h {i} else if c.h==s.h+1 {j} else {k};
    exposure(c,z,u);
    if extends(advance(c,z,u),f) {preserve(c,z,u,f);preserve(a,y,m,f);preserve(s,x,i,f);}
}
} // verus!
