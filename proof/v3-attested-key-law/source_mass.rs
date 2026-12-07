//! Price arbitrary physical entropy, refusal and side-information laws by common row masses.
use vstd::prelude::*;
use crate::{finite as f,split_law as s,key_law as law,key_law::tickets as bank,traffic as t,
    noise,probability::Population,shared_issuer as j};
verus! {
pub type Table=spec_fn(nat,nat)->nat;
pub open spec fn total(a:Population,b:Population,x:Table)->nat {
    f::sum(bank::size(a),|i:nat|f::sum(bank::size(b),|k:nat|x(i,k)))
}
pub open spec fn accepted(a:Population,b:Population,x:Table,v:Table)->nat {
    total(a,b,|i:nat,k:nat|x(i,k)*v(i,k))
}
pub open spec fn mass(a:Population,b:Population)->Table {
    |i:nat,k:nat|bank::weight(a,i)*bank::weight(b,k)
}
pub proof fn le(n:nat,x:spec_fn(nat)->nat,y:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] x(i)<=y(i),
    ensures f::sum(n,x)<=f::sum(n,y),decreases n,
{if n>0 {le((n-1) as nat,x,y);}}
proof fn rows(a:Population,b:Population,x:Table,v:Table)
    ensures accepted(a,b,x,v)==f::sum(bank::size(a),|i:nat|f::sum(bank::size(b),|k:nat|x(i,k)*v(i,k))),
{
    let h=|i:nat,k:nat|x(i,k)*v(i,k);
    let left=|i:nat|f::sum(bank::size(b),|k:nat|h(i,k));let right=|i:nat|f::sum(bank::size(b),|k:nat|x(i,k)*v(i,k));
    assert forall|i:nat| #[trigger] left(i)==right(i) by {
        assert((|k:nat|h(i,k)) =~= (|k:nat|x(i,k)*v(i,k)));
    }
    assert((|i:nat|f::sum(bank::size(b),|k:nat|h(i,k))) =~= (|i:nat|f::sum(bank::size(b),|k:nat|x(i,k)*v(i,k))));
}
proof fn sandwich(a:Population,b:Population,cl:Table,m:Table,v:Table)
    requires forall|i:nat,k:nat|i<bank::size(a) && k<bank::size(b) ==> #[trigger] cl(i,k)<=m(i,k) && v(i,k)<=1,
    ensures accepted(a,b,cl,v)<=accepted(a,b,m,v),
        accepted(a,b,m,v)+total(a,b,cl)<=accepted(a,b,cl,v)+total(a,b,m),
{
    hide(f::sum);hide(bank::size);
    let n=bank::size(a);let l=bank::size(b);
    let cv=|i:nat|f::sum(l,|k:nat|cl(i,k)*v(i,k));let mv=|i:nat|f::sum(l,|k:nat|m(i,k)*v(i,k));
    let cc=|i:nat|f::sum(l,|k:nat|cl(i,k));let mm=|i:nat|f::sum(l,|k:nat|m(i,k));
    assert forall|i:nat|i<n implies #[trigger] cv(i)<=mv(i) && mv(i)+cc(i)<=cv(i)+mm(i) by {
        let x=|k:nat|cl(i,k)*v(i,k);let y=|k:nat|m(i,k)*v(i,k);
        let u=|k:nat|cl(i,k);let w=|k:nat|m(i,k);
        assert forall|k:nat|k<l implies #[trigger] x(k)<=y(k) && y(k)+u(k)<=x(k)+w(k) by {
            assert(cl(i,k)<=m(i,k) && v(i,k)<=1);
            if v(i,k)==0 {} else {assert(v(i,k)==1);}
        }
        le(l,x,y);le(l,|k:nat|y(k)+u(k),|k:nat|x(k)+w(k));
        jadd(l,y,u);jadd(l,x,w);
    }
    le(n,cv,mv);le(n,|i:nat|mv(i)+cc(i),|i:nat|cv(i)+mm(i));
    jadd(n,mv,cc);jadd(n,cv,mm);rows(a,b,cl,v);rows(a,b,m,v);
}
pub proof fn jadd(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    ensures f::sum(n,|i:nat|a(i)+b(i))==f::sum(n,a)+f::sum(n,b),decreases n,
{if n>0 {jadd((n-1) as nat,a,b);}}
pub proof fn normalized(a:Population,b:Population,v:Table)
    ensures accepted(a,b,mass(a,b),v)==j::double(a,b,v),
{
    hide(bank::size);hide(bank::weight);hide(f::sum);
    let n=bank::size(a);let l=bank::size(b);
    let x=|i:nat|f::sum(l,|k:nat|mass(a,b)(i,k)*v(i,k));
    let y=|i:nat|bank::weight(a,i)*bank::sum(b,|k:nat|v(i,k));
    assert forall|i:nat|i<n implies #[trigger] x(i)==y(i) by {
        let vk=|k:nat|bank::weight(b,k)*v(i,k);let w=bank::weight(a,i);
        let mk=|k:nat|mass(a,b)(i,k)*v(i,k);
        assert forall|k:nat| #[trigger] mk(k)==w*vk(k) by {
            assert((w*bank::weight(b,k))*v(i,k)==w*(bank::weight(b,k)*v(i,k))) by(nonlinear_arith);
        }
        assert(mk =~= (|k:nat|w*vk(k)));
        assert(bank::sum(b,|k:nat|v(i,k))==f::sum(l,vk)) by {
            assert((|k:nat|bank::weight(b,k)*(|kk:nat|v(i,kk))(k)) =~= vk);
        }
        s::scale(l,w,vk);
    }
    s::ext(n,x,y);rows(a,b,mass(a,b),v);
    assert((|i:nat|bank::weight(a,i)*(|ii:nat|bank::sum(b,|k:nat|v(ii,k)))(i)) =~= y);
}
pub open spec fn copies(base:Table,q:nat)->Table {|i:nat,k:nat|q*base(i,k)}
pub proof fn expand(a:Population,b:Population,base:Table,v:Table,q:nat)
    ensures accepted(a,b,copies(base,q),v)==q*accepted(a,b,base,v),
{
    hide(f::sum);hide(bank::size);
    let n=bank::size(a);let m=bank::size(b);let hh=copies(base,q);
    let l=|i:nat|f::sum(m,|k:nat|hh(i,k)*v(i,k));let r=|i:nat|f::sum(m,|k:nat|base(i,k)*v(i,k));
    assert forall|i:nat|i<n implies #[trigger] l(i)==q*r(i) by {
        let w=|k:nat|base(i,k)*v(i,k);
        assert forall|k:nat| #[trigger] hh(i,k)*v(i,k)==q*w(k) by {
            assert((q*base(i,k))*v(i,k)==q*(base(i,k)*v(i,k))) by(nonlinear_arith);
        }
        assert((|k:nat|hh(i,k)*v(i,k)) =~= (|k:nat|q*w(k)));
        s::scale(m,q,w);
    }
    s::ext(n,l,|i:nat|q*r(i));s::scale(n,q,r);rows(a,b,hh,v);rows(a,b,base,v);
}
/// known counts cover source executions with the indicated *whole* stopped continuation.
/// Other executions may vote either way; no conditioning on entropy success.
pub proof fn source<P:noise::Primitives,S,Q>(a:Population,b:Population,p:j::Pair<S,Q>,v:j::Judge<S>,
    known:Table,other:nat,q:nat)
    requires j::admitted::<P,S,Q>(a,b,p),
        forall|i:nat,k:nat|i<bank::size(a) && k<bank::size(b) ==> #[trigger] known(i,k)<=copies(mass(a,b),q)(i,k),
        total(a,b,known)+other<=total(a,b,copies(mass(a,b),q)),
    ensures ({
        let d=law::ideal_scale();let m=total(a,b,copies(mass(a,b),q));let c=total(a,b,known);
        let real_score=j::score::<P,S,Q>(a,b,p,v,true,true);
        let observed=accepted(a,b,known,real_score)+other;
        &&& t::dist(d*observed,q*(d*j::total::<P,S,Q>(a,b,p,v,false,false)))
            <=d*((m-c) as nat)+q*j::fee::<P,S,Q>(a,b,p,v)
    }),
{
    hide(j::fee);hide(j::total);hide(law::ideal_scale);
    let votes=j::score::<P,S,Q>(a,b,p,v,true,true);
    let m=copies(mass(a,b),q);
    assert forall|i:nat,k:nat|i<bank::size(a) && k<bank::size(b) implies #[trigger] known(i,k)<=m(i,k) && votes(i,k)<=1 by {}
    sandwich(a,b,known,m,votes);normalized(a,b,votes);expand(a,b,mass(a,b),votes,q);
    let physical=accepted(a,b,known,votes)+other;let reference=accepted(a,b,m,votes);
    let delta=(total(a,b,m)-total(a,b,known)) as nat;let d=law::ideal_scale();
    assert(t::dist(physical,reference)<=delta);
    crate::continuation::scaled(physical,reference,d);
    assert(d*t::dist(physical,reference)<=d*delta) by(nonlinear_arith) requires t::dist(physical,reference)<=delta;
    j::sequential::<P,S,Q>(a,b,p,v);
    let real_score=j::total::<P,S,Q>(a,b,p,v,true,true);let sim=j::total::<P,S,Q>(a,b,p,v,false,false);
    let fee=j::fee::<P,S,Q>(a,b,p,v);
    assert(reference==q*real_score) by {reveal(j::total);}
    assert(d*reference==q*(d*real_score)) by(nonlinear_arith) requires reference==q*real_score;
    crate::continuation::scaled(d*real_score,d*sim,q);
    assert(q*t::dist(d*real_score,d*sim)<=q*fee) by(nonlinear_arith) requires t::dist(d*real_score,d*sim)<=fee;
}
}
