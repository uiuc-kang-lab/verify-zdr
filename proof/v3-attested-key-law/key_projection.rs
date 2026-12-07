//! Marginalize the two independent CK coordinates without conditioning on successful starts.
use vstd::prelude::*;
use crate::{finite as f,key_law::tickets as b,probability::Population,split_law as s,shared_issuer as joint};
verus! {
pub open spec fn copies(p:Population)->nat {
    let w=s::width();f::sum(p.contexts,|i:nat|(p.weight)(i))*(p.samples*p.samples)*w*w
}
pub open spec fn id(p:Population,r:nat)->nat {b::unpack(p,r).3}
pub proof fn one(p:Population,v:spec_fn(nat)->nat)
    requires p.samples>0,
    ensures b::sum(p,|r:nat|v(id(p,r)))==copies(p)*f::sum(s::width(),v),
{
    hide(f::sum);hide(s::width);hide(b::size);
    let w=s::width();let n=p.samples*p.samples;let total=f::sum(w,v);
    let h=|z:b::Address|(p.weight)(z.0)*v(z.3);b::expand(p,h);
    assert((|r:nat|b::weight(p,r)*(|j:nat|v(id(p,j)))(r)) =~= (|r:nat|h(b::unpack(p,r))));
    let row=|i:nat|f::sum(n,|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|z:nat|h((i,u,a,k,z))))));
    let coeff=n*w*w*total;let weights=|i:nat|(p.weight)(i);
    assert forall|i:nat|i<p.contexts implies #[trigger] row(i)==coeff*weights(i) by {
        let wi=weights(i);let collapsed=|u:nat,a:nat|f::sum(w,|k:nat|f::sum(w,|z:nat|h((i,u,a,k,z))));
        assert forall|u:nat,a:nat| #[trigger] collapsed(u,a)==w*wi*total by {
            let last=|k:nat|f::sum(w,|z:nat|h((i,u,a,k,z)));let scale=w*wi;
            assert forall|k:nat|k<w implies #[trigger] last(k)==scale*v(k) by {
                assert((|z:nat|h((i,u,a,k,z))) =~= (|_:nat|wi*v(k)));
                s::constant(w,wi*v(k));assert(w*(wi*v(k))==scale*v(k)) by(nonlinear_arith) requires scale==w*wi;
            }
            s::ext(w,last,|k:nat|scale*v(k));s::scale(w,scale,v);
        }
        let head=|u:nat|f::sum(w,|a:nat|collapsed(u,a));
        assert forall|u:nat| #[trigger] head(u)==w*(w*wi*total) by {
            assert((|a:nat|collapsed(u,a)) =~= (|_:nat|w*wi*total));s::constant(w,w*wi*total);
        }
        assert(head =~= (|_:nat|w*(w*wi*total)));s::constant(n,w*(w*wi*total));
        assert(row(i)==f::sum(n,head)) by {
            let before=|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|z:nat|h((i,u,a,k,z)))));
            assert forall|u:nat| #[trigger] before(u)==head(u) by {
                assert((|a:nat|f::sum(w,|k:nat|f::sum(w,|z:nat|h((i,u,a,k,z))))) =~= (|a:nat|collapsed(u,a)));
            }
            assert(before =~= head);
        }
        assert(n*(w*(w*wi*total))==coeff*wi) by(nonlinear_arith) requires coeff==n*w*w*total;
    }
    s::ext(p.contexts,row,|i:nat|coeff*weights(i));s::scale(p.contexts,coeff,weights);
    assert(b::integrate(p,h)==f::sum(p.contexts,row));
    assert(coeff*f::sum(p.contexts,weights)==copies(p)*total) by(nonlinear_arith)
        requires copies(p)==f::sum(p.contexts,weights)*n*w*w,coeff==n*w*w*total;
}
pub open spec fn generic(v:spec_fn(nat,nat)->nat)->nat {
    let w=s::width();f::sum(w,|i:nat|f::sum(w,|j:nat|v(i,j)))
}
pub proof fn two(a:Population,b:Population,v:spec_fn(nat,nat)->nat)
    requires a.samples>0,b.samples>0,
    ensures joint::double(a,b,|i:nat,j:nat|v(id(a,i),id(b,j)))==copies(a)*copies(b)*generic(v),
{
    hide(copies);hide(b::size);hide(s::width);hide(f::sum);
    let w=s::width();let ca=copies(a);let cb=copies(b);
    let grid=|i:nat|f::sum(w,|j:nat|v(i,j));let scaled=|i:nat|cb*grid(i);
    let h=|i:nat,j:nat|v(id(a,i),id(b,j));
    let inside=|i:nat|b::sum(b,|j:nat|h(i,j));
    assert forall|i:nat| #[trigger] inside(i)==scaled(id(a,i)) by {
        let row=|k:nat|v(id(a,i),k);one(b,row);
        assert((|j:nat|h(i,j)) =~= (|j:nat|row(id(b,j))));
    }
    assert(inside =~= (|i:nat|scaled(id(a,i))));one(a,scaled);
    s::scale(w,cb,grid);assert(scaled =~= (|i:nat|cb*grid(i)));
    assert(ca*(cb*generic(v))==ca*cb*generic(v)) by(nonlinear_arith);
}
}
