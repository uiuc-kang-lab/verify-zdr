//! Compose the second flight, final split, and two adaptively selected application frames.
use vstd::prelude::*;
use crate::{finite as f,noise,split_law as s,second_mix as m,reduction as hk,
    comparison as c,traffic_keys as k,traffic as t,duplex as d};
verus! {
pub type Resume=spec_fn(hk::Bytes)->d::Context;
pub struct Flight {pub public:hk::Bytes,pub prior:hk::Bytes,pub input:hk::Bytes,pub resume:Resume}
pub open spec fn valid(z:Flight)->bool {z.input.len()==32 && forall|p:hk::Bytes|d::legal(#[trigger] (z.resume)(p))}
pub open spec fn context<P:noise::Primitives>(z:Flight,flight_key:hk::Bytes)->d::Context {
    (z.resume)(m::flight::<P>(z.public,z.prior,(Seq::empty(),flight_key)))
}
pub open spec fn observe<P:noise::Primitives>(z:Flight,b:bool)->s::Vote {
    |keys:hk::Pair| k::trial(context::<P>(z,keys.1),b,s::derive(m::mac::<P>(),keys.0))
}
pub open spec fn endpoint<P:noise::Primitives>(z:Flight,b:bool)->nat {
    m::real(m::mac::<P>(),z.input,observe::<P>(z,b))
}
pub open spec fn real_scale()->nat {let w=s::width();c::real_scale()*(w*w*w)}
pub open spec fn cost<P:noise::Primitives>(z:Flight)->nat {
    let w=s::width();let mac=m::mac::<P>();
    c::real_scale()*(m::cost(mac,z.input,observe::<P>(z,false))+m::cost(mac,z.input,observe::<P>(z,true)))+
        (w*w)*f::sum(w,|j:nat|c::cost(mac,context::<P>(z,s::word(j))))
}
proof fn add(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    ensures f::sum(n,|i:nat|a(i)+b(i))==f::sum(n,a)+f::sum(n,b),decreases n,
{if n>0 {add((n-1) as nat,a,b);}}
proof fn transpose(rows:nat,cols:nat,g:spec_fn(nat,nat)->nat)
    ensures f::sum(rows,|i:nat|f::sum(cols,|j:nat|g(i,j)))==f::sum(cols,|j:nat|f::sum(rows,|i:nat|g(i,j))),
    decreases rows,
{
    if rows==0 {
        assert((|j:nat|f::sum(rows,|i:nat|g(i,j))) =~= (|_:nat|0nat)) by {reveal_with_fuel(f::sum,2);}
        s::constant(cols,0);
    }
    else {
        let r=(rows-1) as nat;
        transpose(r,cols,g);
        let a=|j:nat|f::sum(r,|i:nat|g(i,j));let b=|j:nat|g(r,j);
        add(cols,a,b);
        let row=|i:nat|f::sum(cols,|j:nat|g(i,j));
        assert(f::sum(rows,row)==f::sum(r,row)+row(r));
        assert(row(r)==f::sum(cols,b));
        assert(f::sum(r,row)==f::sum(cols,a));
        assert((|j:nat|f::sum(rows,|i:nat|g(i,j))) =~= (|j:nat|a(j)+b(j))) by {
            assert forall|j:nat|f::sum(rows,|i:nat|g(i,j))==#[trigger] a(j)+b(j) by {reveal_with_fuel(f::sum,2);}
        }
    }
}
proof fn grouped<P:noise::Primitives>(z:Flight,bit:bool)
    ensures s::product(observe::<P>(z,bit))==f::sum(s::width(),|j:nat|c::real(m::mac::<P>(),context::<P>(z,s::word(j)),bit)),
{
    hide(f::sum);hide(s::width);hide(k::trial);
    let n=s::width();let v=observe::<P>(z,bit);let mac=m::mac::<P>();
    let g=|i:nat,j:nat|s::detect(v,(s::word(i),s::word(j)));
    transpose(n,n,g);
    let a=|j:nat|f::sum(n,|i:nat|g(i,j));
    let b=|j:nat|c::real(mac,context::<P>(z,s::word(j)),bit);
    assert forall|j:nat|j<n implies #[trigger] a(j)==b(j) by {
        let ctx=context::<P>(z,s::word(j));
        let l=|i:nat|g(i,j);let r=|i:nat|s::detect(c::test(ctx,bit),s::derive(mac,s::word(i)));
        assert forall|i:nat|i<n implies #[trigger] l(i)==r(i) by {}
        s::ext(n,l,r);
    }
    s::ext(n,a,b);
    let g0=|i:nat|f::sum(n,|j:nat|g(i,j));
    let p0=|i:nat|f::sum(n,|j:nat|s::detect(v,(s::word(i),s::word(j))));
    assert(g0 =~= p0) by {
        assert forall|i:nat|g0(i)==#[trigger] p0(i) by {
            assert((|j:nat|g(i,j)) =~= (|j:nat|s::detect(v,(s::word(i),s::word(j)))));
        }
    }
    assert(s::product(v)==f::sum(n,p0));
    assert(f::sum(n,g0)==f::sum(n,a));
}
pub proof fn scaled(a:nat,b:nat,k:nat)
    ensures t::dist(k*a,k*b)==k*t::dist(a,b),
{
    if a<=b {assert(k*a<=k*b && k*b-k*a==k*(b-a)) by(nonlinear_arith) requires a<=b;}
    else {assert(k*b<=k*a && k*a-k*b==k*(a-b)) by(nonlinear_arith) requires b<=a;}
}
pub proof fn collect(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat,cost:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat|i<n ==> t::dist(k*a(i),k*b(i))<=#[trigger] cost(i),
    ensures t::dist(k*f::sum(n,a),k*f::sum(n,b))<=f::sum(n,cost),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;collect(j,a,b,cost,k);
        assert(t::dist(k*a(j),k*b(j))<=cost(j));
        assert(k*f::sum(n,a)==k*f::sum(j,a)+k*a(j)) by(nonlinear_arith) requires f::sum(n,a)==f::sum(j,a)+a(j);
        assert(k*f::sum(n,b)==k*f::sum(j,b)+k*b(j)) by(nonlinear_arith) requires f::sum(n,b)==f::sum(j,b)+b(j);
    }
}
pub proof fn comparison<P:noise::Primitives>(z:Flight)
    requires valid(z),
    ensures t::dist(real_scale()*endpoint::<P>(z,false),real_scale()*endpoint::<P>(z,true))<=cost::<P>(z),
{
    hide(f::sum);hide(s::width);hide(m::cost);hide(s::product);hide(m::real);hide(c::real_scale);hide(c::cost);hide(c::real);
    let w=s::width();let k=c::real_scale();let mac=m::mac::<P>();
    let raw=|b:bool|endpoint::<P>(z,b);let prod=|b:bool|s::product(observe::<P>(z,b));
    let price=|b:bool|m::cost(mac,z.input,observe::<P>(z,b));
    assert forall|b:bool| t::dist(real_scale()*raw(b),(w*w)*(k*prod(b)))<=k*#[trigger] price(b) by {
        m::bound(mac,z.input,observe::<P>(z,b));let a=(w*w*w)*raw(b);let v=(w*w)*prod(b);
        assert(t::dist(a,v)<=price(b)); scaled(a,v,k);
        assert(k*t::dist(a,v)<=k*price(b)) by(nonlinear_arith) requires t::dist(a,v)<=price(b);
        assert(k*a==real_scale()*raw(b) && k*v==(w*w)*(k*prod(b))) by(nonlinear_arith)
            requires a==(w*w*w)*raw(b), v==(w*w)*prod(b),real_scale()==k*(w*w*w);
    }
    let ctx=|j:nat|context::<P>(z,s::word(j));
    let a=|j:nat|c::real(mac,ctx(j),false);let b=|j:nat|c::real(mac,ctx(j),true);let charges=|j:nat|c::cost(mac,ctx(j));
    assert forall|j:nat|j<w implies t::dist(k*a(j),k*b(j))<=#[trigger] charges(j) by {c::row(mac,ctx(j));}
    collect(w,a,b,charges,k);grouped::<P>(z,false);grouped::<P>(z,true);
    assert(a =~= (|j:nat|c::real(m::mac::<P>(),context::<P>(z,s::word(j)),false)));
    assert(b =~= (|j:nat|c::real(m::mac::<P>(),context::<P>(z,s::word(j)),true)));
    assert(prod(false)==f::sum(w,a) && prod(true)==f::sum(w,b));
    assert(charges =~= (|j:nat|c::cost(mac,context::<P>(z,s::word(j)))));
    let x=k*prod(false);let y=k*prod(true);
    assert(t::dist(x,y)<=f::sum(w,charges));scaled(x,y,w*w);
    assert((w*w)*t::dist(x,y)<=(w*w)*f::sum(w,charges)) by(nonlinear_arith) requires t::dist(x,y)<=f::sum(w,charges);
    assert(t::dist(real_scale()*raw(false),(w*w)*x)<=k*price(false));
    assert(t::dist(real_scale()*raw(true),(w*w)*y)<=k*price(true));
    assert(k*(price(false)+price(true))==k*price(false)+k*price(true)) by(nonlinear_arith);
}
}
