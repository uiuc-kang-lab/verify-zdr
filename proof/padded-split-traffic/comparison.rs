//! Common-denominator composition of the actual HKDF pair and two numerical seals.
use vstd::prelude::*;
use crate::{duplex as d,traffic_keys as k,split_law as s,reduction,traffic as t};
verus! {
pub open spec fn test(x:d::Context,bit:bool)->s::Vote {|p:k::Pair|k::trial(x,bit,p)}
pub open spec fn real(mac:reduction::Hmac,x:d::Context,bit:bool)->nat {
    s::real(mac,test(x,bit))
}
pub open spec fn split_cost(mac:reduction::Hmac,x:d::Context,bit:bool)->nat {
    s::extract_gap(mac,test(x,bit))+s::expand_gap(mac,test(x,bit))
}
pub open spec fn traffic_cost(x:d::Context)->nat {
    let keys=k::keys(s::width());let (m,n,v)=x;
    t::dist(d::real1(m,n,v,keys,keys,false,false),d::ref1(m,n,v,keys,keys,false,false))+
    t::dist(d::real1(m,n,v,keys,keys,true,false),d::ref1(m,n,v,keys,keys,true,false))+
    t::dist(d::real2(m,n,v,keys,keys,true,false),d::ref2(m,n,v,keys,keys,true,false))+
    t::dist(d::real2(m,n,v,keys,keys,true,true),d::ref2(m,n,v,keys,keys,true,true))
}
proof fn scale(a:nat,b:nat,c:nat)
    ensures t::dist(c*a,c*b)==c*t::dist(a,b),
{
    if a<=b {assert(c*a<=c*b && c*b-c*a==c*(b-a)) by(nonlinear_arith) requires a<=b;}
    else {assert(c*b<=c*a && c*a-c*b==c*(a-b)) by(nonlinear_arith) requires b<=a;}
}
pub open spec fn real_scale()->nat {
    let w=s::width();t::units(d::horizon())*(w*w*w)
}
pub open spec fn cost(mac:reduction::Hmac,x:d::Context)->nat {
    let w=s::width();let h=t::units(d::horizon());
    h*(split_cost(mac,x,false)+split_cost(mac,x,true))+(w*w)*traffic_cost(x)
}
proof fn same_product(x:d::Context,bit:bool)
    ensures k::product(x,bit,s::width())==s::product(test(x,bit)),
{
    hide(crate::finite::sum);hide(s::width);hide(k::trial);
    let n=s::width();let v=test(x,bit);
    let left=|i:nat|crate::finite::sum(n,|j:nat|t::vote(k::trial(x,bit,(crate::finite::bytes(i,32),crate::finite::bytes(j,32)))));
    let right=|i:nat|crate::finite::sum(n,|j:nat|s::detect(v,(s::word(i),s::word(j))));
    assert forall|i:nat|i<n implies #[trigger] left(i)==right(i) by {
        let a=|j:nat|t::vote(k::trial(x,bit,(crate::finite::bytes(i,32),crate::finite::bytes(j,32))));
        let b=|j:nat|s::detect(v,(s::word(i),s::word(j)));
        assert forall|j:nat|j<n implies #[trigger] a(j)==b(j) by {}
        s::ext(n,a,b);
    }
    s::ext(n,left,right);
}
pub proof fn row(mac:reduction::Hmac,x:d::Context)
    requires d::legal(x),
    ensures t::dist(real_scale()*real(mac,x,false),real_scale()*real(mac,x,true))<=cost(mac,x),
{
    hide(t::units);hide(s::width);hide(t::sum);hide(d::count);hide(d::real1);hide(d::real2);
    hide(d::ref1);hide(d::ref2);hide(s::real);hide(s::extract_gap);hide(s::expand_gap);
    let w=s::width();let h=t::units(d::horizon());
    let ks=k::keys(w);
    let arms=|bit:bool|real(mac,x,bit);
    let prod=|bit:bool|s::product(test(x,bit));
    let end=|bit:bool|d::count(x.0,x.1,x.2,bit,bit,ks,ks);
    assert forall|bit:bool| t::dist(real_scale()*arms(bit),(w*w)*end(bit))<=h*split_cost(mac,x,bit) by {
        k::ideal_count(x,bit,w);
        same_product(x,bit);
        assert(k::product(x,bit,w)==prod(bit));
        s::bound(mac,test(x,bit));
        let a=(w*w*w)*arms(bit);let b=(w*w)*prod(bit);
        assert(t::dist(a,b)<=split_cost(mac,x,bit));
        scale(a,b,h);
        assert(h*a==real_scale()*arms(bit) && h*b==(w*w)*end(bit)) by(nonlinear_arith)
            requires end(bit)==h*prod(bit),a==(w*w*w)*arms(bit),b==(w*w)*prod(bit),real_scale()==h*(w*w*w);
        assert(h*t::dist(a,b)<=h*split_cost(mac,x,bit)) by(nonlinear_arith)
            requires t::dist(a,b)<=split_cost(mac,x,bit);
    }
    d::duplex(x.0,x.1,x.2,ks,ks);
    scale(end(false),end(true),w*w);
    assert((w*w)*t::dist(end(false),end(true))<=(w*w)*traffic_cost(x)) by(nonlinear_arith)
        requires t::dist(end(false),end(true))<=traffic_cost(x);
    assert(h*(split_cost(mac,x,false)+split_cost(mac,x,true))==
        h*split_cost(mac,x,false)+h*split_cost(mac,x,true)) by(nonlinear_arith);
}
pub proof fn workload(mac:reduction::Hmac,d:t::Local<d::Context>)
    requires forall|i:int|0<=i<d.len() ==> d::legal(#[trigger] d[i].0),
    ensures t::dist(t::sum(d,|x:d::Context|real_scale()*real(mac,x,false)),
                    t::sum(d,|x:d::Context|real_scale()*real(mac,x,true)))<=
                t::sum(d,|x:d::Context|cost(mac,x)),
    decreases d.len(),
{
    hide(real);hide(real_scale);hide(cost);
    if d.len()>0 {
        let p=d.drop_last();
        assert forall|i:int|0<=i<p.len() implies d::legal(#[trigger] p[i].0) by {assert(p[i]==d[i]);}
        workload(mac,p);assert(d.last()==d[d.len()-1]);let x=d.last().0;let w=d.last().1;
        row(mac,x);
        let l=real_scale()*real(mac,x,false);let r=real_scale()*real(mac,x,true);
        scale(l,r,w);
        assert(w*t::dist(l,r)<=w*cost(mac,x)) by(nonlinear_arith) requires t::dist(l,r)<=cost(mac,x);
    }
}
}
