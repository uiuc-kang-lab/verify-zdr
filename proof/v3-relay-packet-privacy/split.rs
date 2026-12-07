//! Start each link with one independent chaining key and perform the actual Noise split.
use super::*;
use crate::{comparison as c,finite as f,reduction as hk,split_law as s,traffic_keys as k};
verus! {
pub struct ChannelPair {pub outer:Lane,pub inner:Lane,pub mac:hk::Hmac}
pub open spec fn pair(w:ChannelPair,i:nat)->k::Pair {s::derive(w.mac,s::word(i))}
pub open spec fn sealed(l:Lane,bit:bool,p:k::Pair)->Frames {
    let first=k::wire(l.0,bit,p.0);(first,k::wire((l.1)(first),bit,p.1))
}
pub open spec fn view(w:ChannelPair,obs:Observer,outer:bool,index:nat)->d::Context {
    if outer {(w.outer.0,w.outer.1,lane_vote(obs,true,sealed(w.inner,false,pair(w,index))))}
    else {(w.inner.0,w.inner.1,lane_vote(obs,false,sealed(w.outer,true,pair(w,index))))}
}
pub open spec fn sample(w:ChannelPair,obs:Observer,a:bool,b:bool)->spec_fn(nat,nat)->nat {
    |i:nat,j:nat|t::vote(ballot(obs,sealed(w.outer,a,pair(w,i)),sealed(w.inner,b,pair(w,j))))
}
pub open spec fn actual(w:ChannelPair,obs:Observer,a:bool,b:bool)->nat {
    let n=s::width();let v=sample(w,obs,a,b);
    c::real_scale()*f::sum(n,|i:nat|f::sum(n,|j:nat|v(i,j)))
}
pub open spec fn cost(w:ChannelPair,obs:Observer,outer:bool)->nat {
    f::sum(s::width(),|i:nat|c::cost(w.mac,view(w,obs,outer,i)))
}
proof fn add(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    ensures f::sum(n,|i:nat|a(i)+b(i))==f::sum(n,a)+f::sum(n,b),decreases n,
{if n>0 {add((n-1) as nat,a,b);}}
pub proof fn transpose(n:nat,m:nat,v:spec_fn(nat,nat)->nat)
    ensures f::sum(n,|i:nat|f::sum(m,|j:nat|v(i,j)))==f::sum(m,|j:nat|f::sum(n,|i:nat|v(i,j))),
    decreases n,
{
    if n>0 {
        let p=(n-1) as nat;transpose(p,m,v);
        let a=|j:nat|f::sum(p,|i:nat|v(i,j));let b=|j:nat|v(p,j);
        add(m,a,b);
        assert((|j:nat|f::sum(n,|i:nat|v(i,j))) =~= (|j:nat|a(j)+b(j)));
    } else {
        s::constant(m,0);
        assert((|j:nat|f::sum(n,|i:nat|v(i,j))) =~= (|_:nat|0nat));
    }
}
pub(super) proof fn bounded(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat,z:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] t::dist(a(i),b(i))<=z(i),
    ensures t::dist(f::sum(n,a),f::sum(n,b))<=f::sum(n,z),decreases n,
{if n>0 {let p=(n-1) as nat;bounded(p,a,b,z);assert(t::dist(a(p),b(p))<=z(p));}}
pub open spec fn arm(w:ChannelPair,obs:Observer,outer:bool,bit:bool)->spec_fn(nat)->nat {
    |i:nat| c::real_scale()*c::real(w.mac,view(w,obs,outer,i),bit)
}
proof fn ordered(w:ChannelPair,obs:Observer,outer:bool,bit:bool)
    ensures f::sum(s::width(),arm(w,obs,outer,bit))==if outer{actual(w,obs,bit,false)}else{actual(w,obs,true,bit)},
{
    hide(s::width);hide(pair);hide(s::derive);hide(k::wire);hide(c::real_scale);hide(ballot);
    let n=s::width();let weight=c::real_scale();
    let v=if outer{sample(w,obs,bit,false)}else{sample(w,obs,true,bit)};
    let x=|i:nat|c::real(w.mac,view(w,obs,outer,i),bit);
    let y=|i:nat|if outer{f::sum(n,|j:nat|v(j,i))}else{f::sum(n,|j:nat|v(i,j))};
    assert forall|i:nat|i<n implies #[trigger] x(i)==y(i) by {
        let ctx=view(w,obs,outer,i);
        let run=|j:nat|s::detect(c::test(ctx,bit),s::derive(w.mac,s::word(j)));
        let direct=|j:nat|if outer{v(j,i)}else{v(i,j)};
        assert forall|j:nat| j<n implies #[trigger] run(j)==direct(j) by {
            reveal(pair);
        }
        s::ext(n,run,direct);
        if outer {assert(direct =~= (|j:nat|v(j,i)));}else{assert(direct =~= (|j:nat|v(i,j)));}
    }
    s::ext(n,x,y);s::scale(n,weight,x);
    assert(arm(w,obs,outer,bit) =~= (|i:nat|weight*x(i)));
    if outer {
        assert(y =~= (|j:nat|f::sum(n,|i:nat|v(i,j))));
        transpose(n,n,v);
    } else {assert(y =~= (|i:nat|f::sum(n,|j:nat|v(i,j))));}
}
proof fn replace(w:ChannelPair,obs:Observer,outer:bool)
    requires valid(w.outer),valid(w.inner),
    ensures ({
        let n=s::width();
        &&& t::dist(f::sum(n,arm(w,obs,outer,false)),f::sum(n,arm(w,obs,outer,true)))<=cost(w,obs,outer)
    }),
{
    hide(c::real_scale);hide(c::real);hide(c::cost);hide(s::width);hide(lane_vote);hide(sealed);
    let a=arm(w,obs,outer,false);let b=arm(w,obs,outer,true);let z=|i:nat|c::cost(w.mac,view(w,obs,outer,i));
    assert forall|i:nat|i<s::width() implies #[trigger] t::dist(a(i),b(i))<=z(i) by {
        let ctx=view(w,obs,outer,i);
        if outer {} else {}
        c::row(w.mac,ctx);
    }
    bounded(s::width(),a,b,z);
}
pub proof fn two_sessions(w:ChannelPair,obs:Observer)
    requires valid(w.outer),valid(w.inner),
    ensures t::dist(actual(w,obs,false,false),actual(w,obs,true,true))<=cost(w,obs,true)+cost(w,obs,false),
{
    hide(actual);hide(arm);hide(cost);hide(f::sum);hide(s::width);
    replace(w,obs,true);replace(w,obs,false);
    ordered(w,obs,true,false);ordered(w,obs,true,true);
    ordered(w,obs,false,false);ordered(w,obs,false,true);
}

pub open spec fn mass(v:spec_fn(nat,nat)->nat)->nat {
    let n=s::width();c::real_scale()*f::sum(n,|i:nat|f::sum(n,|j:nat|v(i,j)))
}
pub proof fn mass_bound(a:spec_fn(nat,nat)->nat,b:spec_fn(nat,nat)->nat,z:spec_fn(nat,nat)->nat)
    requires forall|i:nat,j:nat|i<s::width() && j<s::width() ==> #[trigger] t::dist(a(i,j),b(i,j))<=z(i,j),
    ensures t::dist(mass(a),mass(b))<=mass(z),
{
    hide(s::width);hide(c::real_scale);hide(f::sum);
    let n=s::width();let w=c::real_scale();
    let x=|i:nat|f::sum(n,|j:nat|a(i,j));let y=|i:nat|f::sum(n,|j:nat|b(i,j));
    let u=|i:nat|f::sum(n,|j:nat|z(i,j));
    assert forall|i:nat|i<n implies #[trigger] t::dist(x(i),y(i))<=u(i) by {
        bounded(n,|j:nat|a(i,j),|j:nat|b(i,j),|j:nat|z(i,j));
    }
    bounded(n,x,y,u);
    transfer::scale_dist(f::sum(n,x),f::sum(n,y),w);
    assert(w*t::dist(f::sum(n,x),f::sum(n,y))<=w*f::sum(n,u)) by(nonlinear_arith)
        requires t::dist(f::sum(n,x),f::sum(n,y))<=f::sum(n,u);
}
pub type Physical<A>=spec_fn(nat,nat)->transfer::View<A>;
pub open spec fn accepted<A>(e:transfer::Experiment<A>,p:Physical<A>)->nat {
    mass(|i:nat,j:nat|t::vote((e.test)(p(i,j))))
}
pub open spec fn lost<A>(w:ChannelPair,e:transfer::Experiment<A>,p:Physical<A>,arm:bool)->nat {
    mass(|i:nat,j:nat|t::vote(transfer::mismatch(p(i,j),transfer::model(e,
        sealed(w.outer,arm,pair(w,i)),sealed(w.inner,arm,pair(w,j)))).is_some()))
}
proof fn exterior<A>(w:ChannelPair,e:transfer::Experiment<A>,p:Physical<A>,arm:bool)
    ensures t::dist(accepted(e,p),actual(w,transfer::observer(e),arm,arm))<=lost(w,e,p,arm),
{
    hide(sealed);hide(pair);hide(ballot);hide(transfer::model);hide(transfer::mismatch);hide(transfer::observer);
    let a=|i:nat,j:nat|t::vote((e.test)(p(i,j)));let b=sample(w,transfer::observer(e),arm,arm);
    let z=|i:nat,j:nat|t::vote(transfer::mismatch(p(i,j),transfer::model(e,
        sealed(w.outer,arm,pair(w,i)),sealed(w.inner,arm,pair(w,j)))).is_some());
    assert forall|i:nat,j:nat|i<s::width() && j<s::width() implies #[trigger] t::dist(a(i,j),b(i,j))<=z(i,j) by {
        transfer::view_vote(e,p(i,j),sealed(w.outer,arm,pair(w,i)),sealed(w.inner,arm,pair(w,j)));
    }
    mass_bound(a,b,z);
}
pub proof fn count_free<A>(w:ChannelPair,e:transfer::Experiment<A>,left:Physical<A>,right:Physical<A>,
    real_vote:nat,ideal_vote:nat)
    requires valid(w.outer),valid(w.inner),
    ensures t::dist(real_vote,ideal_vote)<=t::dist(real_vote,accepted(e,left))+lost(w,e,left,false)+
        cost(w,transfer::observer(e),true)+cost(w,transfer::observer(e),false)+
        lost(w,e,right,true)+t::dist(accepted(e,right),ideal_vote),
{
    hide(actual);hide(accepted);hide(lost);hide(cost);
    exterior(w,e,left,false);exterior(w,e,right,true);two_sessions(w,transfer::observer(e));
}

pub open spec fn denominator()->nat {c::real_scale()*s::width()*s::width()}
pub proof fn population()
    ensures mass(|_:nat,_:nat|1nat)==denominator(),
{
    hide(c::real_scale);hide(s::width);
    let n=s::width();let k=c::real_scale();s::constant(n,1);s::constant(n,n);
    let v=|_:nat,_:nat|1nat;
    let inner=|i:nat|f::sum(n,|j:nat|v(i,j));
    assert forall|i:nat| #[trigger] inner(i)==n by {assert((|j:nat|v(i,j)) =~= (|_:nat|1nat));}
    assert(inner =~= (|_:nat|n));
    assert(mass(v)==k*f::sum(n,inner));
    assert(f::sum(n,inner)==n*n);
    assert(k*(n*n)==k*n*n) by(nonlinear_arith);
}
pub proof fn normalized<A>(w:ChannelPair,e:transfer::Experiment<A>,left:Physical<A>,right:Physical<A>,
    a:nat,m:nat,b:nat,n:nat)
    requires valid(w.outer),valid(w.inner),a<=m,b<=n,m>0,n>0,
    ensures ({
        let d=denominator();let l=accepted(e,left);let r=accepted(e,right);
        let inside=lost(w,e,left,false)+cost(w,transfer::observer(e),true)+
            cost(w,transfer::observer(e),false)+lost(w,e,right,true);
        &&& d*t::dist(a*n,b*m)<=n*t::dist(d*a,m*l)+m*n*inside+m*t::dist(n*r,d*b)
    }),
{
    hide(denominator);hide(accepted);hide(lost);hide(cost);
    let d=denominator();let l=accepted(e,left);let r=accepted(e,right);
    let inside=lost(w,e,left,false)+cost(w,transfer::observer(e),true)+
        cost(w,transfer::observer(e),false)+lost(w,e,right,true);
    count_free(w,e,left,right,l,r);
    assert(t::dist(l,r)<=inside);
    transfer::common_scale(a,m,b,n,d,l,r,inside);
}
}
