//! Both public relay links, read by one history-dependent observer.
use vstd::prelude::*;
use crate::{blocks::Table, duplex as d, selected::Send, traffic as t};
use crate::{private_fixed_relay as io, relay_wire_release as r};
verus! {
pub type Frames=(d::Frame,d::Frame);
pub type Pair=(Table,Table);
pub type Law=t::Local<Pair>;
pub type Lane=(Option<Send>,d::Next);
pub type Policy=spec_fn(Seq<r::Fragment>)->Option<r::Link>;
pub type Judge=spec_fn(Seq<r::Fragment>)->bool;
pub struct Observer {pub policy:Policy,pub judge:Judge,pub fuel:nat}

pub open spec fn stream(link:r::Link,source:io::Endpoint,f:d::Frame)->Seq<r::Fragment> {
    match f {None=>seq![],Some(w)=>r::bytes(link,source,w,w.len())}
}
pub open spec fn events(link:r::Link,f:Frames)->Seq<r::Fragment> {
    stream(link,io::Endpoint::Caller,f.0)+stream(link,io::Endpoint::Guest,f.1)
}
pub open spec fn grants(p:Policy,h:Seq<r::Fragment>,o:Seq<r::Fragment>,i:Seq<r::Fragment>,n:nat)
    ->Seq<r::Link> decreases n {
    if n==0 {seq![]} else {match p(h) {
        Some(r::Link::Outer) if o.len()>0 => seq![r::Link::Outer]+
            grants(p,h.push(o[0]),o.skip(1),i,(n-1) as nat),
        Some(r::Link::Inner) if i.len()>0 => seq![r::Link::Inner]+
            grants(p,h.push(i[0]),o,i.skip(1),(n-1) as nat),
        _=>seq![],
    }}
}
pub proof fn supported(p:Policy,h:Seq<r::Fragment>,o:Seq<r::Fragment>,i:Seq<r::Fragment>,n:nat)
    ensures r::can_read(grants(p,h,o,i,n),o,i),grants(p,h,o,i,n).len()<=n,
    decreases n,
{
    if n>0 {
        match p(h) {
            Some(r::Link::Outer) if o.len()>0 =>{
                let tail=grants(p,h.push(o[0]),o.skip(1),i,(n-1) as nat);
                supported(p,h.push(o[0]),o.skip(1),i,(n-1) as nat);
                assert(grants(p,h,o,i,n).skip(1) =~= tail);
            },
            Some(r::Link::Inner) if i.len()>0 =>{
                let tail=grants(p,h.push(i[0]),o,i.skip(1),(n-1) as nat);
                supported(p,h.push(i[0]),o,i.skip(1),(n-1) as nat);
                assert(grants(p,h,o,i,n).skip(1) =~= tail);
            },
            _=>{},
        }
    }
}
pub open spec fn ballot(obs:Observer,a:Frames,b:Frames)->bool {
    let o=events(r::Link::Outer,a);let i=events(r::Link::Inner,b);
    (obs.judge)(r::merge(grants(obs.policy,seq![],o,i,obs.fuel),o,i))
}
// Physical byte successes up to an arbitrary partial read or write of one issued packet.
pub proof fn reached(link:r::Link,f:io::Flight,m:Send,arm:bool,table:Table,key:Seq<u8>)
    requires m.valid(),forall|c:u32| (#[trigger] table(0,c))@==crate::blocks::real_block(key,0,c),
        f.wire==confined_boundary::packet_game::packet_frame(crate::wire_source::seal(key,m.operand(arm))),
        io::frame(f.wire,f.source,f.read,f.sent),
    ensures (f.read+f.sent).map(|_:int,c:io::Call|r::fragment(link,c))==
        stream(link,f.source,d::frame(Some(m),arm,table)).take((f.read.len()+f.sent.len()) as int),
{
    d::issued_frame(m,arm,table,key);r::capture(link,f);
    let w=f.wire;let full=stream(link,f.source,Some(w));
    let actual=(f.read+f.sent).map(|_:int,c:io::Call|r::fragment(link,c));
    assert forall|j:int| 0<=j<actual.len() implies #[trigger] actual[j]==full[j] by {
        if j<f.read.len() {assert(j<w.len());} else {assert(f.sent.len()>0 && f.read.len()==w.len());}
    }
    assert(actual =~= full.take(actual.len() as int));
}
pub open spec fn frames(l:Lane,arm:bool,k:Pair)->Frames {
    let request=d::frame(l.0,arm,k.0);(request,d::frame((l.1)(request),arm,k.1))
}
pub open spec fn valid(l:Lane)->bool {d::valid(l.0) && forall|f:d::Frame|d::valid(#[trigger] (l.1)(f))}
pub open spec fn row(x:Table,b:d::Keys)->Law {
    b.map(|_:int,r:(Table,nat)|((x,r.0),r.1))
}
pub open spec fn product(a:d::Keys,b:d::Keys)->Law decreases a.len() {
    if a.len()==0 {seq![]} else {let (x,w)=a.last();
        product(a.drop_last(),b)+row(x,b).map(|_:int,r:(Pair,nat)|(r.0,w*r.1))}
}
proof fn plus<A>(a:t::Local<A>,b:t::Local<A>,v:spec_fn(A)->nat)
    ensures t::sum(a+b,v)==t::sum(a,v)+t::sum(b,v),decreases b.len(),
{
    if b.len()>0 {assert((a+b).drop_last() =~= a+b.drop_last());plus(a,b.drop_last(),v);}
    else {assert(a+b =~= a);}
}
proof fn row_sum(x:Table,w:nat,b:d::Keys,v:spec_fn(Pair)->nat)
    ensures t::sum(row(x,b).map(|_:int,r:(Pair,nat)|(r.0,w*r.1)),v)==w*t::sum(b,|y:Table|v((x,y))),
    decreases b.len(),
{
    let rows=row(x,b).map(|_:int,r:(Pair,nat)|(r.0,w*r.1));
    let z=|y:Table|v((x,y));
    if b.len()>0 {
        let p=b.drop_last();let y=b.last();
        assert(rows.drop_last() =~= row(x,p).map(|_:int,r:(Pair,nat)|(r.0,w*r.1)));
        row_sum(x,w,p,v);
        assert(rows.last()==((x,y.0),w*y.1));
        assert(t::sum(rows,v)==t::sum(rows.drop_last(),v)+(w*y.1)*v((x,y.0)));
        assert(t::sum(rows.drop_last(),v)==w*t::sum(p,z));
        assert(t::sum(b,z)==t::sum(p,z)+y.1*v((x,y.0)));
        assert(w*(t::sum(p,z)+y.1*v((x,y.0)))==w*t::sum(p,z)+(w*y.1)*v((x,y.0))) by(nonlinear_arith);
        assert(t::sum(rows,v)==w*t::sum(b,z));
    } else {
        assert(rows.len()==0 && t::sum(rows,v)==0 && t::sum(b,z)==0);
        assert(w*0nat==0) by(nonlinear_arith);
    }
}
pub proof fn product_sum(a:d::Keys,b:d::Keys,v:spec_fn(Pair)->nat)
    ensures t::sum(product(a,b),v)==t::sum(a,|x:Table|t::sum(b,|y:Table|v((x,y)))),
    decreases a.len(),
{
    if a.len()>0 {
        let p=a.drop_last();let (x,w)=a.last();
        plus(product(p,b),row(x,b).map(|_:int,r:(Pair,nat)|(r.0,w*r.1)),v);
        product_sum(p,b,v);row_sum(x,w,b,v);
    }
}
pub open spec fn lane_vote(obs:Observer,outer:bool,other:Frames)->d::Vote {
    |a:d::Frame,b:d::Frame|if outer {ballot(obs,(a,b),other)} else {ballot(obs,other,(a,b))}
}
pub open spec fn price(l:Lane,v:d::Vote,a:d::Keys,b:d::Keys)->nat {
    t::dist(d::real1(l.0,l.1,v,a,b,false,false),d::ref1(l.0,l.1,v,a,b,false,false))+
    t::dist(d::real1(l.0,l.1,v,a,b,true,false),d::ref1(l.0,l.1,v,a,b,true,false))+
    t::dist(d::real2(l.0,l.1,v,a,b,true,false),d::ref2(l.0,l.1,v,a,b,true,false))+
    t::dist(d::real2(l.0,l.1,v,a,b,true,true),d::ref2(l.0,l.1,v,a,b,true,true))
}
pub open spec fn weighted(l:Lane,v:d::Vote,a:d::Keys,b:d::Keys,arm:bool)->nat {
    let f=|k:Pair|{let s=frames(l,arm,k);t::vote(v(s.0,s.1))};
    t::units(d::horizon())*t::sum(product(a,b),f)
}
proof fn endpoint(l:Lane,v:d::Vote,a:d::Keys,b:d::Keys,arm:bool)
    ensures weighted(l,v,a,b,arm)==d::count(l.0,l.1,v,arm,arm,a,b),
{
    let f=|k:Pair|{let s=frames(l,arm,k);t::vote(v(s.0,s.1))};
    product_sum(a,b,f);
    let g=d::votes(l.0,l.1,v,arm,arm);
    let first=|x:Table|t::sum(b,|y:Table|f((x,y)));
    let second=|x:Table|t::sum(b,|y:Table|g(x,y));
    assert forall|x:Table| #[trigger] first(x)==second(x) by {
        assert((|y:Table|f((x,y))) =~= (|y:Table|g(x,y)));
    }
    assert((|x:Table|t::sum(b,|y:Table|f((x,y)))) =~= (|x:Table|t::sum(b,|y:Table|g(x,y))));
}
proof fn bounded_sum<A>(ks:t::Local<A>,a:spec_fn(A)->nat,b:spec_fn(A)->nat,c:spec_fn(A)->nat)
    requires forall|x:A| #[trigger] t::dist(a(x),b(x))<=c(x),
    ensures t::dist(t::sum(ks,a),t::sum(ks,b))<=t::sum(ks,c),
    decreases ks.len(),
{
    if ks.len()>0 {
        let p=ks.drop_last();let (x,w)=ks.last();bounded_sum(p,a,b,c);
        assert(t::dist(a(x),b(x))<=c(x));
        assert(w*a(x)<=w*b(x)+w*c(x) && w*b(x)<=w*a(x)+w*c(x)) by(nonlinear_arith)
            requires a(x)<=b(x)+c(x),b(x)<=a(x)+c(x);
    }
}
pub struct World {pub outer:Lane,pub inner:Lane,pub o0:d::Keys,pub o1:d::Keys,pub i0:d::Keys,pub i1:d::Keys}
pub open spec fn payoff(w:World,obs:Observer,a:bool,b:bool)->spec_fn(Pair,Pair)->nat {
    |k:Pair,j:Pair|t::vote(ballot(obs,frames(w.outer,a,k),frames(w.inner,b,j)))
}
pub open spec fn total(w:World,obs:Observer,a:bool,b:bool)->nat {
    let o=product(w.o0,w.o1);let i=product(w.i0,w.i1);
    let f=payoff(w,obs,a,b);
    t::units(d::horizon())*t::sum(o,|k:Pair|t::sum(i,|j:Pair|f(k,j)))
}
pub open spec fn residual(w:World,obs:Observer,outer:bool)->nat {
    if outer {
        t::sum(product(w.i0,w.i1),|j:Pair|price(w.outer,lane_vote(obs,true,frames(w.inner,false,j)),w.o0,w.o1))
    } else {
        t::sum(product(w.o0,w.o1),|k:Pair|price(w.inner,lane_vote(obs,false,frames(w.outer,true,k)),w.i0,w.i1))
    }
}
proof fn ordered(w:World,obs:Observer,a:bool,b:bool,outer:bool)
    ensures total(w,obs,a,b)==if outer {
        t::sum(product(w.i0,w.i1),|j:Pair|weighted(w.outer,lane_vote(obs,true,frames(w.inner,b,j)),w.o0,w.o1,a))
    } else {
        t::sum(product(w.o0,w.o1),|k:Pair|weighted(w.inner,lane_vote(obs,false,frames(w.outer,a,k)),w.i0,w.i1,b))
    },
{
    hide(ballot);hide(t::units);hide(product);hide(frames);
    let o=product(w.o0,w.o1);let i=product(w.i0,w.i1);
    let f=payoff(w,obs,a,b);
    let c=t::units(d::horizon());
    if outer {
        d::exchange(o,i,f);
        let z=|j:Pair|t::sum(o,|k:Pair|f(k,j));
        let u=|j:Pair|weighted(w.outer,lane_vote(obs,true,frames(w.inner,b,j)),w.o0,w.o1,a);
        assert forall|j:Pair| #[trigger] u(j)==c*z(j) by {
            let v=lane_vote(obs,true,frames(w.inner,b,j));
            assert((|k:Pair|{let s=frames(w.outer,a,k);t::vote(v(s.0,s.1))}) =~= (|k:Pair|f(k,j)));
        }
        assert(u =~= (|j:Pair|c*z(j)));
        d::scale(i,z,c);
        assert(t::sum(i,u)==c*t::sum(i,z));
        assert(t::sum(i,z)==t::sum(o,|k:Pair|t::sum(i,|j:Pair|f(k,j))));
        assert(t::sum(i,u)==total(w,obs,a,b));
    } else {
        let z=|k:Pair|t::sum(i,|j:Pair|f(k,j));
        let u=|k:Pair|weighted(w.inner,lane_vote(obs,false,frames(w.outer,a,k)),w.i0,w.i1,b);
        assert forall|k:Pair| #[trigger] u(k)==c*z(k) by {
            let v=lane_vote(obs,false,frames(w.outer,a,k));
            assert((|j:Pair|{let s=frames(w.inner,b,j);t::vote(v(s.0,s.1))}) =~= (|j:Pair|f(k,j)));
        }
        assert(u =~= (|k:Pair|c*z(k)));
        d::scale(o,z,c);
        assert(t::sum(o,u)==c*t::sum(o,z));
        assert(t::sum(o,u)==total(w,obs,a,b));
    }
}
proof fn one_lane(l:Lane,v:d::Vote,a:d::Keys,b:d::Keys)
    requires valid(l),
    ensures t::dist(weighted(l,v,a,b,false),weighted(l,v,a,b,true))<=price(l,v,a,b),
{
    hide(weighted);hide(d::count);hide(d::real1);hide(d::real2);hide(d::ref1);hide(d::ref2);
    endpoint(l,v,a,b,false);endpoint(l,v,a,b,true);
    d::duplex(l.0,l.1,v,a,b);
}
pub proof fn four(w:World,obs:Observer)
    requires valid(w.outer),valid(w.inner),
    ensures t::dist(total(w,obs,false,false),total(w,obs,true,true))<=residual(w,obs,true)+residual(w,obs,false),
{
    hide(weighted);hide(frames);hide(product);hide(t::sum);hide(price);hide(lane_vote);hide(total);
    ordered(w,obs,false,false,true);ordered(w,obs,true,false,true);
    ordered(w,obs,true,false,false);ordered(w,obs,true,true,false);
    let o=product(w.o0,w.o1);let i=product(w.i0,w.i1);
    let ov=|j:Pair|lane_vote(obs,true,frames(w.inner,false,j));
    let iv=|k:Pair|lane_vote(obs,false,frames(w.outer,true,k));
    let f=|j:Pair|weighted(w.outer,ov(j),w.o0,w.o1,false);
    let g=|j:Pair|weighted(w.outer,ov(j),w.o0,w.o1,true);
    let h=|j:Pair|price(w.outer,ov(j),w.o0,w.o1);
    assert forall|j:Pair| #[trigger] t::dist(f(j),g(j))<=h(j) by {
        one_lane(w.outer,ov(j),w.o0,w.o1);
    }
    bounded_sum(i,f,g,h);
    let x=|k:Pair|weighted(w.inner,iv(k),w.i0,w.i1,false);
    let y=|k:Pair|weighted(w.inner,iv(k),w.i0,w.i1,true);
    let z=|k:Pair|price(w.inner,iv(k),w.i0,w.i1);
    assert forall|k:Pair| #[trigger] t::dist(x(k),y(k))<=z(k) by {
        one_lane(w.inner,iv(k),w.i0,w.i1);
    }
    bounded_sum(o,x,y,z);
    assert(f =~= (|j:Pair|weighted(w.outer,lane_vote(obs,true,frames(w.inner,false,j)),w.o0,w.o1,false)));
    assert(g =~= (|j:Pair|weighted(w.outer,lane_vote(obs,true,frames(w.inner,false,j)),w.o0,w.o1,true)));
    assert(h =~= (|j:Pair|price(w.outer,lane_vote(obs,true,frames(w.inner,false,j)),w.o0,w.o1)));
    assert(x =~= (|k:Pair|weighted(w.inner,lane_vote(obs,false,frames(w.outer,true,k)),w.i0,w.i1,false)));
    assert(y =~= (|k:Pair|weighted(w.inner,lane_vote(obs,false,frames(w.outer,true,k)),w.i0,w.i1,true)));
    assert(z =~= (|k:Pair|price(w.inner,lane_vote(obs,false,frames(w.outer,true,k)),w.i0,w.i1)));
    assert(t::sum(i,f)==total(w,obs,false,false) && t::sum(i,g)==total(w,obs,true,false));
    assert(t::sum(o,x)==total(w,obs,true,false) && t::sum(o,y)==total(w,obs,true,true));
    assert(t::sum(i,h)==residual(w,obs,true) && t::sum(o,z)==residual(w,obs,false));
}
}
#[path="transfer.rs"]
pub mod transfer;
#[path="capture.rs"]
pub mod capture;
#[path="split.rs"]
pub mod split;
#[path="receipt.rs"]
pub mod receipt;
#[path="nested.rs"]
pub mod nested;
