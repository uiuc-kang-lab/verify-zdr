//! Resume the outer response using the completed inner exchange and retained key.
use super::*;
use crate::{comparison as c,finite as f,reduction as hk,split_law as s,traffic_keys as k};
verus! {
pub struct Program {
    pub request:Option<Send>,
    pub delegate:spec_fn(d::Frame)->Lane,
    pub finish:spec_fn(d::Frame,Frames)->Option<Send>,
    pub mac:hk::Hmac,
}
pub open spec fn legal(p:Program)->bool {
    &&& d::valid(p.request)
    &&& forall|q:d::Frame| valid(#[trigger] (p.delegate)(q))
    &&& forall|q:d::Frame,i:Frames|d::valid(#[trigger] (p.finish)(q,i))
}
pub open spec fn key(p:Program,i:nat)->k::Pair {s::derive(p.mac,s::word(i))}
pub open spec fn packets(p:Program,a:bool,b:bool,outer:k::Pair,inner:k::Pair)->(Frames,Frames) {
    let q=k::wire(p.request,a,outer.0);
    let service=split::sealed((p.delegate)(q),b,inner);
    let done=k::wire((p.finish)(q,service),a,outer.1);
    ((q,done),service)
}
pub open spec fn sample(p:Program,o:Observer,a:bool,b:bool)->spec_fn(nat,nat)->nat {
    |i:nat,j:nat|{let (x,y)=packets(p,a,b,key(p,i),key(p,j));t::vote(ballot(o,x,y))}
}
pub open spec fn issued(p:Program,a:bool,b:bool,outer:k::Pair,inner:k::Pair)->(Option<Send>,Option<Send>,Option<Send>,Option<Send>) {
    let q=k::wire(p.request,a,outer.0);let lane=(p.delegate)(q);
    let service=split::sealed(lane,b,inner);
    (p.request,lane.0,(lane.1)(service.0),(p.finish)(q,service))
}
pub open spec fn good_flights(f:io::Flight,g:io::Flight,frames:Frames)->bool {
    &&& frames==(Some(f.wire),Some(g.wire))
    &&& f.source==io::Endpoint::Caller && g.source==io::Endpoint::Guest
    &&& io::frame(f.wire,f.source,f.read,f.sent) && io::frame(g.wire,g.source,g.read,g.sent)
    &&& g.read.len()>0 ==> f.sent.len()==f.wire.len()
}
proof fn native(link:r::Link,req:Send,rsp:Send,bit:bool,k:k::Pair,q:io::Flight,r:io::Flight)
    requires req.valid(),rsp.valid(),good_flights(q,r,(k::wire(Some(req),bit,k.0),k::wire(Some(rsp),bit,k.1))),
    ensures ({
        let actual=capture::calls(link,q)+capture::calls(link,r);
        let all=events(link,(Some(q.wire),Some(r.wire)));
        &&& actual.len()<=all.len() && actual==all.take(actual.len() as int)
    }),
{
    let tables=(k::table(k.0),k::table(k.1));
    k::numerical(k.0);k::numerical(k.1);
    k::issued(Some(req),k.0,bit);k::issued(Some(rsp),k.1,bit);
    capture::lane_prefix(link,q,r,req,rsp,bit,tables,k.0,k.1);
}
pub proof fn capture_joint(p:Program,obs:Observer,a:bool,b:bool,ko:k::Pair,ki:k::Pair,
    oq:io::Flight,os:io::Flight,iq:io::Flight,is_:io::Flight,cut:nat)
    requires legal(p),({
        let ms=issued(p,a,b,ko,ki);let (x,y)=packets(p,a,b,ko,ki);
        let o=capture::calls(r::Link::Outer,oq)+capture::calls(r::Link::Outer,os);
        let i=capture::calls(r::Link::Inner,iq)+capture::calls(r::Link::Inner,is_);
        let g=grants(obs.policy,seq![],events(r::Link::Outer,x),events(r::Link::Inner,y),obs.fuel);
        &&& ms.0.is_some() && ms.1.is_some() && ms.2.is_some() && ms.3.is_some()
        &&& good_flights(oq,os,x) && good_flights(iq,is_,y)
        &&& cut<=g.len() && r::can_read(g.take(cut as int),o,i)
    }),
    ensures ({
        let (x,y)=packets(p,a,b,ko,ki);let a=events(r::Link::Outer,x);let b=events(r::Link::Inner,y);
        let o=capture::calls(r::Link::Outer,oq)+capture::calls(r::Link::Outer,os);
        let i=capture::calls(r::Link::Inner,iq)+capture::calls(r::Link::Inner,is_);
        let g=grants(obs.policy,seq![],a,b,obs.fuel);
        &&& r::merge(g.take(cut as int),o,i)==r::merge(g,a,b).take(cut as int)
    }),
{
    let ms=issued(p,a,b,ko,ki);let (x,y)=packets(p,a,b,ko,ki);
    assert(valid((p.delegate)(x.0)));let inner=(p.delegate)(x.0);
    assert(d::valid((inner.1)(y.0)));assert(d::valid((p.finish)(x.0,y)));
    native(r::Link::Outer,ms.0.unwrap(),ms.3.unwrap(),a,ko,oq,os);
    native(r::Link::Inner,ms.1.unwrap(),ms.2.unwrap(),b,ki,iq,is_);
    let o=capture::calls(r::Link::Outer,oq)+capture::calls(r::Link::Outer,os);
    let i=capture::calls(r::Link::Inner,iq)+capture::calls(r::Link::Inner,is_);
    capture::reached_joint(obs,x,y,o,i,cut);
}
// Each fixed peer is private tester work. Neither continuation receives the
// challenge key, the challenge operand bit, or an unissued outer response.
pub open spec fn context(p:Program,o:Observer,outer:bool,other:k::Pair)->d::Context {
    if outer {
        let service=|q:d::Frame|split::sealed((p.delegate)(q),false,other);
        (p.request,|q:d::Frame|(p.finish)(q,service(q)),
            |q:d::Frame,done:d::Frame|ballot(o,(q,done),service(q)))
    } else {
        let q=k::wire(p.request,true,other.0);let lane=(p.delegate)(q);
        (lane.0,lane.1,|req:d::Frame,resp:d::Frame| {
            let service=(req,resp);
            let done=k::wire((p.finish)(q,service),true,other.1);
            ballot(o,(q,done),service)
        })
    }
}
pub proof fn exact(p:Program,o:Observer,outer:bool,bit:bool,i:nat,j:nat)
    requires legal(p),
    ensures ({
        let ctx=context(p,o,outer,key(p,if outer{j}else{i}));
        &&& d::legal(ctx)
        &&& t::vote(k::trial(ctx,bit,key(p,if outer{i}else{j})))==
            if outer{sample(p,o,bit,false)(i,j)}else{sample(p,o,true,bit)(i,j)}
    }),
{
    hide(ballot);hide(k::wire);hide(key);
    if outer {
        let fixed=key(p,j);let ctx=context(p,o,true,fixed);
        assert forall|q:d::Frame|d::valid(#[trigger] (ctx.1)(q)) by {
            let service=split::sealed((p.delegate)(q),false,fixed);
            assert(d::valid((p.finish)(q,service)));
        }
    } else {
        let q=k::wire(p.request,true,key(p,i).0);assert(valid((p.delegate)(q)));
    }
}
pub open spec fn total(p:Program,o:Observer,a:bool,b:bool)->nat {split::mass(sample(p,o,a,b))}
pub open spec fn price(p:Program,o:Observer,outer:bool)->nat {
    f::sum(s::width(),|i:nat|c::cost(p.mac,context(p,o,outer,key(p,i))))
}
pub open spec fn arm(p:Program,o:Observer,outer:bool,bit:bool)->spec_fn(nat)->nat {
    |i:nat|c::real_scale()*c::real(p.mac,context(p,o,outer,key(p,i)),bit)
}
proof fn ordered(p:Program,o:Observer,outer:bool,bit:bool)
    requires legal(p),
    ensures f::sum(s::width(),arm(p,o,outer,bit))==if outer{total(p,o,bit,false)}else{total(p,o,true,bit)},
{
    hide(sample);hide(context);hide(s::width);hide(k::trial);hide(c::real_scale);hide(packets);hide(s::derive);
    let n=s::width();let w=c::real_scale();
    let v=if outer{sample(p,o,bit,false)}else{sample(p,o,true,bit)};
    let x=|i:nat|c::real(p.mac,context(p,o,outer,key(p,i)),bit);
    let y=|i:nat|if outer{f::sum(n,|j:nat|v(j,i))}else{f::sum(n,|j:nat|v(i,j))};
    assert forall|i:nat|i<n implies #[trigger] x(i)==y(i) by {
        let ctx=context(p,o,outer,key(p,i));let run=|j:nat|s::detect(c::test(ctx,bit),key(p,j));
        let direct=|j:nat|if outer{v(j,i)}else{v(i,j)};
        assert forall|j:nat|j<n implies #[trigger] run(j)==direct(j) by {
            if outer{exact(p,o,true,bit,j,i);}else{exact(p,o,false,bit,i,j);}
        }
        s::ext(n,run,direct);
        assert(run =~= (|j:nat|s::detect(c::test(ctx,bit),s::derive(p.mac,s::word(j)))));
        if outer{assert(direct =~= (|j:nat|v(j,i)));}else{assert(direct =~= (|j:nat|v(i,j)));}
    }
    s::ext(n,x,y);s::scale(n,w,x);assert(arm(p,o,outer,bit) =~= (|i:nat|w*x(i)));
    if outer{
        assert(y =~= (|j:nat|f::sum(n,|i:nat|v(i,j))));
        split::transpose(n,n,v);
    }else{assert(y =~= (|i:nat|f::sum(n,|j:nat|v(i,j))));}
}
proof fn replace(p:Program,o:Observer,outer:bool)
    requires legal(p),
    ensures t::dist(f::sum(s::width(),arm(p,o,outer,false)),f::sum(s::width(),arm(p,o,outer,true)))<=price(p,o,outer),
{
    hide(c::real);hide(c::cost);hide(key);hide(c::real_scale);hide(s::width);hide(context);
    let a=arm(p,o,outer,false);let b=arm(p,o,outer,true);
    let z=|i:nat|c::cost(p.mac,context(p,o,outer,key(p,i)));
    assert forall|i:nat|i<s::width() implies #[trigger] t::dist(a(i),b(i))<=z(i) by {
        if outer{exact(p,o,true,false,0,i);}else{exact(p,o,false,false,i,0);}
        c::row(p.mac,context(p,o,outer,key(p,i)));
    }
    split::bounded(s::width(),a,b,z);
}
pub proof fn two_sessions(p:Program,o:Observer)
    requires legal(p),
    ensures t::dist(total(p,o,false,false),total(p,o,true,true))<=price(p,o,true)+price(p,o,false),
{
    hide(total);hide(arm);hide(price);hide(f::sum);hide(s::width);
    replace(p,o,true);replace(p,o,false);
    ordered(p,o,true,false);ordered(p,o,true,true);ordered(p,o,false,false);ordered(p,o,false,true);
}
pub open spec fn lost<A>(p:Program,e:transfer::Experiment<A>,physical:split::Physical<A>,arm:bool)->nat {
    split::mass(|i:nat,j:nat|{
        let (x,y)=packets(p,arm,arm,key(p,i),key(p,j));
        t::vote(transfer::mismatch(physical(i,j),transfer::model(e,x,y)).is_some())
    })
}
proof fn exterior<A>(p:Program,e:transfer::Experiment<A>,physical:split::Physical<A>,arm:bool)
    ensures t::dist(split::accepted(e,physical),total(p,transfer::observer(e),arm,arm))<=lost(p,e,physical,arm),
{
    hide(transfer::model);hide(transfer::observer);hide(transfer::mismatch);hide(ballot);hide(packets);hide(key);
    let a=|i:nat,j:nat|t::vote((e.test)(physical(i,j)));let b=sample(p,transfer::observer(e),arm,arm);
    let z=|i:nat,j:nat|{let (x,y)=packets(p,arm,arm,key(p,i),key(p,j));
        t::vote(transfer::mismatch(physical(i,j),transfer::model(e,x,y)).is_some())};
    assert forall|i:nat,j:nat|i<s::width() && j<s::width() implies #[trigger] t::dist(a(i,j),b(i,j))<=z(i,j) by {
        let (x,y)=packets(p,arm,arm,key(p,i),key(p,j));transfer::view_vote(e,physical(i,j),x,y);
    }
    split::mass_bound(a,b,z);
}
pub proof fn physical<A>(p:Program,e:transfer::Experiment<A>,left:split::Physical<A>,right:split::Physical<A>,
    a:nat,m:nat,b:nat,n:nat)
    requires legal(p),a<=m,b<=n,m>0,n>0,
    ensures ({
        let d=split::denominator();let l=split::accepted(e,left);let r=split::accepted(e,right);
        let cost=lost(p,e,left,false)+price(p,transfer::observer(e),true)+price(p,transfer::observer(e),false)+lost(p,e,right,true);
        &&& d*t::dist(a*n,b*m)<=n*t::dist(d*a,m*l)+m*n*cost+m*t::dist(n*r,d*b)
    }),
{
    hide(split::denominator);hide(split::accepted);hide(lost);hide(price);hide(total);
    let d=split::denominator();let l=split::accepted(e,left);let r=split::accepted(e,right);let o=transfer::observer(e);
    let cost=lost(p,e,left,false)+price(p,o,true)+price(p,o,false)+lost(p,e,right,true);
    exterior(p,e,left,false);exterior(p,e,right,true);two_sessions(p,o);
    assert(t::dist(l,r)<=cost);
    transfer::common_scale(a,m,b,n,d,l,r,cost);
}
}
