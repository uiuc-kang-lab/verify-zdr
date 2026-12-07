//! A pauses after its request. B chooses its behavior from that prefix alone.
//! B's public transcript decides whether A emits its response.
use vstd::prelude::*;
use confined_boundary::effects;
use crate::{duplex as d,first,noise,odh_traffic as o,probability::Population,
    product::rows as r,second_mix as m,split_law as s,stopped as st,traffic as t,traffic_keys as k,two};
verus! {
pub struct Prefix {pub handshake:st::History,pub application:Option<d::Frame>}
pub struct Schedule {
    pub launch:spec_fn(Prefix)->two::Following,
    pub respond:spec_fn(Prefix,two::View)->bool,
    pub test:spec_fn(Prefix,two::View,d::Frame)->bool,
}
pub enum Pending {
    Stopped(st::History),
    Open(st::History,d::Frame,d::Next,Seq<u8>),
}
pub open spec fn visible(a:Pending)->Prefix {
    match a {
        Pending::Stopped(h)=>Prefix{handshake:h,application:None},
        Pending::Open(h,req,..)=>Prefix{handshake:h,application:Some(req)},
    }
}
pub open spec fn before<P:noise::Primitives>(a:two::Start,p:st::Policies,row:nat,bit:bool)->Pending {
    let i=r::context(a.law,row);let u=r::key(a.law,row);
    let n=a.law.setup(u).public().names;let v=first::honest(a.law,u);let x=(a.callers)(i);let y=p(i);
    let offer=st::offered(y,n.1);
    if !st::accept(y,n.1,offer) {Pending::Stopped(offer)} else {
        let one=o::packet::<P>(x,n,v.1);let h=st::first_read(y,offer,one);
        if h.first!=Some(effects::frame(one)) {Pending::Stopped(h)} else {
            let z=o::flight::<P>(a.law.group,x,n,v.1);
            let pair=m::derive(m::mac::<P>(),v.0,z.input);
            let two=m::flight::<P>(z.public,z.prior,pair);let h=st::second_read(y,h,two);
            if h.second!=Some(effects::frame(two)) {Pending::Stopped(h)} else {
                let keys=s::derive(m::mac::<P>(),pair.0);let ctx=(y.application)(h);
                Pending::Open(h,k::wire(ctx.0,bit,keys.0),ctx.1,keys.1)
            }
        }
    }
}
pub open spec fn after(a:Pending,b:two::View,z:Schedule,bit:bool)->d::Frame {
    let prefix=visible(a);
    if !(z.respond)(prefix,b) {None} else {
        match a {
            Pending::Stopped(_)=>None,
            Pending::Open(_,request,next,send_key)=>k::wire(next(request),bit,send_key),
        }
    }
}
pub open spec fn run<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,
    i:nat,j:nat,left:bool,right:bool)->bool {
    let suspended=before::<P>(a,p,i,left);let prefix=visible(suspended);
    let f=(z.launch)(prefix);
    let mid=two::project::<P>(two::start(b,f),f.policies,j,right);
    (z.test)(prefix,mid,after(suspended,mid,z,left))
}
pub open spec fn prefix_of(v:two::View)->Prefix {
    Prefix{handshake:v.history,application:match v.traffic {None=>None,Some((req,_))=>Some(req)}}
}
pub open spec fn candidate(v:two::View)->d::Frame {
    match v.traffic {None=>None,Some((_,resp))=>resp}
}
pub open spec fn observer(z:Schedule,v:two::View)->two::Observe {
    |mid:two::View|{
        let prefix=prefix_of(v);
        (z.test)(prefix,mid,if (z.respond)(prefix,mid){candidate(v)}else{None})
    }
}
/// The relay keeps the candidate response for its final vote. Neither the
/// launch nor either of B's public send/stopping choices receives that response.
pub open spec fn defer(z:Schedule)->two::Choose {
    |v:two::View|{
        let f=(z.launch)(prefix_of(v));two::Following{callers:f.callers,policies:two::observing(f.policies,observer(z,v))}
    }
}
pub proof fn b_public_choices(z:Schedule,v:two::View,w:two::View,i:nat,h:st::History)
    requires prefix_of(v)==prefix_of(w),
    ensures ({
        let left=defer(z)(v);let right=defer(z)(w);
        let a=(left.policies)(i);let b=(right.policies)(i);
        &&& left.callers==right.callers
        &&& (a.offer,a.offer_read,a.approve,a.first_read,a.second_read)==
            (b.offer,b.offer_read,b.approve,b.first_read,b.second_read)
        &&& (a.application)(h).0==(b.application)(h).0
        &&& (a.application)(h).1==(b.application)(h).1
    }),
{}
pub proof fn prefix_and_response<P:noise::Primitives>(a:two::Start,p:st::Policies,i:nat,
    bit:bool,z:Schedule,mid:two::View)
    ensures ({
        let v=two::project::<P>(a,p,i,bit);let pending=before::<P>(a,p,i,bit);
        &&& prefix_of(v)==visible(pending)
        &&& after(pending,mid,z,bit)==(if (z.respond)(prefix_of(v),mid){candidate(v)}else{None})
    }),
{
    let u=r::key(a.law,i);let n=a.law.setup(u).public().names;let ticket=r::context(a.law,i);
    let y=p(ticket);let x=(a.callers)(ticket);let v=first::honest(a.law,u);
    let offer=st::offered(y,n.1);
    if st::accept(y,n.1,offer) {
        let one=o::packet::<P>(x,n,v.1);let h=st::first_read(y,offer,one);
        if h.first==Some(effects::frame(one)) {
            let z=o::flight::<P>(a.law.group,x,n,v.1);let pair=m::derive(m::mac::<P>(),v.0,z.input);
            let two=m::flight::<P>(z.public,z.prior,pair);let h=st::second_read(y,h,two);
            if h.second==Some(effects::frame(two)) {}
        }
    }
}
pub proof fn same_vote<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,l:bool,h:bool)
    ensures (if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat})==two::score::<P>(a,b,p,defer(z),i,j,l,h),
{
    let v=two::project::<P>(a,p,i,l);let f=(z.launch)(prefix_of(v));let second=two::start(b,f);
    let mid=two::project::<P>(second,f.policies,j,h);
    prefix_and_response::<P>(a,p,i,l,z,mid);
    two::captured::<P>(second,f.policies,j,h,observer(z,v));
}
pub open spec fn total<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,l:bool,h:bool)->nat {
    r::sum(a.law,|i:nat|r::sum(b,|j:nat|if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat}))
}
pub proof fn counted<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,l:bool,h:bool)
    ensures total::<P>(a,b,p,z,l,h)==two::total::<P>(a,b,p,defer(z),l,h),
{
    hide(run);hide(two::score);hide(r::sum);
    let row_l=|i:nat|r::sum(b,|j:nat|if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat});
    let row_r=|i:nat|r::sum(b,|j:nat|two::score::<P>(a,b,p,defer(z),i,j,l,h));
    assert forall|i:nat|row_l(i)==#[trigger] row_r(i) by {
        assert((|j:nat|if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat}) =~=
            (|j:nat|two::score::<P>(a,b,p,defer(z),i,j,l,h))) by {
            assert forall|j:nat| (if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat})==
                #[trigger] two::score::<P>(a,b,p,defer(z),i,j,l,h) by {same_vote::<P>(a,b,p,z,i,j,l,h);}
        }
    }
    assert(row_l =~= row_r);
    assert(total::<P>(a,b,p,z,l,h)==r::sum(a.law,row_l));
    assert(two::total::<P>(a,b,p,defer(z),l,h)==r::sum(a.law,row_r));
}
pub proof fn comparison<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule)
    requires forall|j:nat|j<r::size(b) ==> two::valid::<P>(a,#[trigger] two::observing(p,two::next::<P>(b,defer(z),j))),
        forall|i:nat|i<r::size(a.law) ==> {let f=defer(z)(#[trigger] two::project::<P>(a,p,i,true));
            two::valid::<P>(two::start(b,f),f.policies)},
    ensures ({
        let left=r::sum(b,|j:nat|two::fee::<P>(a,two::observing(p,two::next::<P>(b,defer(z),j))));
        let right=r::sum(a.law,|i:nat|{let f=defer(z)(two::project::<P>(a,p,i,true));two::fee::<P>(two::start(b,f),f.policies)});
        t::dist(two::scale()*total::<P>(a,b,p,z,false,false),two::scale()*total::<P>(a,b,p,z,true,true))<=left+right
    }),
{
    hide(two::fee);hide(two::scale);hide(r::sum);hide(total);hide(two::total);
    hide(two::project);hide(two::observing);hide(two::valid);hide(defer);hide(t::dist);
    two::comparison::<P>(a,b,p,defer(z));
    counted::<P>(a,b,p,z,false,false);counted::<P>(a,b,p,z,true,true);
}
}
