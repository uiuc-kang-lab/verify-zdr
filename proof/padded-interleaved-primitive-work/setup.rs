//! An eager per-row evaluator. Reuse each computed name and first transcript hash.
use vstd::prelude::*;
use confined_boundary::effects;
use crate::{delayed::Parked,hybrid,machine::Channel,tester::{self,Worker}};
use roster::{experiment::{Group,Point},first,noise,product::rows as r,reduction::{Bytes,Pair,Hmac},
    second_mix as mix,stopped as st,workers::Rows};
verus! {
pub enum Kind {Public,Dh,Encode,Hmac,Sha,EmptySeal}
pub open spec fn tick<T>(v:T,k:Kind,which:Kind,n:nat)->(T,nat) {
    (v,n+if k==which {1nat}else{0nat})
}
pub open spec fn power(g:Group,e:nat,k:Kind,n:nat)->(Point,nat) {tick((g.public)(e),Kind::Public,k,n)}
pub open spec fn secret(g:Group,e:nat,p:Point,k:Kind,n:nat)->(Bytes,nat) {
    let (v,n)=tick((g.dh)(e,p),Kind::Dh,k,n);tick((g.encode)(v),Kind::Encode,k,n)
}
pub open spec fn derive(h:Hmac,ck:Bytes,input:Bytes,k:Kind,n:nat)->(Pair,nat) {
    let (prk,n)=tick(h(ck,input),Kind::Hmac,k,n);
    let (a,n)=tick(h(prk,seq![1u8]),Kind::Hmac,k,n);
    let (b,n)=tick(h(prk,a.push(2u8)),Kind::Hmac,k,n);((a,b),n)
}
pub open spec fn hash<P:noise::Primitives>(input:Bytes,k:Kind,n:nat)->(Bytes,nat) {tick(P::sha(input),Kind::Sha,k,n)}
pub open spec fn flight<P:noise::Primitives>(pk:Bytes,h:Bytes,key:Bytes,k:Kind,n:nat)->(Bytes,nat) {
    let (tag,n)=tick(P::seal_model(key,0,h,seq![]),Kind::EmptySeal,k,n);(pk+tag,n)
}
pub enum Stop {Offer,First,Second,Opened}
pub open spec fn parked(h:st::History,keys:Option<Pair>,bit:bool)->Channel {Channel{state:Parked{history:h,keys},bit}}
pub open spec fn row<P:noise::Primitives>(w:Worker,j:nat,bit:bool,k:Kind)->(Channel,Stop,nat) {
    let a=w.start;let g=a.law.group;let i=r::context(a.law,j);let u=r::key(a.law,j);let keys=a.law.setup(u).keys;
    let (initiator,n)=power(g,keys.a,k,0);let (responder,n)=power(g,keys.b,k,n);
    let p=(w.policy)(i);let x=(a.callers)(i);let offer=st::offered(p,responder);
    if !st::accept(p,responder,offer) {(parked(offer,None,bit),Stop::Offer,n)} else {
        let (es,n)=secret(g,keys.a,responder,k,n);
        let (first_keys,n)=derive(a.law.h,first::initial()@,es,k,n);
        let (prologue,n)=hash::<P>(noise::protocol_model()+(x.binding)(responder),k,n);
        let (initial,n)=hash::<P>(prologue+responder@,k,n);let (ad,n)=hash::<P>(initial+initiator@,k,n);
        let (one,n)=flight::<P>(initiator@,ad,first_keys.1,k,n);let h=st::first_read(p,offer,one);
        if h.first!=Some(effects::frame(one)) {(parked(h,None,bit),Stop::First,n)} else {
            let (ephemeral,n)=power(g,x.ephemeral,k,n);let (ee,n)=secret(g,x.ephemeral,initiator,k,n);
            let (second_keys,n)=derive(mix::mac::<P>(),first_keys.0,ee,k,n);
            let (prior,n)=hash::<P>(ad+one.subrange(32,48),k,n);
            let (ad2,n)=hash::<P>(prior+ephemeral@,k,n);let (two,n)=flight::<P>(ephemeral@,ad2,second_keys.1,k,n);
            let last=st::second_read(p,h,two);
            if last.second!=Some(effects::frame(two)) {(parked(last,None,bit),Stop::Second,n)} else {
                let (traffic,n)=derive(mix::mac::<P>(),second_keys.0,seq![],k,n);
                (parked(last,Some(traffic),bit),Stop::Opened,n)
            }
        }
    }
}
pub open spec fn price(t:Stop,k:Kind)->nat {
    let second=!(t is Offer);let third=t is Second || t is Opened;
    match k {
        Kind::Public=>if third {3}else{2},
        Kind::Dh|Kind::Encode|Kind::EmptySeal=>if third {2nat}else if second {1nat}else{0nat},
        Kind::Hmac=>if t is Opened {9}else if third {6}else if second {3}else{0},
        Kind::Sha=>if third {5}else if second {3}else{0},
    }
}
pub proof fn prices<P:noise::Primitives>(w:Worker,j:nat,bit:bool,k:Kind)
    ensures ({
        let (c,t,n)=row::<P>(w,j,bit,k);
        &&& c==tester::channel::<P>(w,j,bit)
        &&& n==price(t,k) && n<=price(Stop::Opened,k)
        &&& (t is Opened)==c.state.keys.is_some()
    }),
{
    let a=w.start;let i=r::context(a.law,j);let u=r::key(a.law,j);let names=a.law.setup(u).public().names;
    let p=(w.policy)(i);let offer=st::offered(p,names.1);
    if st::accept(p,names.1,offer) {
        let v=first::honest(a.law,u);let x=(a.callers)(i);
        let one=roster::odh_traffic::packet::<P>(x,names,v.1);let h=st::first_read(p,offer,one);
        if h.first==Some(effects::frame(one)) {
            let z=roster::odh_traffic::flight::<P>(a.law.group,x,names,v.1);
            let pair=mix::derive(mix::mac::<P>(),v.0,z.input);let two=mix::flight::<P>(z.public,z.prior,pair);
            if st::second_read(p,h,two).second==Some(effects::frame(two)) {}
        }
    }
}
pub open spec fn build<P:noise::Primitives>(s:hybrid::Roster,u:Rows,bit:bool,k:Kind)->(Seq<Channel>,nat) decreases s.len() {
    if s.len()==0 {(seq![],0)}else{
        let (cs,n)=build::<P>(s.drop_last(),u.drop_last(),bit,k);let (c,_,cost)=row::<P>(s.last(),u.last(),bit,k);
        (cs.push(c),n+cost)
    }
}
pub proof fn enrolled<P:noise::Primitives>(s:hybrid::Roster,u:Rows,bit:bool,k:Kind)
    requires s.len()==u.len(),
    ensures build::<P>(s,u,bit,k).0==hybrid::channels::<P>(s,u,bit),
        build::<P>(s,u,bit,k).0.len()==s.len(),
        build::<P>(s,u,bit,k).1<=s.len()*price(Stop::Opened,k),decreases s.len(),
{
    if s.len()>0 {
        enrolled::<P>(s.drop_last(),u.drop_last(),bit,k);prices::<P>(s.last(),u.last(),bit,k);
        assert(s.len()*price(Stop::Opened,k)==s.drop_last().len()*price(Stop::Opened,k)+price(Stop::Opened,k)) by(nonlinear_arith)
            requires s.len()==s.drop_last().len()+1;
    }
}

// A selected hybrid position has original-arm predecessors and alternate-arm successors.
pub proof fn substitution<P:noise::Primitives,S>(pre:hybrid::Roster,pre_rows:Rows,post:hybrid::Roster,post_rows:Rows,
    h:st::History,z:crate::machine::Driver<S>,s:S,fuel:nat,req:roster::duplex::Frame,resp:roster::duplex::Frame,k:Kind)
    requires pre.len()==pre_rows.len(),post.len()==post_rows.len(),
    ensures ({
        let a=build::<P>(pre,pre_rows,true,k);let b=build::<P>(post,post_rows,false,k);
        let x=hybrid::outside(a.0,b.0);let others=pre.len()+post.len();
        let calls=crate::scans::costs(x,h,z,s,fuel,req,resp,crate::scans::unit());
        &&& x==hybrid::outside(hybrid::channels::<P>(pre,pre_rows,true),hybrid::channels::<P>(post,post_rows,false))
        &&& x.focus==pre.len() && x.other.len()==others
        &&& a.1+b.1<=others*price(Stop::Opened,k)
        &&& calls.0+calls.1<=4*others && calls.0+calls.1<=2*fuel
    }),
{
    enrolled::<P>(pre,pre_rows,true,k);enrolled::<P>(post,post_rows,false,k);
    let x=hybrid::outside(build::<P>(pre,pre_rows,true,k).0,build::<P>(post,post_rows,false,k).0);
    crate::scans::aggregate(x,h,z,s,fuel,req,resp);
    assert((pre.len()+post.len())*price(Stop::Opened,k)==pre.len()*price(Stop::Opened,k)+post.len()*price(Stop::Opened,k)) by(nonlinear_arith);
}
}
