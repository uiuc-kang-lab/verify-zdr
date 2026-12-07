// Erased route state is an audit of the separately provisioned service. It
// never becomes a new public event or changes a private functionality reply.
use crate::{fixed_route::{Action,Outcome,Route},responder_book::{Cap,Endpoint},
    noise_nk::Primitives,issuer::Issuer,nitro_client::{Authority,Initiator},effects::Io,
    composition::Handler,transparent_driver::Policy,resource_joint as game};
use vstd::prelude::*;

verus! {
pub struct Account{pub live:Option<usize>,pub remaining:nat,pub halted:bool,pub entered:nat}
pub open spec fn snapshot<T:Endpoint>(r:Route<T>)->Account{
    Account{live:match r.original(){Some(t)=>Some(t.owner()),None=>None},
            remaining:r.credits() as nat,halted:r.stopped(),entered:r.entries()}
}
pub enum Kind{Wait,Halt,NoCredit,Unavailable,Enter}
pub open spec fn kind(s:Account,a:Action)->Kind{
    if s.halted || a is Stop {Kind::Halt}
    else {match a {Action::Wait=>Kind::Wait,Action::Stop=>Kind::Halt,Action::Forward(n)=>
        if s.remaining==0{Kind::NoCredit}else if s.live==Some(n){Kind::Enter}else{Kind::Unavailable}}}
}
pub open spec fn next(s:Account,a:Action)->Account{
    let k=kind(s,a);
    Account{live:if k is Enter{None}else{s.live},halted:s.halted || a is Stop,
            remaining:if k is Enter || k is Unavailable{(s.remaining-1) as nat}else{s.remaining},
            entered:s.entered+if k is Enter{1nat}else{0nat}}
}
pub open spec fn classify(o:Outcome)->Kind{
    match o{Outcome::Waiting=>Kind::Wait,Outcome::Halted=>Kind::Halt,Outcome::NoCredit=>Kind::NoCredit,
           Outcome::Unavailable=>Kind::Unavailable,Outcome::Service(_)=>Kind::Enter}
}
pub fn dispatch<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,W:Policy>(
    route:&mut Route<Cap<P,J,A,N,I,H>>,a:Action,w:&mut W)->(o:Outcome)
    requires old(route).valid(),
    ensures final(route).valid(), classify(o)==kind(snapshot(*old(route)),a),
        snapshot(*final(route))==next(snapshot(*old(route)),a),
        !(o is Service) ==> final(w).calls()==old(w).calls(),
        o matches Outcome::Service(end) ==> final(w).calls()==old(w).calls()+crate::transparent_driver::plan(end,old(route).original().unwrap().owner())
           && final(w).calls().len()<=old(w).calls().len()+4,
{
    let o=route.step(a,w);
    proof {if let Outcome::Service(e)=o {match e {
        crate::transparent_driver::End::Stopped(t)|crate::transparent_driver::End::Refused(t)=>{match t{ crate::transparent_driver::Stage::Challenge=>{},crate::transparent_driver::Stage::First=>{},crate::transparent_driver::Stage::Request=>{},crate::transparent_driver::Stage::Receipt=>{}}},_=>{}}}}
    o
}
pub type Choose<M,A,D,L,T>=spec_fn(M,A,D,L,T)->Action;
pub open spec fn propose<M,A,T,D>(p:game::Propose<M,A,T,D>)->game::Propose<(M,Account),A,T,D>{
    |m:(M,Account),a:A,t:T|p(m.0,a,t)
}
pub open spec fn publish<M,A,D,L,T,P>(v:game::Publish<M,A,D,L,T,P>,c:Choose<M,A,D,L,T>)
    ->game::Publish<(M,Account),A,D,L,T,P>{
    |m:(M,Account),a:A,d:D,l:L,t:T|{
        let (u,p)=v(m.0,a,d,l,t);
        ((u,next(m.1,c(m.0,a,d,l,t))),p)
    }
}
// In one permitted round choose a command using the original publisher's
// inputs. The private request and the device's outcome are absent from Choose.
pub proof fn round_correspondence<F,M,K,T,P,U,A,D,L>(p:game::Propose<M,A,T,D>,
   f:game::Functionality<F,U,A,D,K,L>,v:game::Publish<M,A,D,L,T,P>,c:Choose<M,A,D,L,T>,
   s:F,u:U,k:K,s2:F,u2:U,k2:K,m:M,book:Account,a:A,t:T)
    requires f(s,u,a,p(m,a,t),k).1==f(s2,u2,a,p(m,a,t),k2).1,
    ensures ({
        let w=game::ideal(propose(p),f,publish(v,c));
        let x=w((s,(m,book)),u,a,(k,t));let y=w((s2,(m,book)),u2,a,(k2,t));
        let d=p(m,a,t);let cmd=c(m,a,d,f(s,u,a,d,k).1,t);
        &&& x.0.1==y.0.1 && x.1==y.1
        &&& x.0.1.1==next(book,cmd)
        &&& x.2==f(s,u,a,d,k).2 && y.2==f(s2,u2,a,d,k2).2
    }),
{}

// Two arms may have different hidden supplies. The shared public directive
// gives identical physical entry exactly when the two prior eligible-owner
// predicates agree on that directive. Neither prior state enters the controller.
pub proof fn common_route_boundary<F,M,K,T,P,U,A,D,L>(p:game::Propose<M,A,T,D>,
    f:game::Functionality<F,U,A,D,K,L>,v:game::Publish<M,A,D,L,T,P>,c:Choose<M,A,D,L,T>,
    left:F,x:U,k:K,right:F,y:U,k2:K,m:M,l:Account,r:Account,a:A,t:T)
    requires f(left,x,a,p(m,a,t),k).1==f(right,y,a,p(m,a,t),k2).1,
    ensures ({
        let d=p(m,a,t);let act=c(m,a,d,f(left,x,a,d,k).1,t);
        let world=game::ideal(propose(p),f,publish(v,c));
        let one=world((left,(m,l)),x,a,(k,t));let two=world((right,(m,r)),y,a,(k2,t));
        let en1=!l.halted && l.remaining>0 && l.live.is_some() && act==Action::Forward(l.live.unwrap());
        let en2=!r.halted && r.remaining>0 && r.live.is_some() && act==Action::Forward(r.live.unwrap());
        &&& one.0.1.1.entered-l.entered == (if en1{1int}else{0int})
        &&& two.0.1.1.entered-r.entered == (if en2{1int}else{0int})
        &&& (one.0.1.1.entered-l.entered == two.0.1.1.entered-r.entered) == (en1==en2)
        &&& one.1==two.1 && one.0.1.0==two.0.1.0
        &&& one.2==f(left,x,a,d,k).2 && two.2==f(right,y,a,d,k2).2
    }),
{}

// For arbitrary finite histories compute the same debits and single use as
// the source even when the private environment stops on its own replies.
pub open spec fn finish<F,M,K,T,P,U,A,D,L>(p:game::Propose<M,A,T,D>,
   f:game::Functionality<F,U,A,D,K,L>,v:game::Publish<M,A,D,L,T,P>,c:Choose<M,A,D,L,T>,
   env:game::Env<P,U>,host:game::Host<P,A>,s:F,m:M,book:Account,h:game::History<P>,coins:Seq<(K,T)>)->Account
   decreases coins.len(),
{
    if coins.len()==0{book}else{match env(h){None=>book,Some((u,msg))=>{
        let (k,t)=coins[0];let a=host(game::host_history(h),msg);let d=p(m,a,t);
        let (s2,l,_)=f(s,u,a,d,k);let (m2,_)=v(m,a,d,l,t);
        let original=game::ideal(p,f,v);
        let row=game::advance(original,host,(s,m),h,(u,msg),coins[0]).1;
        finish(p,f,v,c,env,host,s2,m2,next(book,c(m,a,d,l,t)),h.push(row),coins.skip(1))
    }}}
}
pub proof fn all_prefixes<F,M,K,T,P,U,A,D,L>(p:game::Propose<M,A,T,D>,f:game::Functionality<F,U,A,D,K,L>,
    v:game::Publish<M,A,D,L,T,P>,c:Choose<M,A,D,L,T>,env:game::Env<P,U>,host:game::Host<P,A>,
    s:F,m:M,book:Account,h:game::History<P>,coins:Seq<(K,T)>)
    ensures ({
        let orig=game::ideal(p,f,v);let inst=game::ideal(propose(p),f,publish(v,c));
        let stop=crate::resource_history::final_state(inst,env,host,(s,(m,book)),h,coins).1.1;
        &&& game::run(orig,env,host,(s,m),h,coins)==game::run(inst,env,host,(s,(m,book)),h,coins)
        &&& stop==finish(p,f,v,c,env,host,s,m,book,h,coins)
        &&& stop.remaining<=book.remaining && stop.entered<=book.entered+if book.live.is_some(){1nat}else{0nat}
        &&& (book.live.is_none() ==> stop.live.is_none())
        &&& (book.halted || book.remaining==0) ==> stop.entered==book.entered && stop.remaining==book.remaining
    }),
    decreases coins.len(),
{
    if coins.len()>0{if let Some((u,msg))=env(h){
        let (k,t)=coins[0];let a=host(game::host_history(h),msg);let d=p(m,a,t);
        let (s2,l,_)=f(s,u,a,d,k);let (m2,_)=v(m,a,d,l,t);
        let nb=next(book,c(m,a,d,l,t));
        let row=game::advance(game::ideal(p,f,v),host,(s,m),h,(u,msg),coins[0]).1;
        all_prefixes(p,f,v,c,env,host,s2,m2,nb,h.push(row),coins.skip(1));
    }}
}
}
