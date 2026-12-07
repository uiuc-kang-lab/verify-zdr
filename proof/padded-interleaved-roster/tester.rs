//! Turn the actual scheduler surrounding a selected channel into the original two-send packet tester.
use vstd::prelude::*;
use confined_boundary::effects;
use roster::{duplex as d,first,noise,odh_traffic as o,product::rows as r,second_mix as m,
    selected::Send,split_law,stopped as st,traffic,traffic_keys as k,two};
use crate::{delayed,machine::*};
verus! {
pub struct Worker {pub start:two::Start,pub policy:st::Policies}
pub open spec fn channel<P:noise::Primitives>(w:Worker,row:nat,bit:bool)->Channel {
    Channel{state:delayed::park::<P>(w.start,w.policy,row),bit}
}
pub open spec fn direct<P:noise::Primitives,S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat,row:nat,bit:bool)->bool {
    let cs=insert(x,channel::<P>(w,row,bit));(z.vote)(run(cs,z,initial(s,cs.len()),fuel))
}
pub open spec fn before<S>(x:Outside,z:Driver<S>,s:S,fuel:nat,h:st::History,open:bool)->Cut<S> {
    seek(x,h,open,z,initial(s,x.other.len()+1),fuel)
}
pub open spec fn operand<S>(cut:Cut<S>)->Option<Send> {
    match cut {Cut::End(_)=>None,Cut::Send(_,_,op,_)=>op}
}
pub open spec fn after<S>(x:Outside,z:Driver<S>,h:st::History,open:bool,cut:Cut<S>,f:d::Frame)->Cut<S> {
    match cut {Cut::End(s)=>cut,Cut::Send(s,d,_,n)=>seek(x,h,open,z,publish(z,s,x.focus,d,f),n)}
}
pub open spec fn application<S>(x:Outside,z:Driver<S>,s:S,fuel:nat,h:st::History)->d::Context {
    let cut=before(x,z,s,fuel,h,true);
    (operand(cut),|request:d::Frame|operand(after(x,z,h,true,cut,request)),|_:d::Frame,_:d::Frame|false)
}
pub open spec fn choices<S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat)->st::Policies {
    |i:nat|st::Policy{application:|h:st::History|application(x,z,s,fuel,h),..(w.policy)(i)}
}
pub open spec fn observer<S>(x:Outside,z:Driver<S>,s:S,fuel:nat)->two::Observe {
    |v:two::View|{
        let start=before(x,z,s,fuel,v.history,v.traffic.is_some());
        let cut=match v.traffic {None=>start,Some((req,resp))=>after(x,z,v.history,true,after(x,z,v.history,true,start,req),resp)};
        match cut {Cut::End(last)=>(z.vote)(last),Cut::Send(..)=>false}
    }
}
pub open spec fn policy<S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat)->st::Policies {
    two::observing(choices(w,x,z,s,fuel),observer(x,z,s,fuel))
}
pub proof fn projection<P:noise::Primitives,S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat,row:nat,bit:bool)
    ensures ({
        let c=channel::<P>(w,row,bit);let h=c.state.history;let ctx=application(x,z,s,fuel,h);
        let v=two::project::<P>(w.start,choices(w,x,z,s,fuel),row,bit);
        &&& v.history==h
        &&& v.traffic==match c.state.keys {None=>None,Some(keys)=>{
            let req=k::wire(ctx.0,bit,keys.0);Some((req,k::wire((ctx.1)(req),bit,keys.1)))
        }}
    }),
{
    hide(application);hide(k::wire);hide(split_law::derive);hide(m::derive);hide(o::flight);
    let a=w.start;let i=r::context(a.law,row);let u=r::key(a.law,row);let n=a.law.setup(u).public().names;
    let v=first::honest(a.law,u);let caller=(a.callers)(i);let p=(w.policy)(i);let y=choices(w,x,z,s,fuel)(i);
    let offer=st::offered(p,n.1);assert(st::offered(y,n.1)==offer);
    if st::accept(p,n.1,offer) {
        let one=o::packet::<P>(caller,n,v.1);let first=st::first_read(p,offer,one);assert(st::first_read(y,offer,one)==first);
        if first.first==Some(effects::frame(one)) {
            let z0=o::flight::<P>(a.law.group,caller,n,v.1);let pair=m::derive(m::mac::<P>(),v.0,z0.input);
            let two=m::flight::<P>(z0.public,z0.prior,pair);
            assert(st::second_read(y,first,two)==st::second_read(p,first,two));
        }
    }
}
pub proof fn faithful<P:noise::Primitives,S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat,row:nat,bit:bool)
    requires x.focus<=x.other.len(),
    ensures direct::<P,S>(w,x,z,s,fuel,row,bit)==r::run::<P>(w.start.law,w.start.callers,policy(w,x,z,s,fuel),row,bit),
{
    hide(r::run);hide(two::project);hide(k::wire);hide(seek);hide(run);
    let c=channel::<P>(w,row,bit);let h=c.state.history;let open=c.state.keys.is_some();
    inserted(x,c,c);
    let start=initial(s,x.other.len()+1);let one=before(x,z,s,fuel,h,open);
    projection::<P,S>(w,x,z,s,fuel,row,bit);
    two::captured::<P>(w.start,choices(w,x,z,s,fuel),row,bit,observer(x,z,s,fuel));
    ordered(x,h,open,z,start,fuel);segment(x,c,z,start,fuel);
    match one {
        Cut::End(_)=>{},
        Cut::Send(pre,d,op,n)=>{
            assert(open && d is Request);
            let req=seal(c,d,op);let middle=publish(z,pre,x.focus,d,req);
            ordered(x,h,open,z,middle,n);segment(x,c,z,middle,n);
            let two=after(x,z,h,true,one,req);
            if let Cut::Send(mid,e,next_op,budget)=two {
                assert(e is Response);
                let resp=seal(c,e,next_op);let last=publish(z,mid,x.focus,e,resp);
                ordered(x,h,open,z,last,budget);segment(x,c,z,last,budget);
                assert(seek(x,h,open,z,last,budget) is End);
            }
        }
    }
}
pub proof fn single<P:noise::Primitives,S>(w:Worker,x:Outside,z:Driver<S>,s:S,fuel:nat)
    requires x.focus<=x.other.len(),two::valid::<P>(w.start,policy(w,x,z,s,fuel)),
    ensures ({
        let count=|bit:bool|r::sum(w.start.law,|row:nat|if direct::<P,S>(w,x,z,s,fuel,row,bit){1nat}else{0nat});
        traffic::dist(two::scale()*count(false),two::scale()*count(true))<=two::fee::<P>(w.start,policy(w,x,z,s,fuel))
    }),
{
    hide(two::valid);hide(two::fee);hide(two::scale);hide(direct);hide(r::sum);hide(r::run);
    let p=policy(w,x,z,s,fuel);
    let count=|bit:bool|r::sum(w.start.law,|j:nat|if direct::<P,S>(w,x,z,s,fuel,j,bit){1nat}else{0nat});
    assert forall|bit:bool| #[trigger] count(bit) == r::sum(w.start.law,|j:nat|if r::run::<P>(w.start.law,w.start.callers,p,j,bit){1nat}else{0nat}) by {
        assert((|j:nat|direct::<P,S>(w,x,z,s,fuel,j,bit)) =~=
               (|j:nat|r::run::<P>(w.start.law,w.start.callers,p,j,bit))) by {
            assert forall|j:nat|#[trigger] direct::<P,S>(w,x,z,s,fuel,j,bit)==r::run::<P>(w.start.law,w.start.callers,p,j,bit)
                by {faithful::<P,S>(w,x,z,s,fuel,j,bit);}
        }
        assert((|j:nat|if direct::<P,S>(w,x,z,s,fuel,j,bit){1nat}else{0nat}) =~=
               (|j:nat|if r::run::<P>(w.start.law,w.start.callers,p,j,bit){1nat}else{0nat})) by {
            assert forall|j:nat|(if #[trigger] direct::<P,S>(w,x,z,s,fuel,j,bit){1nat}else{0nat})
                ==(if r::run::<P>(w.start.law,w.start.callers,p,j,bit){1nat}else{0nat}) by {faithful::<P,S>(w,x,z,s,fuel,j,bit);}
        }
    }
    two::single::<P>(w.start,p);
}
}
