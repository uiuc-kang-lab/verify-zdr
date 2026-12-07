//! Two independently drawn starts, with the next policy selected by the first public transcript.
use vstd::prelude::*;
use confined_boundary::effects;
use crate::{continuation as c,direct,duplex as d,finite,first,noise,odh_traffic as o,probability::Population,
    product::{self,rows as r},reduction as hk,second_mix as m,split_law as s,stopped as st,traffic as t,traffic_keys as k};
verus! {
pub struct View {pub history:st::History,pub traffic:Option<(d::Frame,d::Frame)>}
pub type Observe=spec_fn(View)->bool;
pub struct Start {pub law:Population,pub callers:o::Callers}
pub struct Following {pub callers:o::Callers,pub policies:st::Policies}
pub type Choose=spec_fn(View)->Following;
pub open spec fn start(law:Population,f:Following)->Start {Start{law,callers:f.callers}}
pub open spec fn ended(h:st::History)->View {View{history:h,traffic:None}}
pub open spec fn project<P:noise::Primitives>(a:Start,y:st::Policies,row:nat,b:bool)->View {
    let i=r::context(a.law,row);let u=r::key(a.law,row);let n=a.law.setup(u).public().names;
    let v=first::honest(a.law,u);let p=y(i);let x=(a.callers)(i);let h=st::offered(p,n.1);
    if !st::accept(p,n.1,h) {ended(h)}else{
        let one=o::packet::<P>(x,n,v.1);let h=st::first_read(p,h,one);
        if h.first!=Some(effects::frame(one)) {ended(h)}else{
            let z=o::flight::<P>(a.law.group,x,n,v.1);
            let pair=m::derive(m::mac::<P>(),v.0,z.input);
            let two=m::flight::<P>(z.public,z.prior,pair);let h=st::second_read(p,h,two);
            if h.second!=Some(effects::frame(two)) {ended(h)}else{
                let keys=s::derive(m::mac::<P>(),pair.0);let ctx=(p.application)(h);
                let one=k::wire(ctx.0,b,keys.0);let two=k::wire((ctx.1)(one),b,keys.1);
                View{history:h,traffic:Some((one,two))}
            }
        }
    }
}
pub open spec fn observe(p:st::Policy,f:Observe)->st::Policy {
    st::Policy{stop_vote:|h:st::History|f(ended(h)),application:|h:st::History|{
        let ctx=(p.application)(h);
        (ctx.0,ctx.1,|x:d::Frame,y:d::Frame|f(View{history:h,traffic:Some((x,y))}))
    },..p}
}
pub open spec fn observing(y:st::Policies,f:Observe)->st::Policies {|i:nat|observe(y(i),f)}
pub proof fn captured<P:noise::Primitives>(a:Start,y:st::Policies,row:nat,b:bool,f:Observe)
    ensures r::run::<P>(a.law,a.callers,observing(y,f),row,b)==f(project::<P>(a,y,row,b)),
{
    let i=r::context(a.law,row);let u=r::key(a.law,row);let n=a.law.setup(u).public().names;
    let v=first::honest(a.law,u);let p=y(i);let x=(a.callers)(i);let h=st::offered(p,n.1);
    if st::accept(p,n.1,h) {
        let one=o::packet::<P>(x,n,v.1);let h=st::first_read(p,h,one);
        if h.first==Some(effects::frame(one)) {
            let z=o::flight::<P>(a.law.group,x,n,v.1);
            let q=m::derive(m::mac::<P>(),v.0,z.input);let two=m::flight::<P>(z.public,z.prior,q);
            let h=st::second_read(p,h,two);
            if h.second==Some(effects::frame(two)) {}
        }
    }
}
pub open spec fn next<P:noise::Primitives>(b:Population,y:Choose,j:nat)->Observe {
    |view:View|r::run::<P>(b,y(view).callers,y(view).policies,j,false)
}
pub open spec fn score<P:noise::Primitives>(a:Start,b:Population,y:st::Policies,z:Choose,i:nat,j:nat,l:bool,h:bool)->nat {
    let view=project::<P>(a,y,i,l);
    if r::run::<P>(b,z(view).callers,z(view).policies,j,h){1}else{0}
}
pub open spec fn total<P:noise::Primitives>(a:Start,b:Population,y:st::Policies,z:Choose,l:bool,h:bool)->nat {
    r::sum(a.law,|i:nat|r::sum(b,|j:nat|score::<P>(a,b,y,z,i,j,l,h)))
}
pub open spec fn scale()->nat {c::real_scale()*hk::space(1)}
pub open spec fn fee<P:noise::Primitives>(a:Start,y:st::Policies)->nat {
    let x=st::callers(a.callers,y);
    c::real_scale()*(o::charge::<P>(a.law,x,false)+o::charge::<P>(a.law,x,true))+
        product::unused()*finite::sum(a.law.contexts,|i:nat|o::subtotal::<P>(a.law,x,i))
}
pub open spec fn valid<P:noise::Primitives>(a:Start,y:st::Policies)->bool {
    a.law.samples>0 && direct::represented(a.law) && a.law.h==m::mac::<P>() &&
        o::legal::<P>(a.law,st::callers(a.callers,y))
}
pub proof fn single<P:noise::Primitives>(a:Start,y:st::Policies)
    requires valid::<P>(a,y),
    ensures ({
        let count=|b:bool|r::sum(a.law,|i:nat|if r::run::<P>(a.law,a.callers,y,i,b){1nat}else{0nat});
        t::dist(scale()*count(false),scale()*count(true))<=fee::<P>(a,y)
    }),
{
    st::comparison::<P>(a.law,a.callers,y);
    assert forall|b:bool|scale()*r::sum(a.law,|i:nat|if r::run::<P>(a.law,a.callers,y,i,b){1nat}else{0nat})
        ==c::real_scale()*(hk::space(1)*#[trigger] st::count::<P>(a.law,a.callers,y,b)) by {
        r::marginal::<P>(a.law,a.callers,y,b);
        let k=c::real_scale();let d=hk::space(1);let n=st::count::<P>(a.law,a.callers,y,b);
        assert((k*d)*n==k*(d*n)) by(nonlinear_arith);
    }
}
pub proof fn comparison<P:noise::Primitives>(a:Start,b:Population,y:st::Policies,z:Choose)
    requires forall|j:nat|j<r::size(b) ==> valid::<P>(a,#[trigger] observing(y,next::<P>(b,z,j))),
        forall|i:nat|i<r::size(a.law) ==> {let f=z(#[trigger] project::<P>(a,y,i,true));valid::<P>(start(b,f),f.policies)},
    ensures ({
        let left=r::sum(b,|j:nat|fee::<P>(a,observing(y,next::<P>(b,z,j))));
        let right=r::sum(a.law,|i:nat|{let f=z(project::<P>(a,y,i,true));fee::<P>(start(b,f),f.policies)});
        t::dist(scale()*total::<P>(a,b,y,z,false,false),scale()*total::<P>(a,b,y,z,true,true))<=left+right
    }),
{
    hide(project);hide(st::run);hide(fee);hide(valid);hide(scale);hide(r::sum);hide(next);hide(r::run);hide(observing);
    let eval=|i:nat,j:nat,l:bool,h:bool|score::<P>(a,b,y,z,i,j,l,h);
    let columns=|j:nat,l:bool|r::sum(a.law,|i:nat|eval(i,j,l,false));
    let rows=|i:nat,h:bool|r::sum(b,|j:nat|eval(i,j,true,h));
    let left=|j:nat|fee::<P>(a,observing(y,next::<P>(b,z,j)));
    let right=|i:nat|{let f=z(project::<P>(a,y,i,true));fee::<P>(start(b,f),f.policies)};
    assert forall|j:nat|j<r::size(b) implies
        t::dist(scale()*columns(j,false),scale()*columns(j,true))<=#[trigger] left(j) by {
        let f=next::<P>(b,z,j);let policy=observing(y,f);
        assert forall|l:bool|#[trigger] columns(j,l)==
            r::sum(a.law,|i:nat|if r::run::<P>(a.law,a.callers,policy,i,l){1nat}else{0nat}) by {
            assert((|i:nat|eval(i,j,l,false)) =~=
                (|i:nat|if r::run::<P>(a.law,a.callers,policy,i,l){1nat}else{0nat})) by {
                assert forall|i:nat|#[trigger] eval(i,j,l,false)==
                    (if r::run::<P>(a.law,a.callers,policy,i,l){1nat}else{0nat}) by {captured::<P>(a,y,i,l,f);reveal(next);}
            }
        }
        single::<P>(a,policy);
    }
    assert forall|i:nat|i<r::size(a.law) implies
        t::dist(scale()*rows(i,false),scale()*rows(i,true))<=#[trigger] right(i) by {
        let f=z(project::<P>(a,y,i,true));let policy=f.policies;
        assert forall|h:bool|#[trigger] rows(i,h)==r::sum(b,|j:nat|if r::run::<P>(b,f.callers,policy,j,h){1nat}else{0nat}) by {
            assert((|j:nat|eval(i,j,true,h)) =~= (|j:nat|if r::run::<P>(b,f.callers,policy,j,h){1nat}else{0nat}));
        }
        single::<P>(start(b,f),policy);
    }
    r::collect(b,|j:nat|columns(j,false),|j:nat|columns(j,true),left,scale());
    r::collect(a.law,|i:nat|rows(i,false),|i:nat|rows(i,true),right,scale());
    assert forall|l:bool|#[trigger] total::<P>(a,b,y,z,l,false)==r::sum(b,|j:nat|columns(j,l)) by {
        let f=|i:nat,j:nat|eval(i,j,l,false);
        r::swap(a.law,b,f);
        let endpoint=|i:nat|r::sum(b,|j:nat|score::<P>(a,b,y,z,i,j,l,false));
        assert(endpoint =~= (|i:nat|r::sum(b,|j:nat|f(i,j)))) by {
            assert forall|i:nat|#[trigger] endpoint(i)==r::sum(b,|j:nat|f(i,j)) by {
                assert((|j:nat|score::<P>(a,b,y,z,i,j,l,false)) =~= (|j:nat|f(i,j)));
            }
        }
        assert((|j:nat|columns(j,l)) =~= (|j:nat|r::sum(a.law,|i:nat|f(i,j)))) by {
            assert forall|j:nat|#[trigger] columns(j,l)==r::sum(a.law,|i:nat|f(i,j)) by {
                assert((|i:nat|eval(i,j,l,false)) =~= (|i:nat|f(i,j)));
            }
        }
    }
    assert forall|h:bool|#[trigger] total::<P>(a,b,y,z,true,h)==r::sum(a.law,|i:nat|rows(i,h)) by {
        assert((|i:nat|r::sum(b,|j:nat|score::<P>(a,b,y,z,i,j,true,h))) =~= (|i:nat|rows(i,h))) by {
            assert forall|i:nat|r::sum(b,|j:nat|score::<P>(a,b,y,z,i,j,true,h))==#[trigger] rows(i,h) by {
                assert((|j:nat|score::<P>(a,b,y,z,i,j,true,h)) =~= (|j:nat|eval(i,j,true,h)));
            }
        }
    }
    let count=|l:bool,h:bool|scale()*total::<P>(a,b,y,z,l,h);
    assert(t::dist(count(false,false),count(true,false))<=r::sum(b,left));
    assert(t::dist(count(true,false),count(true,true))<=r::sum(a.law,right));
}
}
