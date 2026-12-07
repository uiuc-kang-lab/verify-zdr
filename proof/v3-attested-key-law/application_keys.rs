//! Price replacement of both enrolled key pairs around one nested application vote.
use vstd::prelude::*;
use crate::{application::{nested,Observer,ballot},key_law as law,shared_issuer as joint,
    split_law as s,second_mix as mix,probability::Population,stopped::History,noise,traffic as t};
verus! {
#[verifier::reject_recursive_types(S)]
pub struct Continuation<S> {
    pub program:spec_fn(law::Outcome<S>,law::Outcome<S>)->nested::Program,
    pub observer:spec_fn(History,History)->Observer,
    pub abort:spec_fn(History,Option<History>)->bool,
}
pub open spec fn app<P:noise::Primitives,S>(c:Continuation<S>,outer:bool,inner:bool)->joint::Judge<S> {
    |x:law::Outcome<S>,y:Option<law::Outcome<S>>|
        if x.key.is_some() && y.is_some() && y.unwrap().key.is_some() {
            let z=y.unwrap();let g=(c.program)(x,z);let mac=mix::mac::<P>();
            let (a,b)=nested::packets(g,outer,inner,s::derive(mac,x.key.unwrap()),s::derive(mac,z.key.unwrap()));
            ballot((c.observer)(x.public,z.public),a,b)
        }else{(c.abort)(x.public,match y {Some(z)=>Some(z.public),None=>None})}
}
pub proof fn request<P:noise::Primitives,S,Q>(p:joint::Pair<S,Q>,x:law::Outcome<S>,z:law::Outcome<S>,g:nested::Program,inner:bool)
    requires x.key.is_some(),z.key.is_some(),g.request==(p.request)(x.public),
    ensures ({
        let mac=mix::mac::<P>();let (a,_)=nested::packets(g,p.arm,inner,s::derive(mac,x.key.unwrap()),s::derive(mac,z.key.unwrap()));
        &&& joint::prefix::<P,S,Q>(p,x).request==a.0
    }),
{}
pub proof fn comparison<P:noise::Primitives,S,Q>(a:Population,b:Population,left:joint::Pair<S,Q>,right:joint::Pair<S,Q>,
    one:Continuation<S>,two:Continuation<S>,inner_l:bool,inner_r:bool)
    requires joint::admitted::<P,S,Q>(a,b,left),joint::admitted::<P,S,Q>(a,b,right),
    ensures ({
        let d=law::ideal_scale();let l=app::<P,S>(one,left.arm,inner_l);let r=app::<P,S>(two,right.arm,inner_r);
        let il=joint::total::<P,S,Q>(a,b,left,l,false,false);let ir=joint::total::<P,S,Q>(a,b,right,r,false,false);
        &&& t::dist(d*joint::total::<P,S,Q>(a,b,left,l,true,true),d*joint::total::<P,S,Q>(a,b,right,r,true,true))
            <= joint::fee::<P,S,Q>(a,b,left,l)+t::dist(d*il,d*ir)+joint::fee::<P,S,Q>(a,b,right,r)
    }),
{
    hide(joint::fee);hide(joint::total);hide(law::ideal_scale);hide(app);
    joint::sequential::<P,S,Q>(a,b,left,app::<P,S>(one,left.arm,inner_l));
    joint::sequential::<P,S,Q>(a,b,right,app::<P,S>(two,right.arm,inner_r));
}
}
