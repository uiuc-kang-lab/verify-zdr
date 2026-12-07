use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::Io,header::Monitor,nitro_client::Initiator,noise_nk::Primitives,stream::Raw};
use crate::{capture::{self,Fine},endpoint::returned::Lane,joint::Address,journal,returned_journal};
verus! {
pub open spec fn ids<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
    lanes:Seq<Lane<P,N,H,I,S,M>>)->Seq<(usize,usize)>{
    lanes.map(|_:int,l:Lane<P,N,H,I,S,M>|(l.generation(),l.owner()))
}
pub open spec fn entry(f:Fine,names:Seq<(usize,usize)>)->bool {
    f.address.0<names.len() && names[f.address.0 as int]==(f.address.1,f.owner)
}
pub open spec fn valid(f:Seq<Fine>,names:Seq<(usize,usize)>)->bool{
    forall|i:int|0<=i<f.len() ==> entry(#[trigger] f[i],names)
}
pub proof fn push(f:Seq<Fine>,a:Fine,names:Seq<(usize,usize)>)
    requires valid(f,names),entry(a,names),ensures valid(f.push(a),names),
{assert forall|i:int|0<=i<f.push(a).len() implies entry(#[trigger] f.push(a)[i],names) by {
    if i<f.len(){assert(f.push(a)[i]==f[i]);}
}}
pub proof fn addressed(f:Seq<Fine>,at:Address,names:Seq<(usize,usize)>)
    requires valid(f,names),at.0<names.len(),
    ensures journal::bytes(journal::intended(f),at)==returned_journal::accepted(
        capture::local(f,at,names[at.0 as int].1)),
    decreases f.len(),
{
    if f.len()>0{
        let p=f.drop_last();let x=f.last();
        assert forall|i:int|0<=i<p.len() implies entry(#[trigger] p[i],names) by{assert(p[i]==f[i]);}
        addressed(p,at,names);
        assert(journal::intended(f).drop_last() =~= journal::intended(p));
        assert(journal::intended(f).last()==journal::from(x));assert(f[f.len()-1]==x);
        if x.address==at{let old=capture::local(p,at,names[at.0 as int].1);assert(old.push(x.returned).drop_last() =~= old);}
    }
}
}
