//! Specialize the existing conditional-row law and exterior inequality to the two actual drivers.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives,finite_oracle as f};
use roster::{noise,traffic,support,two,workers as w};
use crate::{ordinary as o,public_fragments as b,native_fragments as n,raw_driver as r,exterior as e,
    machine as m,hybrid as h,normalized,population as pop,prices};
verus! {
pub open spec fn outcome<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,relay:b::Relay<G>,src:n::Source<G>,s:b::State<B,C,G>,cs:Seq<m::Channel>,fuel:nat)->e::Ballot {
    let z=b::driver::<D,_,_,_,_>(p,relay);let nz=n::driver::<D,_,_,_,_>(p,relay,src);
    let start=m::initial(s,cs.len());let packet=m::run(cs,z,start,fuel);let observed=m::run(cs,nz,start,fuel);
    let missing=packet.packet.problem.is_some() || observed.packet.problem.is_some();
    let different=!missing && (r::full(packet.packet.history)!=r::full(observed.packet.history)
        || o::choice(p,packet.packet).is_none()!=o::choice(p,observed.packet).is_none());
    let exterior=(nz.vote)(observed);let middle=(z.vote)(packet);
    e::Ballot{exterior,middle,missing,different,vote_mismatch:!missing && !different && exterior!=middle}
}
pub proof fn no_charge<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:n::Source<G>,s:b::State<B,C,G>,cs:Seq<m::Channel>,fuel:nat)
    requires n::covered::<D,_,_,_,_>(cs,p,z,src,m::initial(s,cs.len()),fuel),
    ensures e::loss(outcome::<D,_,_,_,_>(p,z,src,s,cs,fuel))==0,
{n::whole::<D,_,_,_,_>(cs,p,z,src,m::initial(s,cs.len()),fuel);}
pub open spec fn ballots<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,A>(ws:h::Roster,bit:bool,p:o::Setup<P,B,C,G>,relay:b::Relay<G>,
    s:b::State<B,C,G>,fuel:nat,get:spec_fn((w::Rows,A))->n::Source<G>)->spec_fn((w::Rows,A))->e::Ballot{
    |x:(w::Rows,A)|outcome::<D,_,_,_,_>(p,relay,get(x),s,h::channels::<N>(ws,x.0,bit),fuel)
}
pub proof fn arm<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,A>(ws:h::Roster,bit:bool,p:o::Setup<P,B,C,G>,relay:b::Relay<G>,s:b::State<B,C,G>,
    fuel:nat,k:super::Kernel<A>,n:nat,get:spec_fn((w::Rows,A))->n::Source<G>)
    requires super::balanced(pop::rows(h::laws(ws)),k,n),
    ensures ({
        let z=b::driver::<D,_,_,_,_>(p,relay);let rows=super::paired(pop::rows(h::laws(ws)),k);
        let votes=ballots::<N,D,_,_,_,_,_>(ws,bit,p,relay,s,fuel,get);
        &&& e::applicable(rows,votes) && e::mid(rows,votes)==n*h::score::<N,_>(ws,seq![],z,s,fuel,bit)
        &&& f::weight(rows)==n*support::mass(h::laws(ws))
    }),
{
    let z=b::driver::<D,_,_,_,_>(p,relay);let base=pop::rows(h::laws(ws));let rows=super::paired(base,k);
    let votes=ballots::<N,D,_,_,_,_,_>(ws,bit,p,relay,s,fuel,get);
    let test=|u:w::Rows|h::vote(h::channels::<N>(ws,u,bit)+seq![],z,s,fuel);
    assert forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies
        e::loss(votes(rows[i].0))<=1 && (votes(rows[i].0).exterior!=votes(rows[i].0).middle ==> e::loss(votes(rows[i].0))==1) by{};
    assert forall|x:(w::Rows,A)| #[trigger] e::bit(votes(x).middle)==test(x.0) by{
        let ch=h::channels::<N>(ws,x.0,bit);assert(ch+seq![] =~= ch);
    }
    f::agree(rows,|x:(w::Rows,A)|e::bit(votes(x).middle),|x:(w::Rows,A)|test(x.0));
    super::marginal(base,k,n,test);pop::integrate(h::laws(ws),test);super::mass(h::laws(ws),k,n);
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,A,J>(ws:h::Roster,p:o::Setup<P,B,C,G>,relay:b::Relay<G>,s:b::State<B,C,G>,
    fuel:nat,d:nat,caps:Seq<nat>,left:super::Kernel<A>,nl:nat,l:spec_fn((w::Rows,A))->n::Source<G>,
    right:super::Kernel<J>,nr:nat,r:spec_fn((w::Rows,J))->n::Source<G>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(ws))>0,
        h::valid::<N,_>(ws,seq![],b::driver::<D,_,_,_,_>(p,relay),s,fuel),
        normalized::priced::<N,_>(ws,seq![],b::driver::<D,_,_,_,_>(p,relay),s,fuel,d,caps),
        super::balanced(pop::rows(h::laws(ws)),left,nl),super::balanced(pop::rows(h::laws(ws)),right,nr),
    ensures ({
        let base=pop::rows(h::laws(ws));let a=super::paired(base,left);let b=super::paired(base,right);
        let v=ballots::<N,D,_,_,_,_,_>(ws,true,p,relay,s,fuel,l);let w=ballots::<N,D,_,_,_,_,_>(ws,false,p,relay,s,fuel,r);
        let al=f::weight(a);let ar=f::weight(b);
        &&& al==nl*support::mass(h::laws(ws)) && ar==nr*support::mass(h::laws(ws))
        &&& d*e::distance(e::ext(a,v)*ar,e::ext(b,w)*al)<=al*ar*prices::total(caps)+d*(e::cost(a,v)*ar+e::cost(b,w)*al)
    }),
{
    let z=b::driver::<D,_,_,_,_>(p,relay);let base=pop::rows(h::laws(ws));let a=super::paired(base,left);let b=super::paired(base,right);
    let v=ballots::<N,D,_,_,_,_,_>(ws,true,p,relay,s,fuel,l);let w=ballots::<N,D,_,_,_,_,_>(ws,false,p,relay,s,fuel,r);
    arm::<N,D,_,_,_,_,_>(ws,true,p,relay,s,fuel,left,nl,l);arm::<N,D,_,_,_,_,_>(ws,false,p,relay,s,fuel,right,nr,r);
    b::packet_fee::<N,D,_,_,_,_>(ws,p,relay,s,fuel,d,caps);
    let x=h::score::<N,_>(ws,seq![],z,s,fuel,true);let y=h::score::<N,_>(ws,seq![],z,s,fuel,false);
    let m=support::mass(h::laws(ws));let cap=prices::total(caps);let al=f::weight(a);let ar=f::weight(b);let n=nl*nr*m;
    assert(e::mid(a,v)*ar==x*n && e::mid(b,w)*al==y*n) by(nonlinear_arith)
        requires e::mid(a,v)==nl*x,e::mid(b,w)==nr*y,al==nl*m,ar==nr*m,n==nl*nr*m;
    super::scale(x,y,n);
    assert(d*(traffic::dist(x,y)*n)<=al*ar*cap) by(nonlinear_arith)
        requires d*traffic::dist(x,y)<=m*cap,al==nl*m,ar==nr*m,n==nl*nr*m;
    e::compose(a,b,v,w,d,al*ar*cap);
}
}
