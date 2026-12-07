//! Exterior cuts as scored byte sequences, with explicit admitted side observations.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,stream::Raw};
use roster::{noise,support,traffic,two,workers as w};
use crate::{actors,exterior as e,hybrid as h,machine as m,normalized,population as pop,prices,
    raw_application as j,raw_driver as r,raw_experiment as x,raw_history as hist,demand,wire_port::Read};
verus! {
pub open spec fn project(c:Option<e::Cut>)->Option<(r::Full,bool)>{
    match c{None=>None,Some((h,q))=>Some((r::full(h),q))}
}
pub proof fn bytes(k:Read,cut:usize,ask:usize,v:Vec<u8>)
    ensures r::event(hist::Event::Physical(hist::Physical{ticket:k,cut,demand:ask,returned:demand::RawRow::Bytes(v)}))
        ==r::Visible::Physical(k,cut,ask,r::Returned::Bytes(v@)),
{}
pub proof fn identity(h:hist::Full,q:bool)
    ensures project(Some((h,q))) == Some((r::full(h), q)),
{}
// A replay sees only original application rows; they retain their signals and private replies.
proof fn replay(a:hist::Full,b:hist::Full)
    requires r::full(a)==r::full(b),ensures hist::project(a)==hist::project(b),decreases a.len(),
{
    assert(r::full(a).len()==a.len() && r::full(b).len()==b.len());
    if a.len()>0{
        let x=a.last();let y=b.last();
        let i=a.len()-1;
        assert(r::full(a)[i].signal==x.signal && r::full(a)[i].private==x.private && r::full(a)[i].public==r::event(x.public));
        assert(r::full(b)[i].signal==y.signal && r::full(b)[i].private==y.private && r::full(b)[i].public==r::event(y.public));
        assert(r::event(x.public)==r::event(y.public));
        assert(r::full(a.drop_last()) =~= r::full(a).drop_last());
        assert(r::full(b.drop_last()) =~= r::full(b).drop_last());
        replay(a.drop_last(),b.drop_last());
        match (x.public,y.public){(hist::Event::Application(_),hist::Event::Application(_))=>{},_=>{}}
    }
}
pub proof fn same_score(p:actors::Config,z:r::Observer,a:hist::Full,b:hist::Full,q:bool)
    requires r::full(a)==r::full(b),
    ensures hist::score(p,r::lift(z),a,q).0==hist::score(p,r::lift(z),b,q).0,
{replay(a,b);}

// Both sides must supply a value even when the additional observation is unit.
pub type Side<Q>=(Option<Q>,Option<Q>);
pub open spec fn ballot<N:noise::Primitives,S:Raw,T,K,B,C,G,Q>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,out:e::Source<S,T,K,B,C>,side:Side<Q>)->e::Ballot{
    let src=j::source(p,out);let pkt=j::packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel);
    let old=e::ballot(src,pkt);let end=m::run(pkt.channels,pkt.driver,pkt.initial,pkt.fuel);
    let sc=match x::run(src.runtime,src.initial,src.ticks){Some((state,stop))=>Some((state.history,stop)),None=>None};
    let a=project(sc);let b=project((pkt.cut)(end));
    let missing=old.missing || side.0.is_none() || side.1.is_none();
    e::Ballot{missing,different:!missing && (a!=b || side.0!=side.1),vote_mismatch:false,..old}
}
pub proof fn admitted<N:noise::Primitives,S:Raw,T,K,B,C,G,Q>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,out:e::Source<S,T,K,B,C>,side:Side<Q>)
    ensures ({
        let b=ballot::<N,_,_,_,_,_,_,_>(s,row,bit,p,start,fuel,out,side);
        &&& e::loss(b)<=1 && (b.exterior!=b.middle ==> e::loss(b)==1)
        &&& (side.0.is_none() || side.1.is_none() || side.0!=side.1) ==> e::loss(b)==1
    }),
{
    let src=j::source(p,out);let pkt=j::packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel);
    let end=m::run(pkt.channels,pkt.driver,pkt.initial,pkt.fuel);
    let reached=x::run(src.runtime,src.initial,src.ticks);
    j::resolved(p,end);
    if let Some((state,stop))=reached{
        if let Some((hh,q))=j::cut(p,end){
            if r::full(state.history)==r::full(hh) && stop==q{same_score(p.base.config,p.observer,state.history,hh,q);}
        }
    }
}
pub proof fn refinement<N:noise::Primitives,S:Raw,T,K,B,C,G,Q>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,out:e::Source<S,T,K,B,C>,q:Q)
    ensures ({
        let src=j::source(p,out);let pkt=j::packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel);
        let old=e::ballot(src,pkt);let b=ballot::<N,_,_,_,_,_,_,_>(s,row,bit,p,start,fuel,out,(Some(q),Some(q)));
        let reached=x::run(src.runtime,src.initial,src.ticks);let end=m::run(pkt.channels,pkt.driver,pkt.initial,pkt.fuel);
        &&& e::loss(b)<=e::loss(old)
        &&& match (reached,(pkt.cut)(end)){(Some((state,stop)),Some((hh,hstop)))=>
            (e::loss(b)==0)==(r::full(state.history)==r::full(hh) && stop==hstop),_=>e::loss(b)==1}
    }),
{
    j::score_matches::<N,_,_,_,_,_,_>(s,row,bit,p,start,fuel,out);
}
pub open spec fn ballots<N:noise::Primitives,S:Raw,T,K,B,C,G,A,Q>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,out:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>,side:spec_fn((w::Rows,A))->Side<Q>)
    ->spec_fn((w::Rows,A))->e::Ballot{
    |x:(w::Rows,A)|ballot::<N,_,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,out(x),side(x))
}
pub proof fn arm<N:noise::Primitives,S:Raw,T,K,B,C,G,A,Q>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,k:j::Kernel<A>,n:nat,out:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>,side:spec_fn((w::Rows,A))->Side<Q>)
    requires j::balanced(pop::rows(h::laws(s)),k,n),
    ensures ({
        let rows=j::paired(pop::rows(h::laws(s)),k);let old=j::ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,out);
        let get=ballots::<N,_,_,_,_,_,_,_,_>(s,bit,p,start,fuel,out,side);
        &&& e::applicable(rows,get) && e::ext(rows,get)==e::ext(rows,old)
        &&& e::mid(rows,get)==n*h::score::<N,_>(s,seq![],r::driver(p),start,fuel,bit)
        &&& f::weight(rows)==n*support::mass(h::laws(s))
    }),
{
    let rows=j::paired(pop::rows(h::laws(s)),k);let old=j::ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,out);
    let get=ballots::<N,_,_,_,_,_,_,_,_>(s,bit,p,start,fuel,out,side);
    j::arm::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,k,n,out);
    f::agree(rows,|x:(w::Rows,A)|e::bit(get(x).exterior),|x:(w::Rows,A)|e::bit(old(x).exterior));
    f::agree(rows,|x:(w::Rows,A)|e::bit(get(x).middle),|x:(w::Rows,A)|e::bit(old(x).middle));
    assert forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies
        e::loss(get(rows[i].0))<=1 && (get(rows[i].0).exterior!=get(rows[i].0).middle ==> e::loss(get(rows[i].0))==1) by{
        let x=rows[i].0;admitted::<N,_,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,out(x),side(x));
    }
}
proof fn scale(a:nat,b:nat,n:nat)
    ensures e::distance(a*n,b*n)==traffic::dist(a,b)*n,
{
    if a>b{assert(a*n>=b*n && a*n-b*n==(a-b)*n) by(nonlinear_arith) requires a>b;}
    else{assert(b*n>=a*n && b*n-a*n==(b-a)*n) by(nonlinear_arith) requires b>=a;}
}
// The same policy, packet start, operands and fuel drive both arms. The source kernels
// and physical witnesses are separately supplied, and may disagree on any reached cut.
pub proof fn application<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J,Q>(
    s:h::Roster,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:j::Kernel<A>,nl:nat,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    lside:spec_fn((w::Rows,A))->Side<Q>,rside:spec_fn((w::Rows,J))->Side<Q>,
    right:j::Kernel<J>,nr:nat,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(s))>0,
        h::valid::<N,_>(s,seq![],r::driver(p),start,fuel),normalized::priced::<N,_>(s,seq![],r::driver(p),start,fuel,d,caps),
        j::balanced(pop::rows(h::laws(s)),left,nl),j::balanced(pop::rows(h::laws(s)),right,nr),
    ensures ({
        let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
        let a=ballots::<N,_,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout,lside);let b=ballots::<N,_,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout,rside);
        let al=f::weight(l);let ar=f::weight(rr);let cl=e::cost(l,a);let cr=e::cost(rr,b);
        &&& al==nl*support::mass(ws) && ar==nr*support::mass(ws)
        &&& d*e::distance(e::ext(l,a)*ar,e::ext(rr,b)*al) <= al*ar*prices::total(caps)+d*(cl*ar+cr*al)
    }),
{
    let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
    let a=ballots::<N,_,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout,lside);let b=ballots::<N,_,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout,rside);
    arm::<N,_,_,_,_,_,_,_,_>(s,true,p,start,fuel,left,nl,lout,lside);arm::<N,_,_,_,_,_,_,_,_>(s,false,p,start,fuel,right,nr,rout,rside);
    r::comparison::<N,_,_,_,_,_>(s,p,start,fuel,d,caps);
    let m=support::mass(ws);let fee=prices::total(caps);let al=f::weight(l);let ar=f::weight(rr);
    let v=h::score::<N,_>(s,seq![],r::driver(p),start,fuel,true);let w=h::score::<N,_>(s,seq![],r::driver(p),start,fuel,false);
    let n=nl*nr*m;
    assert(e::mid(l,a)*ar==v*n && e::mid(rr,b)*al==w*n) by(nonlinear_arith)
        requires e::mid(l,a)==nl*v,e::mid(rr,b)==nr*w,ar==nr*m,al==nl*m,n==nl*nr*m;
    scale(v,w,n);let gap=traffic::dist(v,w);
    assert(d*(gap*n)<=al*ar*fee) by(nonlinear_arith) requires d*gap<=m*fee,n==nl*nr*m,al==nl*m,ar==nr*m;
    e::compose(l,rr,a,b,d,al*ar*fee);
}
}
