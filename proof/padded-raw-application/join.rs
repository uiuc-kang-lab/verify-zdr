//! Couple each raw source with an original enrollment row and retain both exterior costs.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,stream::Raw};
use roster::{noise,support,traffic,two,workers as w};
use crate::{exterior as e,hybrid as h,machine as m,normalized,population as pop,prices,
    raw_driver as r,raw_experiment as x,raw_history as hist};
verus! {
pub type Law<A>=f::Law<A>;
pub type Kernel<A>=spec_fn(w::Rows)->Law<A>;

pub open spec fn attach<A>(u:w::Rows,w:nat,r:Law<A>)->Law<(w::Rows,A)> decreases r.len(){
    if r.len()==0{seq![]}else{attach(u,w,r.drop_last()).push(((u,r.last().0),w*r.last().1))}
}
pub open spec fn paired<A>(rows:Law<w::Rows>,k:Kernel<A>)->Law<(w::Rows,A)> decreases rows.len(){
    if rows.len()==0{seq![]}else{let(u,w)=rows.last();paired(rows.drop_last(),k)+attach(u,w,k(u))}
}
// Conditional effect/observation laws may vary by arm and row. Positive rows keep their
// enrolled multiplicity. A shared per-arm normalization is the only kernel constraint.
pub open spec fn balanced<A>(rows:Law<w::Rows>,k:Kernel<A>,n:nat)->bool{
    forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> f::weight(k(rows[j].0))==n
}
proof fn append<A>(xs:Law<A>,ys:Law<A>,test:spec_fn(A)->nat)
    ensures f::expectation(xs+ys,test)==f::expectation(xs,test)+f::expectation(ys,test),decreases ys.len(),
{
    if ys.len()>0{append(xs,ys.drop_last(),test);assert((xs+ys).drop_last() =~= xs+ys.drop_last());}
    else{assert(xs+ys =~= xs);}
}
proof fn fiber<A>(u:w::Rows,w:nat,r:Law<A>,test:w::Values)
    ensures f::expectation(attach(u,w,r),|x:(w::Rows,A)|test(x.0))==w*f::weight(r)*test(u),decreases r.len(),
{
    let f=|x:(w::Rows,A)|test(x.0);let a=attach(u,w,r);
    if r.len()>0{let p=r.drop_last();fiber(u,w,p,test);assert(a.drop_last() =~= attach(u,w,p));
        let c=r.last().1;let m=f::weight(p);let v=test(u);
        assert(w*m*v+w*c*v==w*(m+c)*v) by(nonlinear_arith);
    }else{assert(w*0nat*test(u)==0) by(nonlinear_arith);}
}
proof fn marginal<A>(rows:Law<w::Rows>,k:Kernel<A>,n:nat,test:w::Values)
    requires balanced(rows,k,n),
    ensures f::expectation(paired(rows,k),|x:(w::Rows,A)|test(x.0))==n*pop::weighted(rows,test),decreases rows.len(),
{
    if rows.len()>0{
        let pre=rows.drop_last();let(u,w)=rows.last();let r=k(u);let f=|x:(w::Rows,A)|test(x.0);
        assert forall|j:int|0<=j<pre.len() && (#[trigger] pre[j]).1>0 implies f::weight(k(pre[j].0))==n by{assert(pre[j]==rows[j]);}
        marginal(pre,k,n,test);fiber(u,w,r,test);append(paired(pre,k),attach(u,w,r),f);
        if w>0{assert(rows[rows.len()-1]==(u,w));assert(f::weight(k(u))==n);}
        let a=pop::weighted(pre,test);let v=test(u);let m=f::weight(r);
        assert(n*a+w*m*v==n*(a+w*v)) by(nonlinear_arith) requires w==0 || m==n;
    }else{assert(n*0nat==0) by(nonlinear_arith);}
}
pub proof fn mass<A>(ws:w::Workers,k:Kernel<A>,n:nat)
    requires balanced(pop::rows(ws),k,n),
    ensures f::weight(paired(pop::rows(ws),k))==n*support::mass(ws),
{
    let rows=pop::rows(ws);let g=|_:w::Rows|1nat;let v=|x:(w::Rows,A)|g(x.0);
    marginal(rows,k,n,g);f::constant(paired(rows,k),v,1);pop::integrate(ws,g);support::constant(ws,1);
}

pub open spec fn cut<T,K,B,C,G>(p:r::Setup<T,K,B,C,G>,u:r::State<T,B,K,C,G>)->Option<e::Cut>{
    if u.problem.is_some(){None}else{Some((u.history,u.tape.len()>0 && hist::turn(r::lift(p.observer),u.history).0.is_none()))}
}
pub proof fn resolved<T,K,B,C,G>(p:r::Setup<T,K,B,C,G>,u:r::State<T,B,K,C,G>)
    ensures cut(p,u).is_none()==u.problem.is_some(),
        cut(p,u) matches Some((h,stop)) ==> r::vote(p,u)==hist::score(p.base.config,r::lift(p.observer),h,stop).0,
{}
pub open spec fn packet<N:noise::Primitives,T,K,B,C,G>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat)
    ->e::Packet<r::State<T,B,K,C,G>>{
    let ch=h::channels::<N>(s,row,bit);
    e::Packet{channels:ch,driver:r::driver(p),initial:m::initial(start,ch.len()),fuel,cut:|u|cut(p,u)}
}
pub open spec fn source<S:Raw,T,K,B,C,G>(p:r::Setup<T,K,B,C,G>,a:e::Source<S,T,K,B,C>)->e::Source<S,T,K,B,C>{
    e::Source{runtime:x::Runtime{observer:r::lift(p.observer),config:p.base.config,..a.runtime},..a}
}
pub open spec fn ballots<N:noise::Primitives,S:Raw,T,K,B,C,G,A>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,
    outside:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>)->spec_fn((w::Rows,A))->e::Ballot{
    |x:(w::Rows,A)|e::ballot(source(p,outside(x)),packet::<N,_,_,_,_,_>(s,x.0,bit,p,start,fuel))
}
pub open spec fn exterior_cost<A>(rows:Law<A>,get:spec_fn(A)->e::Ballot)->nat {
    f::expectation(rows,|x:A|{let v=get(x);if v.missing || v.different{1nat}else{0nat}})
}
pub proof fn score_matches<N:noise::Primitives,S:Raw,T,K,B,C,G>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,a:e::Source<S,T,K,B,C>)
    ensures ({
        let b=e::ballot(source(p,a),packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel));
        &&& !b.vote_mismatch
        &&& e::loss(b)==(if b.missing || b.different{1nat}else{0nat})
    }),
{
    let q=packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel);
    let end=m::run(q.channels,q.driver,q.initial,q.fuel);resolved(p,end);
    let src=source(p,a);let reached=x::run(src.runtime,src.initial,src.ticks);
    if let Some((t,stopped))=reached{
        if cut(p,end)==Some((t.history,stopped)){
            assert(x::evaluate(src.runtime,src.initial,src.ticks)==Some(hist::score(p.base.config,r::lift(p.observer),t.history,stopped)));
        }
    }
}

pub proof fn row_vote<N:noise::Primitives,S:Raw,T,K,B,C,G>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,a:e::Source<S,T,K,B,C>)
    ensures e::bit(e::ballot(source(p,a),packet::<N,_,_,_,_,_>(s,row,bit,p,start,fuel)).middle)==
        h::vote(h::channels::<N>(s,row,bit)+seq![],r::driver(p),start,fuel),
{assert(h::channels::<N>(s,row,bit)+seq![] =~= h::channels::<N>(s,row,bit));}

pub proof fn arm<N:noise::Primitives,S:Raw,T,K,B,C,G,A>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,
    k:Kernel<A>,n:nat,outside:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>)
    requires balanced(pop::rows(h::laws(s)),k,n),
    ensures ({
        let rows=paired(pop::rows(h::laws(s)),k);let get=ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,outside);
        &&& e::cost(rows,get)==exterior_cost(rows,get)
        &&& e::applicable(rows,get)
        &&& e::mid(rows,get)==n*h::score::<N,_>(s,seq![],r::driver(p),start,fuel,bit)
        &&& f::weight(rows)==n*support::mass(h::laws(s))
    }),
{
    let ws=h::laws(s);let base=pop::rows(ws);let rows=paired(base,k);let get=ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,outside);
    let test=|u:w::Rows|h::vote(h::channels::<N>(s,u,bit)+seq![],r::driver(p),start,fuel);
    let src=|x:(w::Rows,A)|source(p,outside(x));let pair=|x:(w::Rows,A)|packet::<N,_,_,_,_,_>(s,x.0,bit,p,start,fuel);
    e::admissible(rows,src,pair);assert(get =~= (|x:(w::Rows,A)|e::ballot(src(x),pair(x))));
    assert forall|x:(w::Rows,A)| #[trigger] e::bit(get(x).middle)==test(x.0) by{row_vote::<N,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,outside(x));}
    f::agree(rows,|x:(w::Rows,A)|e::bit(get(x).middle),|x:(w::Rows,A)|test(x.0));
    let fail=|x:(w::Rows,A)|{let v=get(x);if v.missing || v.different{1nat}else{0nat}};
    assert forall|x:(w::Rows,A)| #[trigger] e::loss(get(x))==fail(x) by{score_matches::<N,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,outside(x));}
    f::agree(rows,|x:(w::Rows,A)|e::loss(get(x)),fail);
    marginal(base,k,n,test);pop::integrate(ws,test);mass(ws,k,n);
}
proof fn scale(a:nat,b:nat,n:nat)
    ensures e::distance(a*n,b*n)==traffic::dist(a,b)*n,
{
    if a>b{assert(a*n>=b*n && a*n-b*n==(a-b)*n) by(nonlinear_arith) requires a>b;}
    else{assert(b*n>=a*n && b*n-a*n==(b-a)*n) by(nonlinear_arith) requires b>=a;}
}
// The same policy, packet start, operands and fuel drive both arms. The source kernels
// and physical witnesses are separately supplied, and may disagree on any reached cut.
pub proof fn application<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    s:h::Roster,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:Kernel<A>,nl:nat,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    right:Kernel<J>,nr:nat,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(s))>0,
        h::valid::<N,_>(s,seq![],r::driver(p),start,fuel),normalized::priced::<N,_>(s,seq![],r::driver(p),start,fuel,d,caps),
        balanced(pop::rows(h::laws(s)),left,nl),balanced(pop::rows(h::laws(s)),right,nr),
    ensures ({
        let ws=h::laws(s);let rows=pop::rows(ws);let l=paired(rows,left);let rr=paired(rows,right);
        let a=ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout);let b=ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout);
        let al=f::weight(l);let ar=f::weight(rr);let cl=exterior_cost(l,a);let cr=exterior_cost(rr,b);
        &&& al==nl*support::mass(ws) && ar==nr*support::mass(ws)
        &&& d*e::distance(e::ext(l,a)*ar,e::ext(rr,b)*al) <= al*ar*prices::total(caps)+d*(cl*ar+cr*al)
    }),
{
    let ws=h::laws(s);let rows=pop::rows(ws);let l=paired(rows,left);let rr=paired(rows,right);
    let a=ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout);let b=ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout);
    arm::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,left,nl,lout);arm::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,right,nr,rout);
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
