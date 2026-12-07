//! Select a raw application continuation using the stopped, timed issuer history.
use vstd::prelude::*;
use confined_boundary::{effects,offer,finite_oracle as f,stream::Raw};
use roster::{noise,support,two,workers as w};
use crate::{exterior as e,hybrid as h,normalized,population as pop,prices,
            raw_application as raw,raw_driver as r,timed_issuer as t};
verus! {

// Counts retain both exterior denominators. The fee uses their product and
// the primitive price denominator, exactly as in raw_application::application.
pub struct Fiber {
    pub left:nat, pub right:nat, pub lm:nat, pub rm:nat, pub fee:nat,
}
pub open spec fn valid(v:Fiber,d:nat)->bool {
    v.left<=v.lm && v.right<=v.rm &&
    d*e::distance(v.left*v.rm,v.right*v.lm)<=v.fee
}
pub open spec fn packet_fiber<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    s:h::Roster,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:raw::Kernel<A>,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    right:raw::Kernel<J>,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)->Fiber
{
    let rows=pop::rows(h::laws(s)); let l=raw::paired(rows,left); let rr=raw::paired(rows,right);
    let a=raw::ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout);
    let b=raw::ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout);
    let lm=f::weight(l); let rm=f::weight(rr);
    Fiber{left:e::ext(l,a),right:e::ext(rr,b),lm,rm,
          fee:lm*rm*prices::total(caps)+d*(raw::exterior_cost(l,a)*rm+raw::exterior_cost(rr,b)*lm)}
}
proof fn count_bound<U>(rows:f::Law<U>,get:spec_fn(U)->e::Ballot)
    ensures e::ext(rows,get)<=f::weight(rows),decreases rows.len(),
{
    if rows.len()>0 {
        count_bound(rows.drop_last(),get);
        let (u,m)=rows.last(); let v=e::bit(get(u).exterior);
        assert(m*v<=m) by(nonlinear_arith) requires v<=1;
    }
}
pub proof fn certified_fiber<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    s:h::Roster,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:raw::Kernel<A>,nl:nat,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    right:raw::Kernel<J>,nr:nat,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(s))>0,
        h::valid::<N,_>(s,seq![],r::driver(p),start,fuel),
        normalized::priced::<N,_>(s,seq![],r::driver(p),start,fuel,d,caps),
        raw::balanced(pop::rows(h::laws(s)),left,nl),raw::balanced(pop::rows(h::laws(s)),right,nr),
    ensures ({
        let v=packet_fiber::<N,_,_,_,_,_,_,_,_,_>(s,p,start,fuel,d,caps,left,lout,right,rout);
        &&& valid(v,d) && v.lm>0 && v.rm>0
        &&& v.lm==nl*support::mass(h::laws(s)) && v.rm==nr*support::mass(h::laws(s))
    }),
{
    raw::application::<N,_,_,_,_,_,_,_,_,_>(s,p,start,fuel,d,caps,left,nl,lout,right,nr,rout);
    let rows=pop::rows(h::laws(s));
    count_bound(raw::paired(rows,left),raw::ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,lout));
    count_bound(raw::paired(rows,right),raw::ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,rout));
    assert(nl*support::mass(h::laws(s))>0 && nr*support::mass(h::laws(s))>0) by(nonlinear_arith)
        requires nl>0,nr>0,support::mass(h::laws(s))>0;
}

pub enum Next { Stop(bool), Application(Fiber,nat) }


// z rescales each conditional law to the same finite denominator M.
// M can be any common multiple of the positive products reached by the policy.
pub open spec fn admitted(c:Next,m:nat,d:nat)->bool {
    match c { Next::Stop(_)=>true, Next::Application(v,z)=>valid(v,d) && z*v.lm*v.rm==m }
}
pub open spec fn count(c:Next,m:nat,left:bool)->nat {
    match c { Next::Stop(yes)=>if yes {m}else{0},
        Next::Application(v,z)=>if left {z*v.left*v.rm}else{z*v.right*v.lm} }
}
pub open spec fn charge(c:Next)->nat {
    match c { Next::Stop(_)=>0,Next::Application(v,z)=>z*v.fee }
}
pub proof fn continuation(c:Next,m:nat,d:nat)
    requires admitted(c,m,d),
    ensures count(c,m,true)<=m && count(c,m,false)<=m,
        d*count(c,m,true)<=d*count(c,m,false)+charge(c),
        d*count(c,m,false)<=d*count(c,m,true)+charge(c),
{
    if let Next::Application(v,z)=c {
        let l=v.left*v.rm; let r=v.right*v.lm; let w=v.lm*v.rm;
        assert(l<=w && r<=w) by(nonlinear_arith) requires v.left<=v.lm,v.right<=v.rm,l==v.left*v.rm,r==v.right*v.lm,w==v.lm*v.rm;
        assert(d*l<=d*r+v.fee && d*r<=d*l+v.fee) by(nonlinear_arith)
            requires d*e::distance(l,r)<=v.fee,e::distance(l,r)==if l>r {(l-r) as nat}else{(r-l) as nat};
        assert(count(c,m,true)==z*l && count(c,m,false)==z*r) by(nonlinear_arith)
            requires count(c,m,true)==z*v.left*v.rm,count(c,m,false)==z*v.right*v.lm,l==v.left*v.rm,r==v.right*v.lm;
        assert(z*l<=m && z*r<=m && d*(z*l)<=d*(z*r)+z*v.fee && d*(z*r)<=d*(z*l)+z*v.fee)
            by(nonlinear_arith) requires l<=w,r<=w,m==z*v.lm*v.rm,w==v.lm*v.rm,d*l<=d*r+v.fee,d*r<=d*l+v.fee;
    }
}

// A public decision can stop with either vote or name the journal entry for
// handoff. A pending poll or an unavailable result cannot supply evidence.
pub struct Handoff { pub seat:nat,pub issued:nat,pub offer:nat,pub first:nat,pub second:nat }
pub enum Decision { Stop(bool), Resume(Handoff,bool) }
pub type Decide=spec_fn(t::TimedHistory)->Decision;
pub type Conditional=spec_fn(t::TimedPair,t::TimedHistory)->(Fiber,nat);
pub open spec fn addressed(h:t::TimedHistory,idx:nat,seat:nat,phase:u8)->bool {
    idx<h.len() && h[idx as int].1==t::Command::Poll(seat) &&
    h[idx as int].3.len()>0 && h[idx as int].3[0]==phase
}
// Each selected return sample has a phase tag followed by the original wire frame.
pub open spec fn open_frame(h:t::TimedHistory,idx:nat)->Seq<u8> { h[idx as int].3.skip(5) }
pub open spec fn handoff(h:t::TimedHistory,x:Handoff)->bool {
    let i=x.issued as int;
    let events=h[i].2;
    let raw=open_frame(h,x.offer); let claim=events[0].1.claim;
    &&& x.issued<x.offer<x.first<x.second<h.len()
    &&& events.len()==1 && events[0].0==x.seat
    &&& events[0].1.op==t::VisibleOperation::Evidence(raw.skip(176))
    &&& addressed(h,x.offer,x.seat,1) && addressed(h,x.first,x.seat,2) && addressed(h,x.second,x.seat,3)
    &&& h[x.offer as int].3.skip(1)==effects::frame(raw) && offer::valid(raw)
    &&& claim.key@==raw.subrange(4,36) && claim.request==offer::word(raw,164) && claim.response==offer::word(raw,168)
    &&& forall|j:int|0<=j<4 ==> #[trigger] claim.deployment@[j]@==raw.subrange(36+32*j,68+32*j)
    &&& open_frame(h,x.first).len()==48 && h[x.first as int].3.skip(1)==effects::frame(open_frame(h,x.first))
    &&& open_frame(h,x.second).len()==48 && h[x.second as int].3.skip(1)==effects::frame(open_frame(h,x.second))
    &&& forall|j:int|i<j<h.len() ==> !(#[trigger] h[j].1 matches t::Command::Grant(k,_) && k==x.seat)
}
pub open spec fn select(p:t::TimedPair,h:t::TimedHistory,k:Decide,laws:Conditional)->Next {
    match k(h) {
        Decision::Stop(v)=>Next::Stop(v),
        Decision::Resume(x,v)=>if handoff(h,x){
            let (fiber,z)=laws(p,h); Next::Application(fiber,z)
        }else{Next::Stop(v)},
    }
}

pub proof fn flight_cut(p:t::TimedPair,h:t::TimedHistory,k:Decide,laws:Conditional,x:Handoff,v:bool)
    requires k(h)==Decision::Resume(x,v),
        x.second>=h.len() || x.first>=h.len() || x.issued>=h.len() ||
        h[x.first as int].3.len()!=53 || h[x.second as int].3.len()!=53 ||
        h[x.first as int].1!=t::Command::Poll(x.seat) || h[x.second as int].1!=t::Command::Poll(x.seat) ||
        !addressed(h,x.offer,x.seat,1) ||
        (exists|j:int|x.issued<j<h.len() && (#[trigger] h[j].1 matches t::Command::Grant(i,_) && i==x.seat)),
    ensures select(p,h,k,laws)==Next::Stop(v),
{
    if handoff(h,x) {
        assert(offer::word_bytes(48).len()==4);
        assert(effects::frame(open_frame(h,x.first)).len()==52);
        assert(effects::frame(open_frame(h,x.second)).len()==52);
        assert(h[x.first as int].3.len()==53 && h[x.second as int].3.len()==53);
        if exists|j:int|x.issued<j<h.len() && (#[trigger] h[j].1 matches t::Command::Grant(i,_) && i==x.seat) {
            let j=choose|j:int|x.issued<j<h.len() && (#[trigger] h[j].1 matches t::Command::Grant(i,_) && i==x.seat);
            assert(!(h[j].1 matches t::Command::Grant(i,_) && i==x.seat));
        }
        assert(false);
    }
}
pub struct Trial {
    pub issuer:t::TimedPair, pub enrolled:bool,
    // Actual conditional accepting counts on the common denominator. This
    // retains unsupported and mismatched runs at their original mass.
    pub actual_left:nat,pub actual_right:nat,
}
pub struct Experiment<A> {
    pub setup:A,pub initial:t::TimedState,pub fuel:nat,pub controller:t::TimedController,
    pub decide:Decide,pub laws:Conditional,pub units:nat,pub price_denominator:nat,
}
pub open spec fn selected<A>(g:Experiment<A>,p:t::TimedPair,is_left:bool)->Next {
    let world=if is_left{p.left}else{p.right};
    let h=t::timed_run(g.setup,!is_left,g.initial,g.fuel,g.controller,world).history;
    select(p,h,g.decide,g.laws)
}
pub open spec fn diverges<A>(g:Experiment<A>,p:t::TimedPair)->bool {
    t::first_difference(g.setup,g.initial,g.fuel,g.controller,p.left,p.right).is_some()
}
pub open spec fn fits<A>(g:Experiment<A>,row:Trial)->bool {
    let p=row.issuer;
    &&& row.actual_left<=g.units && row.actual_right<=g.units
    &&& row.enrolled ==> ({
        &&& t::supported(p.left) && t::supported(p.right)
        &&& row.actual_left==count(selected(g,p,true),g.units,true)
        &&& row.actual_right==count(selected(g,p,false),g.units,false)
        &&& !diverges(g,p) ==> admitted(selected(g,p,true),g.units,g.price_denominator)
    })
}
pub open spec fn fee<A>(g:Experiment<A>,row:Trial)->nat {
    if !row.enrolled || diverges(g,row.issuer) {g.price_denominator*g.units}
    else {charge(selected(g,row.issuer,true))}
}
pub proof fn one<A>(g:Experiment<A>,row:Trial)
    requires g.initial.rows.len()==g.initial.grants.len(),fits(g,row),
    ensures ({
        let d=g.price_denominator;let c=fee(g,row);
        d*row.actual_left<=d*row.actual_right+c && d*row.actual_right<=d*row.actual_left+c
    }),
{
    let d=g.price_denominator;let m=g.units;let p=row.issuer;
    if row.enrolled && !diverges(g,p) {
        t::stopped_timing(g.setup,g.initial,g.fuel,g.controller,p.left,p.right);
        continuation(selected(g,p,true),m,d);
    } else {
        assert(d*row.actual_left<=d*m && d*row.actual_right<=d*m) by(nonlinear_arith)
            requires row.actual_left<=m,row.actual_right<=m;
    }
}
pub open spec fn integrate(rows:Seq<Trial>,value:spec_fn(Trial)->nat)->nat
    decreases rows.len(),
{
    if rows.len()==0{0}else{integrate(rows.drop_last(),value)+rows.last().issuer.weight*value(rows.last())}
}
pub proof fn stopped_application<A>(g:Experiment<A>,rows:Seq<Trial>)
    requires g.units>0,g.price_denominator>0,g.initial.rows.len()==g.initial.grants.len(),
        forall|i:int|0<=i<rows.len() ==> fits(g,#[trigger] rows[i]),
    ensures ({
        let l=integrate(rows,|p:Trial|p.actual_left); let r=integrate(rows,|p:Trial|p.actual_right);
        let c=integrate(rows,|p:Trial|fee(g,p));
        g.price_denominator*e::distance(l,r)<=c
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last();let row=rows.last();assert(row==rows[rows.len()-1]);
        assert forall|i:int|0<=i<pre.len() implies fits(g,#[trigger] pre[i]) by {assert(pre[i]==rows[i]);}
        stopped_application(g,pre);one(g,row);
        let l=integrate(pre,|p:Trial|p.actual_left);let r=integrate(pre,|p:Trial|p.actual_right);
        let c=integrate(pre,|p:Trial|fee(g,p));let d=g.price_denominator;
        let x=row.actual_left;let y=row.actual_right;let w=row.issuer.weight;let f=fee(g,row);
        assert(d*e::distance(l,r)<=c);
        assert(d*x<=d*y+f && d*y<=d*x+f);
        assert(d*l<=d*r+c && d*r<=d*l+c) by(nonlinear_arith)
            requires d*e::distance(l,r)<=c,e::distance(l,r)==if l>r {(l-r) as nat}else{(r-l) as nat};
        assert(d*(l+w*x)<=d*(r+w*y)+c+w*f && d*(r+w*y)<=d*(l+w*x)+c+w*f)
            by(nonlinear_arith) requires d*l<=d*r+c,d*r<=d*l+c,d*x<=d*y+f,d*y<=d*x+f;
        let ll=l+w*x;let rr=r+w*y;
        assert(integrate(rows,|p:Trial|p.actual_left)==ll);
        assert(integrate(rows,|p:Trial|p.actual_right)==rr);
        assert(integrate(rows,|p:Trial|fee(g,p))==c+w*f);
        assert(d*ll<=d*rr+c+w*f && d*rr<=d*ll+c+w*f);
        assert(d*e::distance(ll,rr)<=c+w*f) by(nonlinear_arith)
            requires d*ll<=d*rr+c+w*f,d*rr<=d*ll+c+w*f,
                e::distance(ll,rr)==if ll>rr {(ll-rr) as nat}else{(rr-ll) as nat};
        assert(d*e::distance(ll,rr)<=c+w*f);
    } else {
        assert(integrate(rows,|p:Trial|p.actual_left)==0 && integrate(rows,|p:Trial|p.actual_right)==0);
        assert(e::distance(0,0)==0);
        assert(g.price_denominator*0nat==0) by(nonlinear_arith);
    }
}

#[verifier::reject_recursive_types(SL)]
#[verifier::reject_recursive_types(SR)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(J)]
pub struct Inputs<SL:Raw,SR:Raw,T,K,B,C,G,A,J>{
    pub roster:h::Roster,pub setup:r::Setup<T,K,B,C,G>,pub start:r::State<T,B,K,C,G>,pub fuel:nat,
    pub caps:Seq<nat>,pub left:raw::Kernel<A>,pub nl:nat,pub right:raw::Kernel<J>,pub nr:nat,
    pub lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,pub rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>,
    pub scale:nat,
}
pub open spec fn premises<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    u:Inputs<SL,SR,T,K,B,C,G,A,J>,m:nat,d:nat)->bool
{
    let s=u.roster; let p=u.setup; let ws=h::laws(s); let n=support::mass(ws);
    &&& d>0 && two::scale()>0 && u.nl>0 && u.nr>0 && n>0
    &&& h::valid::<N,_>(s,seq![],r::driver(p),u.start,u.fuel)
    &&& normalized::priced::<N,_>(s,seq![],r::driver(p),u.start,u.fuel,d,u.caps)
    &&& raw::balanced(pop::rows(ws),u.left,u.nl) && raw::balanced(pop::rows(ws),u.right,u.nr)
    &&& u.scale*(u.nl*n)*(u.nr*n)==m
}
pub open spec fn derive<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    u:Inputs<SL,SR,T,K,B,C,G,A,J>,d:nat)->(Fiber,nat)
{
    (packet_fiber::<N,_,_,_,_,_,_,_,_,_>(u.roster,u.setup,u.start,u.fuel,d,u.caps,u.left,u.lout,u.right,u.rout),u.scale)
}
pub type Factory<SL,SR,T,K,B,C,G,A,J>=spec_fn(t::TimedPair,t::TimedHistory)->Inputs<SL,SR,T,K,B,C,G,A,J>;
pub open spec fn uses_application(h:t::TimedHistory,k:Decide)->bool {
    match k(h) {Decision::Resume(x,_)=>handoff(h,x),Decision::Stop(_)=>false}
}
pub proof fn terminated_early(p:t::TimedPair,h:t::TimedHistory,k:Decide,laws:Conditional)
    requires !uses_application(h,k),
    ensures select(p,h,k,laws) is Stop && charge(select(p,h,k,laws))==0,
            forall|other:Conditional| #[trigger] select(p,h,k,other)==select(p,h,k,laws),
{
    match k(h) {Decision::Resume(_,_)=>{},Decision::Stop(_)=>{}}
}
pub open spec fn real_history<P>(g:Experiment<P>,p:t::TimedPair)->t::TimedHistory {
    t::timed_run(g.setup,false,g.initial,g.fuel,g.controller,p.left).history
}
// No application fee or primitive premise is required for an earlier stop.
// For a matched handoff the actual raw theorem supplies the conditional fee.
pub proof fn concrete_application<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J,P>(
    g:Experiment<P>,rows:Seq<Trial>,factory:Factory<SL,SR,T,K,B,C,G,A,J>)
    requires g.units>0,g.price_denominator>0,g.initial.rows.len()==g.initial.grants.len(),
        g.laws==(|p:t::TimedPair,h:t::TimedHistory|derive::<N,_,_,_,_,_,_,_,_,_>(factory(p,h),g.price_denominator)),
        forall|i:int|0<=i<rows.len() ==> ({
            let row=#[trigger] rows[i];let p=row.issuer;let h=real_history(g,p);
            &&& row.actual_left<=g.units && row.actual_right<=g.units
            &&& row.enrolled ==> ({
                &&& t::supported(p.left) && t::supported(p.right)
                &&& row.actual_left==count(selected(g,p,true),g.units,true)
                &&& row.actual_right==count(selected(g,p,false),g.units,false)
                &&& !diverges(g,p) && uses_application(h,g.decide) ==>
                        premises::<N,_,_,_,_,_,_,_,_,_>(factory(p,h),g.units,g.price_denominator)
            })
        }),
    ensures ({
        let l=integrate(rows,|p:Trial|p.actual_left); let r=integrate(rows,|p:Trial|p.actual_right);
        g.price_denominator*e::distance(l,r)<=integrate(rows,|p:Trial|fee(g,p))
    }),
{
    assert forall|i:int|0<=i<rows.len() implies fits(g,#[trigger] rows[i]) by {
        let row=rows[i];let p=row.issuer;let h=real_history(g,p);
        if row.enrolled && !diverges(g,p) {
            if uses_application(h,g.decide) {
                let u=factory(p,h);
                certified_fiber::<N,_,_,_,_,_,_,_,_,_>(u.roster,u.setup,u.start,u.fuel,g.price_denominator,
                    u.caps,u.left,u.nl,u.lout,u.right,u.nr,u.rout);
                assert((g.laws)(p,h)==derive::<N,_,_,_,_,_,_,_,_,_>(u,g.price_denominator));
            } else {terminated_early(p,h,g.decide,g.laws);}
        }
    }
    stopped_application(g,rows);
}
}
