//! Reached bit-sensitive traffic in the hybrid for the feedback-aware application.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,stream::Raw};
use roster::{continuation,noise,product::rows as rows,support,traffic,two,workers as w};
use crate::{exterior as e,feedback as fb,hybrid as h,machine as m,population as pop,
    raw_application as j,raw_driver as raw,tester};
verus! {
// Only a phase-valid send with a present operand differing across bits can distinguish.
pub open spec fn changed<S>(focus:nat,s:m::State<S>,cmd:m::Command)->bool{
    match cmd{m::Command::Submit(i,dir,Some(op))=>i==focus && i<s.phases.len()
        && m::ready(s.phases[i as int],dir) && op.operand(true)!=op.operand(false),_=>false}
}
pub open spec fn reached<S>(cs:Seq<m::Channel>,focus:nat,z:m::Driver<S>,s:m::State<S>,fuel:nat)->bool decreases fuel{
    fuel>0 && match (z.choose)(s.local){None=>false,Some(cmd)=>
        changed(focus,s,cmd) || reached(cs,focus,z,m::step(cs,z,s,cmd),(fuel-1) as nat)}
}
pub open spec fn switch(cs:Seq<m::Channel>,focus:nat)->Seq<m::Channel>{
    cs.update(focus as int,m::Channel{bit:!cs[focus as int].bit,..cs[focus as int]})
}
pub proof fn shared<S>(cs:Seq<m::Channel>,focus:nat,z:m::Driver<S>,s:m::State<S>,cmd:m::Command)
    requires focus<cs.len(),!changed(focus,s,cmd),
    ensures m::step(cs,z,s,cmd)==m::step(switch(cs,focus),z,s,cmd),
{
    let alt=switch(cs,focus);
    match cmd{
        m::Command::Launch(i)=>{if i<cs.len(){assert(cs[i as int].state==alt[i as int].state);}},
        m::Command::Submit(i,dir,op)=>{
            if i<cs.len() && i<s.phases.len() && m::ready(s.phases[i as int],dir){
                if i==focus{if let Some(msg)=op{assert(msg.operand(true)==msg.operand(false));}
                    assert(m::seal(cs[i as int],dir,op)==m::seal(alt[i as int],dir,op));
                }else{assert(cs[i as int]==alt[i as int]);}
            }
        },_=>{}
    }
}
pub proof fn coupled<S>(cs:Seq<m::Channel>,focus:nat,z:m::Driver<S>,s:m::State<S>,fuel:nat)
    requires focus<cs.len(),
    ensures reached(cs,focus,z,s,fuel)==reached(switch(cs,focus),focus,z,s,fuel),
        !reached(cs,focus,z,s,fuel) ==> m::run(cs,z,s,fuel)==m::run(switch(cs,focus),z,s,fuel),
    decreases fuel,
{
    if fuel>0{if let Some(cmd)=(z.choose)(s.local){if !changed(focus,s,cmd){
        shared(cs,focus,z,s,cmd);coupled(cs,focus,z,m::step(cs,z,s,cmd),(fuel-1) as nat);
    }}}
}
pub open spec fn channels<N:noise::Primitives>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,u:w::Rows,j:nat,bit:bool)->Seq<m::Channel>{
    h::channels::<N>(pre,u,true).push(tester::channel::<N>(last,j,bit))+after
}
pub open spec fn hit<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,j:nat)->nat{
    let cs=channels::<N>(pre,last,after,u,j,false);
    w::value(reached(cs,h::channels::<N>(pre,u,true).len(),z,m::initial(initial,cs.len()),fuel))
}
pub proof fn point<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,j:nat)
    ensures traffic::dist(h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,true),
        h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,false))<=hit::<N,S>(pre,last,after,z,initial,fuel,u,j),
{
    let before=h::channels::<N>(pre,u,true);let focus=before.len();let l=channels::<N>(pre,last,after,u,j,false);
    let r=channels::<N>(pre,last,after,u,j,true);let start=m::initial(initial,l.len());
    assert(switch(l,focus) =~= r) by{assert forall|i:int|0<=i<l.len() implies #[trigger] switch(l,focus)[i]==r[i] by{
        if i<focus{assert(l[i]==before[i] && r[i]==before[i]);}
        else if i>focus{assert(l[i]==after[i-focus-1] && r[i]==after[i-focus-1]);}
    }}
    coupled(l,focus,z,start,fuel);
    if !reached(l,focus,z,start,fuel){assert(h::vote(l,z,initial,fuel)==h::vote(r,z,initial,fuel));}
}
pub open spec fn hits<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows)->nat{
    rows::sum(last.start.law,|j:nat|hit::<N,S>(pre,last,after,z,initial,fuel,u,j))
}
pub open spec fn col<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,bit:bool)->nat{
    rows::sum(last.start.law,|j:nat|h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,bit))
}
proof fn reach_bound<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows)
    ensures traffic::dist(col::<N,S>(pre,last,after,z,initial,fuel,u,false),col::<N,S>(pre,last,after,z,initial,fuel,u,true))
        <=hits::<N,S>(pre,last,after,z,initial,fuel,u),
{
    let p=last.start.law;let a=|j:nat|h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,false);
    let b=|j:nat|h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,true);
    let q=|j:nat|hit::<N,S>(pre,last,after,z,initial,fuel,u,j);
    assert forall|j:nat|h::active(p,j) implies traffic::dist(1*a(j),1*b(j))<=#[trigger] q(j) by{
        point::<N,S>(pre,last,after,z,initial,fuel,u,j);
        assert(traffic::dist(a(j),b(j))==traffic::dist(b(j),a(j)));
    }
    h::collect(p,a,b,q,1);
}
pub open spec fn minimum(a:nat,b:nat)->nat{if a<b{a}else{b}}
pub open spec fn term<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,d:nat,cap:nat)->nat{
    minimum(d*hits::<N,S>(pre,last,after,z,initial,fuel,u),support::worker_mass(last.start.law)*cap)
}
// A small reach mass suffices even if no primitive price or admissibility is available here.
pub open spec fn covered<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,d:nat,cap:nat)->bool{
    let m=support::worker_mass(last.start.law);let policy=tester::policy(last,h::outside(h::channels::<N>(pre,u,true),after),z,initial,fuel);
    d*hits::<N,S>(pre,last,after,z,initial,fuel,u)<=m*cap ||
        (two::valid::<N>(last.start,policy) && d*two::fee::<N>(last.start,policy)<=two::scale()*m*cap)
}
pub proof fn bounded<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,d:nat,cap:nat)
    requires two::scale()>0,covered::<N,S>(pre,last,after,z,initial,fuel,u,d,cap),
    ensures traffic::dist(d*col::<N,S>(pre,last,after,z,initial,fuel,u,false),d*col::<N,S>(pre,last,after,z,initial,fuel,u,true))
        <=term::<N,S>(pre,last,after,z,initial,fuel,u,d,cap),
{
    hide(h::point);hide(h::channels);hide(h::vote);hide(h::outside);hide(tester::policy);
    hide(two::fee);hide(two::valid);hide(two::scale);hide(support::worker_mass);hide(rows::sum);hide(hits);
    let a=col::<N,S>(pre,last,after,z,initial,fuel,u,false);let b=col::<N,S>(pre,last,after,z,initial,fuel,u,true);
    let mass=hits::<N,S>(pre,last,after,z,initial,fuel,u);let limit=support::worker_mass(last.start.law)*cap;
    reach_bound::<N,S>(pre,last,after,z,initial,fuel,u);
    continuation::scaled(a,b,d);
    assert(d*traffic::dist(a,b)<=d*mass) by(nonlinear_arith) requires traffic::dist(a,b)<=mass;
    if d*mass>limit{
        let policy=tester::policy(last,h::outside(h::channels::<N>(pre,u,true),after),z,initial,fuel);let fee=two::fee::<N>(last.start,policy);
        let k=two::scale();let m=support::worker_mass(last.start.law);
        assert(k*m*cap==k*limit) by(nonlinear_arith) requires limit==m*cap;
        assert(two::valid::<N>(last.start,policy) && d*fee<=k*limit);
        h::challenge::<N,S>(pre,last,after,z,initial,fuel,u);continuation::scaled(a,b,k);
        assert(traffic::dist(k*a,k*b)<=fee);
        assert(d*traffic::dist(a,b)<=limit) by(nonlinear_arith) requires k>0,k*traffic::dist(a,b)<=fee,d*fee<=k*limit;
    }
}
pub open spec fn qualified<N:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)->bool decreases s.len(){
    caps.len()==s.len() && (s.len()==0 || {let pre=s.drop_last();let last=s.last();
        &&& forall|j:nat|#[trigger] h::active(last.start.law,j) ==> qualified::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last())
        &&& forall|u:w::Rows|#[trigger] h::supported(pre,u) ==> covered::<N,S>(pre,last,after,z,initial,fuel,u,d,caps.last())
    })
}
pub open spec fn charges<N:noise::Primitives,S>(s:h::Roster,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)->h::Costs decreases s.len(){
    if s.len()==0{|_:Seq<m::Channel>|0nat}else{
        let pre=s.drop_last();let last=s.last();let previous=charges::<N,S>(pre,z,initial,fuel,d,caps.drop_last());
        |after:Seq<m::Channel>|rows::sum(last.start.law,|j:nat|previous(seq![tester::channel::<N>(last,j,false)]+after))
           +w::integrate(h::laws(pre),|u:w::Rows|term::<N,S>(pre,last,after,z,initial,fuel,u,d,caps.last()))
    }
}
pub proof fn no_exposure<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,d:nat)
    requires forall|j:nat|h::active(last.start.law,j) ==> #[trigger] hit::<N,S>(pre,last,after,z,initial,fuel,u,j)==0,
    ensures hits::<N,S>(pre,last,after,z,initial,fuel,u)==0,
        col::<N,S>(pre,last,after,z,initial,fuel,u,false)==col::<N,S>(pre,last,after,z,initial,fuel,u,true),
        covered::<N,S>(pre,last,after,z,initial,fuel,u,d,0),term::<N,S>(pre,last,after,z,initial,fuel,u,d,0)==0,
{
    let p=last.start.law;
    h::sum_ext(p,|j:nat|hit::<N,S>(pre,last,after,z,initial,fuel,u,j),|_:nat|0nat);
    support::constant_row(p,0);reach_bound::<N,S>(pre,last,after,z,initial,fuel,u);
}
// Even a chosen submit in the first machine step is denied on fresh phases.
pub proof fn one_round<N:noise::Primitives,S>(pre:h::Roster,last:tester::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,u:w::Rows,d:nat)
    requires fuel<=1,
    ensures hits::<N,S>(pre,last,after,z,initial,fuel,u)==0,
        covered::<N,S>(pre,last,after,z,initial,fuel,u,d,0),
{
    assert forall|j:nat|h::active(last.start.law,j) implies #[trigger] hit::<N,S>(pre,last,after,z,initial,fuel,u,j)==0 by{
        let cs=channels::<N>(pre,last,after,u,j,false);let focus=h::channels::<N>(pre,u,true).len();
        let st=m::initial(initial,cs.len());
        if let Some(cmd)=(z.choose)(initial){
            if let m::Command::Submit(i,dir,op)=cmd{if i<cs.len(){assert(st.phases[i as int] is Waiting);}}
            assert(!changed(focus,st,cmd));reveal_with_fuel(reached,2);
        }
    }
    no_exposure::<N,S>(pre,last,after,z,initial,fuel,u,d);
}
pub proof fn original<N:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)
    requires h::valid::<N,S>(s,after,z,initial,fuel),crate::normalized::priced::<N,S>(s,after,z,initial,fuel,d,caps),
    ensures qualified::<N,S>(s,after,z,initial,fuel,d,caps),decreases s.len(),
{
    if s.len()>0{let pre=s.drop_last();let last=s.last();
        assert forall|j:nat| #[trigger] h::active(last.start.law,j) implies qualified::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last()) by{
            original::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last());
        }
    }
}
pub proof fn ceiling<N:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)
    requires caps.len()==s.len(),
    ensures charges::<N,S>(s,z,initial,fuel,d,caps)(after)<=support::mass(h::laws(s))*crate::prices::total(caps),
    decreases s.len(),
{
    if s.len()>0{
        let pre=s.drop_last();let last=s.last();let p=last.start.law;let ws=h::laws(pre);
        let m=support::worker_mass(p);let a=support::mass(ws);let k=crate::prices::total(caps.drop_last());let b=caps.last();
        let prev=charges::<N,S>(pre,z,initial,fuel,d,caps.drop_last());
        let prv=|j:nat|prev(seq![tester::channel::<N>(last,j,false)]+after);
        let fee=|u:w::Rows|term::<N,S>(pre,last,after,z,initial,fuel,u,d,b);
        assert forall|j:nat|h::active(p,j) implies traffic::dist(1*#[trigger] prv(j),1*0nat)<=a*k by{
            ceiling::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last());}
        h::collect(p,prv,|_:nat|0nat,|_:nat|a*k,1);
        assert forall|u:w::Rows|h::supported(pre,u) implies traffic::dist(1*#[trigger] fee(u),1*0nat)<=m*b by{}
        h::gather(pre,fee,|_:w::Rows|0nat,|_:w::Rows|m*b,1);
        support::constant_row(p,0);support::constant_row(p,a*k);support::constant(ws,0);support::constant(ws,m*b);
        assert(h::laws(s).drop_last() =~= ws);assert(support::mass(h::laws(s))==a*m);
        assert(rows::sum(p,prv)+w::integrate(ws,fee)<=a*m*(k+b)) by(nonlinear_arith)
            requires rows::sum(p,prv)<=m*(a*k),w::integrate(ws,fee)<=a*(m*b);
    }
}
pub proof fn fresh_stop<N:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat)
    requires fuel<=1,
    ensures ({
        let caps=Seq::new(s.len(),|_:int|0nat);
        &&& qualified::<N,S>(s,after,z,initial,fuel,d,caps)
        &&& crate::prices::total(caps)==0
        &&& charges::<N,S>(s,z,initial,fuel,d,caps)(after)==0
    }),decreases s.len(),
{
    let caps=Seq::new(s.len(),|_:int|0nat);
    if s.len()>0{
        let pre=s.drop_last();let last=s.last();let zeros=Seq::new(pre.len(),|_:int|0nat);
        assert(caps.drop_last() =~= zeros);
        fresh_stop::<N,S>(pre,after,z,initial,fuel,d);
        assert forall|j:nat|#[trigger] h::active(last.start.law,j) implies
            qualified::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,zeros)
            by{fresh_stop::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d);}
        assert forall|u:w::Rows|#[trigger] h::supported(pre,u) implies covered::<N,S>(pre,last,after,z,initial,fuel,u,d,0)
            by{one_round::<N,S>(pre,last,after,z,initial,fuel,u,d);}
    }
    ceiling::<N,S>(s,after,z,initial,fuel,d,caps);
}
pub proof fn telescope<N:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)
    requires two::scale()>0,qualified::<N,S>(s,after,z,initial,fuel,d,caps),
    ensures traffic::dist(d*h::score::<N,S>(s,after,z,initial,fuel,false),d*h::score::<N,S>(s,after,z,initial,fuel,true))
        <=charges::<N,S>(s,z,initial,fuel,d,caps)(after),decreases s.len(),
{
    hide(tester::channel);hide(tester::policy);hide(two::fee);hide(two::valid);hide(h::channels);hide(h::vote);hide(term);
    if s.len()==0{
        assert(h::channels::<N>(s,seq![],false)==h::channels::<N>(s,seq![],true)) by{reveal(h::channels);}
        assert(h::laws(s).len()==0);
        assert(h::score::<N,S>(s,after,z,initial,fuel,false)==h::score::<N,S>(s,after,z,initial,fuel,true));
    }else{
        let pre=s.drop_last();let last=s.last();let p=last.start.law;let cap=caps.last();
        let prev=charges::<N,S>(pre,z,initial,fuel,d,caps.drop_last());
        let eval=|j:nat,bit:bool|h::score::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,bit);
        let q=|j:nat|prev(seq![tester::channel::<N>(last,j,false)]+after);
        assert forall|j:nat|h::active(p,j) implies traffic::dist(d*eval(j,false),d*eval(j,true))<=#[trigger] q(j) by{
            telescope::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last());
        }
        h::collect(p,|j:nat|eval(j,false),|j:nat|eval(j,true),q,d);
        let vote=|u:w::Rows,bit:bool|col::<N,S>(pre,last,after,z,initial,fuel,u,bit);
        let fee=|u:w::Rows|term::<N,S>(pre,last,after,z,initial,fuel,u,d,cap);
        assert forall|u:w::Rows|h::supported(pre,u) implies traffic::dist(d*vote(u,false),d*vote(u,true))<=#[trigger] fee(u) by{
            bounded::<N,S>(pre,last,after,z,initial,fuel,u,d,cap);
        }
        h::gather(pre,|u:w::Rows|vote(u,false),|u:w::Rows|vote(u,true),fee,d);
        h::extend::<N,S>(s,after,z,initial,fuel,false);h::extend::<N,S>(s,after,z,initial,fuel,true);
        assert forall|bit:bool|#[trigger] h::middle::<N,S>(pre,last,after,z,initial,fuel,bit,false)==rows::sum(p,|j:nat|eval(j,bit)) by{
            assert((|j:nat|eval(j,bit)) =~= (|j:nat|h::score::<N,S>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,initial,fuel,bit)));
            h::commute::<N,S>(pre,last,after,z,initial,fuel,bit);
        }
        assert forall|bit:bool|#[trigger] h::middle::<N,S>(pre,last,after,z,initial,fuel,true,bit)==w::integrate(h::laws(pre),|u:w::Rows|vote(u,bit)) by{
            assert((|u:w::Rows|vote(u,bit)) =~= (|u:w::Rows|rows::sum(p,|j:nat|h::point::<N,S>(pre,last,after,z,initial,fuel,u,j,true,bit))));
        }
        let low=d*h::score::<N,S>(s,after,z,initial,fuel,false);let high=d*h::score::<N,S>(s,after,z,initial,fuel,true);
        let mid=d*h::middle::<N,S>(pre,last,after,z,initial,fuel,true,false);
        assert(traffic::dist(low,mid)<=rows::sum(p,q));assert(traffic::dist(mid,high)<=w::integrate(h::laws(pre),fee));
        assert(traffic::dist(low,high)<=rows::sum(p,q)+w::integrate(h::laws(pre),fee));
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
pub proof fn application<N:noise::Primitives,SL:Raw,SR:Raw,T,K,B,C,G,A,J>(
    s:h::Roster,p:raw::Setup<T,K,B,C,G>,start:raw::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:j::Kernel<A>,nl:nat,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    z:fb::Observer,sim:fb::Sensor,lside:spec_fn((w::Rows,A))->fb::Sensor,rside:spec_fn((w::Rows,J))->fb::Sensor,
    right:j::Kernel<J>,nr:nat,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(s))>0,
        qualified::<N,_>(s,seq![],raw::driver(fb::install(p,z,sim)),start,fuel,d,caps),
        j::balanced(pop::rows(h::laws(s)),left,nl),j::balanced(pop::rows(h::laws(s)),right,nr),
    ensures ({
        let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
        let a=fb::ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,z,sim,lout,lside);let b=fb::ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,z,sim,rout,rside);
        let al=f::weight(l);let ar=f::weight(rr);let cl=e::cost(l,a);let cr=e::cost(rr,b);
        &&& charges::<N,_>(s,raw::driver(fb::install(p,z,sim)),start,fuel,d,caps)(seq![])<=support::mass(ws)*crate::prices::total(caps)
        &&& al==nl*support::mass(ws) && ar==nr*support::mass(ws)
        &&& d*e::distance(e::ext(l,a)*ar,e::ext(rr,b)*al) <= nl*nr*support::mass(ws)*charges::<N,_>(s,raw::driver(fb::install(p,z,sim)),start,fuel,d,caps)(seq![])+d*(cl*ar+cr*al)
    }),
{
    let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
    let a=fb::ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,z,sim,lout,lside);let b=fb::ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,z,sim,rout,rside);
    fb::arm::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,left,nl,z,sim,lout,lside);fb::arm::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,right,nr,z,sim,rout,rside);
    let driver=raw::driver(fb::install(p,z,sim));ceiling::<N,_>(s,seq![],driver,start,fuel,d,caps);telescope::<N,_>(s,seq![],driver,start,fuel,d,caps);
    let m=support::mass(ws);let fee=charges::<N,_>(s,driver,start,fuel,d,caps)(seq![]);let al=f::weight(l);let ar=f::weight(rr);
    let v=h::score::<N,_>(s,seq![],driver,start,fuel,true);let w=h::score::<N,_>(s,seq![],driver,start,fuel,false);
    let n=nl*nr*m;
    assert(e::mid(l,a)*ar==v*n && e::mid(rr,b)*al==w*n) by(nonlinear_arith)
        requires e::mid(l,a)==nl*v,e::mid(rr,b)==nr*w,ar==nr*m,al==nl*m,n==nl*nr*m;
    scale(v,w,n);continuation::scaled(v,w,d);assert(traffic::dist(d*v,d*w)==traffic::dist(d*w,d*v));
    let gap=traffic::dist(v,w);
    assert(d*(gap*n)<=n*fee) by(nonlinear_arith) requires d*gap<=fee;
    e::compose(l,rr,a,b,d,n*fee);
}
}
