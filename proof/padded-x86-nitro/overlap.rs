//! Issuer operations scheduled between individual packet operations.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{joint,raw_driver as raw,hybrid as h,machine as m,normalized,prices,timed_issuer as t};
verus! {

pub enum Turn { Packet, Issue(nat,t::Command) }
pub struct Joint<S> { pub packet:S, pub issuer:t::TimedState }
#[verifier::reject_recursive_types(S)]
pub struct Policy<S> {
    pub turn:spec_fn(S,t::TimedHistory)->Turn,
    pub packet:spec_fn(t::TimedHistory)->m::Driver<S>,
    pub vote:spec_fn(S,t::TimedHistory)->bool,
}
pub type Tape<S> = spec_fn(S)->t::Returns;

pub open spec fn issue<A,S>(a:A,ideal:bool,j:Joint<S>,at:nat,c:t::Command,f:Tape<S>)->Option<t::TimedState> {
    let s=j.issuer;
    let r=f(j.packet);
    t::timed_step(a,ideal,s,at,c,t::timed_action(s,at,c,r),(r.observe)(at,c,s.history))
}

// A successful issuer operation consumes one local machine turn. The machine
// retains its packet phases across that turn. A refused operation stops it.
pub open spec fn driver<A,S>(a:A,ideal:bool,p:Policy<S>,f:Tape<S>)->m::Driver<Joint<S>> {
    m::Driver{
        choose:|j:Joint<S>| match (p.turn)(j.packet,j.issuer.history) {
            Turn::Packet=>((p.packet)(j.issuer.history).choose)(j.packet),
            Turn::Issue(at,c)=>if issue(a,ideal,j,at,c,f).is_some(){Some(m::Command::Local)}else{None},
        },
        receive:|j:Joint<S>,event:m::Event| match (p.turn)(j.packet,j.issuer.history) {
            Turn::Packet=>Joint{packet:((p.packet)(j.issuer.history).receive)(j.packet,event),..j},
            Turn::Issue(at,c)=>Joint{issuer:issue(a,ideal,j,at,c,f).unwrap(),..j},
        },
        vote:|j:Joint<S>| (p.vote)(j.packet,j.issuer.history),
    }
}

pub proof fn issuer_preserves_channel<A,S>(a:A,ideal:bool,p:Policy<S>,f:Tape<S>,cs:Seq<m::Channel>,
    s:m::State<Joint<S>>,at:nat,c:t::Command)
    requires (p.turn)(s.local.packet,s.local.issuer.history)==Turn::Issue(at,c),
        issue(a,ideal,s.local,at,c,f).is_some(),
    ensures ({
        let z=driver(a,ideal,p,f);
        let next=m::step(cs,z,s,m::Command::Local);
        &&& (z.choose)(s.local)==Some(m::Command::Local)
        &&& next.phases==s.phases
        &&& next.local.packet==s.local.packet
        &&& next.local.issuer==issue(a,ideal,s.local,at,c,f).unwrap()
    }),
{}

pub proof fn packet_preserves_issuer<A,S>(a:A,ideal:bool,p:Policy<S>,f:Tape<S>,cs:Seq<m::Channel>,
    s:m::State<Joint<S>>,cmd:m::Command)
    requires (p.turn)(s.local.packet,s.local.issuer.history) is Packet,
    ensures ({
        let next=m::step(cs,driver(a,ideal,p,f),s,cmd);
        let bare=m::step(cs,(p.packet)(s.local.issuer.history),m::State{local:s.local.packet,phases:s.phases},cmd);
        &&& next.local.issuer==s.local.issuer
        &&& next.local.packet==bare.local
        &&& next.phases==bare.phases
    }),
{ match cmd { m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{} } }

pub open spec fn first<A,S>(a:A,p:Policy<S>,cs:Seq<m::Channel>,s:m::State<Joint<S>>,n:nat,l:Tape<S>,r:Tape<S>)->Option<nat>
    decreases n,
{
    let j=s.local;
    let z=driver(a,false,p,l);
    if n==0 {None} else {
        let risk=match (p.turn)(j.packet,j.issuer.history) {
            Turn::Packet=>false,
            Turn::Issue(at,c)=> issue(a,false,j,at,c,l).is_some() &&
                (t::poll_disagrees(j.issuer,at,c,l(j.packet),r(j.packet)) ||
                (l(j.packet).observe)(at,c,j.issuer.history)!=(r(j.packet).observe)(at,c,j.issuer.history)),
        };
        if risk {Some(0)} else {
            match (z.choose)(j) {
                None=>None,
                Some(cmd)=>match first(a,p,cs,m::step(cs,z,s,cmd),(n-1) as nat,l,r) {
                    None=>None,Some(k)=>Some(k+1),
                },
            }
        }
    }
}

pub proof fn agreement<A,S>(a:A,p:Policy<S>,cs:Seq<m::Channel>,s:m::State<Joint<S>>,n:nat,l:Tape<S>,r:Tape<S>)
    requires s.local.issuer.rows.len()==s.local.issuer.grants.len(),
        forall|x:S| t::supported(#[trigger] l(x)),
        forall|x:S| t::supported(#[trigger] r(x)),
        first(a,p,cs,s,n,l,r).is_none(),
    ensures m::run(cs,driver(a,false,p,l),s,n)==m::run(cs,driver(a,true,p,r),s,n),
    decreases n,
{
    if n>0 {
        let j=s.local; let h=j.issuer.history;
        let z=driver(a,false,p,l); let y=driver(a,true,p,r);
        match (p.turn)(j.packet,h) {
            Turn::Packet=>{},
            Turn::Issue(at,c)=>{
                let k=|_:t::TimedHistory|(at,c);
                t::stopped_timing(a,j.issuer,1,k,l(j.packet),r(j.packet));
                reveal_with_fuel(t::first_difference,2);
                reveal_with_fuel(t::timed_run,2);
                assert(issue(a,false,j,at,c,l)==issue(a,true,j,at,c,r));
            },
        }
        if (z.choose)(j) matches Some(cmd) {
            let cmd=(z.choose)(j).unwrap();
            let next=m::step(cs,z,s,cmd);
            match (p.turn)(j.packet,h) {
                Turn::Packet=>{packet_preserves_issuer(a,false,p,l,cs,s,cmd);packet_preserves_issuer(a,true,p,r,cs,s,cmd);}
                Turn::Issue(at,c)=>{issuer_preserves_channel(a,false,p,l,cs,s,at,c);issuer_preserves_channel(a,true,p,r,cs,s,at,c);}
            }
            assert(next==m::step(cs,y,s,cmd));
            agreement(a,p,cs,next,(n-1) as nat,l,r);
        }
    }
}

// On the common issuer arm, price the packet-bit switch for this very driver.
pub proof fn packet_bound<P:noise::Primitives,A,S>(s:h::Roster,a:A,p:Policy<S>,r:Tape<S>,start:Joint<S>,n:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,h::valid::<P,_>(s,seq![],driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(s,seq![],driver(a,true,p,r),start,n,d,caps),
    ensures ({
        let z=driver(a,true,p,r);
        d*traffic::dist(h::score::<P,_>(s,seq![],z,start,n,true),h::score::<P,_>(s,seq![],z,start,n,false))
            <=support::mass(h::laws(s))*prices::total(caps)
    }),
{normalized::comparison::<P,_>(s,driver(a,true,p,r),start,n,d,caps);}

pub open spec fn risk<A,S>(a:A,p:Policy<S>,cs:Seq<m::Channel>,start:Joint<S>,n:nat,l:Tape<S>,r:Tape<S>)->nat {
    w::value(first(a,p,cs,m::initial(start,cs.len()),n,l,r).is_some())
}

pub proof fn comparison<P:noise::Primitives,A,S>(s:h::Roster,a:A,p:Policy<S>,l:Tape<S>,r:Tape<S>,start:Joint<S>,n:nat,d:nat,caps:Seq<nat>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),
        forall|x:S| t::supported(#[trigger] l(x)),
        forall|x:S| t::supported(#[trigger] r(x)),
        d>0,two::scale()>0,h::valid::<P,_>(s,seq![],driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(s,seq![],driver(a,true,p,r),start,n,d,caps),
    ensures ({
        let left=driver(a,false,p,l); let right=driver(a,true,p,r);
        let lost=w::integrate(h::laws(s),|u:w::Rows|risk(a,p,h::channels::<P>(s,u,true)+seq![],start,n,l,r));
        d*traffic::dist(h::score::<P,_>(s,seq![],left,start,n,true),h::score::<P,_>(s,seq![],right,start,n,false))
            <=d*lost+support::mass(h::laws(s))*prices::total(caps)
    }),
{
    let left=driver(a,false,p,l); let right=driver(a,true,p,r);
    let cs=|u:w::Rows|h::channels::<P>(s,u,true)+seq![];
    let x=|u:w::Rows|h::vote(cs(u),left,start,n);
    let y=|u:w::Rows|h::vote(cs(u),right,start,n);
    let q=|u:w::Rows|risk(a,p,cs(u),start,n,l,r);
    assert forall|u:w::Rows| h::supported(s,u) implies traffic::dist(1*x(u),1*y(u))<=#[trigger] q(u) by {
        if q(u)==0 { agreement(a,p,cs(u),m::initial(start,cs(u).len()),n,l,r); }
    }
    h::gather(s,x,y,q,1);
    packet_bound::<P,_,_>(s,a,p,r,start,n,d,caps);
    let v=h::score::<P,_>(s,seq![],left,start,n,true);
    let mid=h::score::<P,_>(s,seq![],right,start,n,true);
    let z=h::score::<P,_>(s,seq![],right,start,n,false);
    assert(x =~= (|u:w::Rows|h::vote(h::channels::<P>(s,u,true)+seq![],left,start,n)));
    assert(y =~= (|u:w::Rows|h::vote(h::channels::<P>(s,u,true)+seq![],right,start,n)));
    assert(q =~= (|u:w::Rows|risk(a,p,h::channels::<P>(s,u,true)+seq![],start,n,l,r)));
    let lost=w::integrate(h::laws(s),q);
    let price=support::mass(h::laws(s))*prices::total(caps);
    assert(traffic::dist(v,z)<=traffic::dist(v,mid)+traffic::dist(mid,z));
    assert(d*traffic::dist(v,z)<=d*lost+price) by(nonlinear_arith)
        requires traffic::dist(v,z)<=traffic::dist(v,mid)+traffic::dist(mid,z),
            traffic::dist(v,mid)<=lost,d*traffic::dist(mid,z)<=price;
}

// The issuer scheduler and its return plans see the raw host projection.
// The application retains its original private state, rejection rule and vote.
pub open spec fn host<T,B,K,C,G>(s:raw::State<T,B,K,C,G>)->raw::Public {
    raw::public(joint::host_history(s.history))
}
pub open spec fn raw_policy<T,K,B,C,G>(p:raw::Setup<T,K,B,C,G>,
    turn:spec_fn(raw::Public,t::TimedHistory)->Turn)->Policy<raw::State<T,B,K,C,G>>
{
    Policy{
        turn:|s,h|turn(host(s),h),
        packet:|_|raw::driver(p),
        vote:|s,_|raw::vote(p,s),
    }
}
pub open spec fn public_tape<T,B,K,C,G>(f:spec_fn(raw::Public)->t::Returns)->Tape<raw::State<T,B,K,C,G>> {
    |s|f(host(s))
}
pub proof fn raw_comparison<P:noise::Primitives,A,T,K,B,C,G>(s:h::Roster,a:A,p:raw::Setup<T,K,B,C,G>,
    turn:spec_fn(raw::Public,t::TimedHistory)->Turn,l:spec_fn(raw::Public)->t::Returns,r:spec_fn(raw::Public)->t::Returns,
    start:Joint<raw::State<T,B,K,C,G>>,n:nat,d:nat,caps:Seq<nat>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),
        forall|v:raw::Public| t::supported(#[trigger] l(v)),
        forall|v:raw::Public| t::supported(#[trigger] r(v)),
        d>0,two::scale()>0,
        h::valid::<P,_>(s,seq![],driver(a,true,raw_policy(p,turn),public_tape(r)),start,n),
        normalized::priced::<P,_>(s,seq![],driver(a,true,raw_policy(p,turn),public_tape(r)),start,n,d,caps),
    ensures ({
        let policy=raw_policy(p,turn); let lt=public_tape(l); let rt=public_tape(r);
        let left=driver(a,false,policy,lt); let right=driver(a,true,policy,rt);
        let lost=w::integrate(h::laws(s),|u:w::Rows|risk(a,policy,h::channels::<P>(s,u,true)+seq![],start,n,lt,rt));
        d*traffic::dist(h::score::<P,_>(s,seq![],left,start,n,true),h::score::<P,_>(s,seq![],right,start,n,false))
            <=lost*d+support::mass(h::laws(s))*prices::total(caps)
    }),
{
    let lt=public_tape(l); let rt=public_tape(r);
    assert forall|x:raw::State<T,B,K,C,G>| t::supported(#[trigger] lt(x)) by {assert(t::supported(l(host(x))));}
    assert forall|x:raw::State<T,B,K,C,G>| t::supported(#[trigger] rt(x)) by {assert(t::supported(r(host(x))));}
    comparison::<P,_,_>(s,a,raw_policy(p,turn),lt,rt,start,n,d,caps);
}
}
