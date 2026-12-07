//! Preconditions of the original packet meters for the rich registration driver.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use confined_boundary::noise_nk::Primitives;
use roster::{duplex as d,noise,first,odh_traffic as o,reduction as hk,stopped as st,two,work as primitive};
use crate::{dynamic as x,hybrid as h,interleaved as i,machine as m,scans,tester};
verus! {
pub open spec fn accepts(cmd:Option<m::Command>)->bool{
    match cmd{Some(m::Command::Submit(_,_,Some(msg)))=>msg.valid(),_=>true}
}
pub proof fn admitted<D:Hash,P:Primitives,B,C>(p:x::Platform<P,B,C>)
    ensures scans::admitted(x::driver::<D,_,_,_>(p)),
{
    let z=x::driver::<D,_,_,_>(p);
    assert forall|s:x::State<B,C>|accepts(#[trigger] (z.choose)(s)) by{
        let setup=x::setup(p,s);let (body,signal,act)=i::turn(setup,s.app).unwrap();
        match x::task(p,s,body,signal,act){
            x::Task::Application(i::Plan::Request(j,Some(op),record))=>{
                assert(record.is_some());i::request_at_cut(setup,s.app,body,act,j,op,record.unwrap());
            },
            x::Task::Application(i::Plan::Response(j,Some(r)))=>i::protected_admission(setup,s.app,body,act,j,r),
            _=>{}
        }
    }
}
proof fn intercepted<S>(outside:m::Outside,z:m::Driver<S>,s:m::State<S>,history:st::History,open:bool,fuel:nat)
    requires scans::admitted(z),
    ensures d::valid(tester::operand(m::seek(outside,history,open,z,s,fuel))),decreases fuel,
{
    if fuel>0{if let Some(cmd)=(z.choose)(s.local){
        if !m::intercept(outside,z,s,cmd){let channels=m::insert(outside,m::public(history,open));
            intercepted(outside,z,m::step(channels,z,s,cmd),history,open,(fuel-1) as nat);}
    }}
}
pub proof fn policy<D:Hash,P:Primitives,B,C>(p:x::Platform<P,B,C>,w:tester::Worker,outside:m::Outside,s:x::State<B,C>,n:nat,j:nat,history:st::History)
    ensures d::legal((tester::policy(w,outside,x::driver::<D,_,_,_>(p),s,n)(j).application)(history)),
{
    admitted::<D,_,_,_>(p);let z=x::driver::<D,_,_,_>(p);
    let start=m::initial(s,outside.other.len()+1);intercepted(outside,z,start,history,true,n);
    let first=tester::before(outside,z,s,n,history,true);
    let ctx=tester::application(outside,z,s,n,history);
    assert forall|f:d::Frame|d::valid(#[trigger] (ctx.1)(f)) by{
        if let m::Cut::Send(state,dir,_,left)=first{intercepted(outside,z,m::publish(z,state,outside.focus,dir,f),history,true,left);}
    }
}
pub proof fn metered<D:Hash,P:Primitives,B,C>(p:x::Platform<P,B,C>,outside:m::Outside,history:st::History,s:x::State<B,C>,
    fuel:nat,request:d::Frame,response:d::Frame,metric:primitive::Metric)
    requires outside.focus<=outside.other.len(),
    ensures ({
        let z=x::driver::<D,_,_,_>(p);let measure=scans::primitive_price(metric);let bound=scans::limit(metric);
        let a=scans::costs(outside,history,z,s,fuel,request,response,measure);
        let closed=scans::scan(outside,history,false,z,m::initial(s,outside.other.len()+1),fuel,measure);
        &&& a.0+a.1<=4*outside.other.len()*bound && a.0+a.1<=2*fuel*bound
        &&& closed<=2*outside.other.len()*bound && closed<=fuel*bound
    }),
{
    admitted::<D,_,_,_>(p);let z=x::driver::<D,_,_,_>(p);let start=m::initial(s,outside.other.len()+1);
    scans::padded(outside,history,z,s,fuel,request,response,metric);scans::aggregate(outside,history,z,s,fuel,request,response);
    scans::capped_scan(outside,history,false,z,start,fuel,metric);
    let unit=scans::costs(outside,history,z,s,fuel,request,response,scans::unit());
    let a=scans::costs(outside,history,z,s,fuel,request,response,scans::primitive_price(metric));let limit=scans::limit(metric);let m=outside.other.len();
    assert(a.0+a.1<=4*m*limit && a.0+a.1<=2*fuel*limit) by(nonlinear_arith)
        requires a.0+a.1<=(unit.0+unit.1)*limit,unit.0+unit.1<=4*m,unit.0+unit.1<=2*fuel;
    let c=scans::scan(outside,history,false,z,start,fuel,scans::primitive_price(metric));let k=scans::scan(outside,history,false,z,start,fuel,scans::unit());
    assert(c<=2*m*limit && c<=fuel*limit) by(nonlinear_arith) requires c<=k*limit,k<=2*m,k<=fuel;
}
}
verus! {
pub open spec fn setup_ok<N:noise::Primitives>(w:tester::Worker)->bool{
    let pop=w.start.law;
    &&& pop.samples>0 && roster::direct::represented(pop) && pop.h==roster::second_mix::mac::<N>()
    &&& forall|j:nat,u:nat|j<pop.contexts && u<pop.samples*pop.samples ==> {
        let n=(#[trigger] pop.setup(u)).public().names;let k=(#[trigger] (w.start.callers)(j)).ephemeral;
        ((pop.group.encode)((pop.group.dh)(k,n.0))).len()==32
    }
}
pub proof fn worker<N:noise::Primitives,D:Hash,P:Primitives,B,C>(p:x::Platform<P,B,C>,w:tester::Worker,outside:m::Outside,s:x::State<B,C>,fuel:nat)
    requires setup_ok::<N>(w),
    ensures two::valid::<N>(w.start,tester::policy(w,outside,x::driver::<D,_,_,_>(p),s,fuel)),
{
    let pop=w.start.law;let z=x::driver::<D,_,_,_>(p);let y=tester::policy(w,outside,z,s,fuel);
    let callers=st::callers(w.start.callers,y);
    assert forall|j:nat,u:nat|j<pop.contexts && u<pop.samples*pop.samples implies #[trigger] o::lawful::<N>(pop.group,callers(j),pop.setup(u).public().names) by{
        let n=pop.setup(u).public().names;let caller=callers(j);
        assert forall|k:nat|k<roster::split_law::width() implies roster::continuation::valid(#[trigger] o::flight::<N>(pop.group,caller,n,roster::split_law::word(k))) by{
            let f=o::flight::<N>(pop.group,caller,n,roster::split_law::word(k));
            assert(f.input.len()==32);
            assert forall|v:hk::Bytes|d::legal(#[trigger] (f.resume)(v)) by{
                let pol=y(j);let offered=st::offered(pol,n.1);
                let one=o::packet::<N>(caller,n,roster::split_law::word(k));
                let a=st::first_read(pol,offered,one);let b=st::second_read(pol,a,v);
                policy::<D,_,_,_>(p,w,outside,s,fuel,j,b);
                assert((f.resume)(v)==st::resume(pol,n,one,v));
            }
        }
    }
}
pub open spec fn roster_ok<N:noise::Primitives>(s:h::Roster)->bool{
    forall|i:int|0<=i<s.len() ==> setup_ok::<N>(#[trigger] s[i])
}
pub proof fn roster<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,after:Seq<m::Channel>,p:x::Platform<P,B,C>,v:x::State<B,C>,fuel:nat)
    requires roster_ok::<N>(s),
    ensures h::valid::<N,_>(s,after,x::driver::<D,_,_,_>(p),v,fuel),decreases s.len(),
{
    if s.len()>0{
        let pre=s.drop_last();let last=s.last();let z=x::driver::<D,_,_,_>(p);
        assert(setup_ok::<N>(s[s.len()-1]));
        assert forall|j:int|0<=j<pre.len() implies setup_ok::<N>(#[trigger] pre[j]) by{assert(pre[j]==s[j]);}
        assert forall|u:roster::workers::Rows|#[trigger] h::supported(pre,u) implies
            two::valid::<N>(last.start,tester::policy(last,h::outside(h::channels::<N>(pre,u,true),after),z,v,fuel)) by{
            worker::<N,D,_,_,_>(p,last,h::outside(h::channels::<N>(pre,u,true),after),v,fuel);
        }
        assert forall|j:nat|#[trigger] h::active(last.start.law,j) implies
            h::valid::<N,_>(pre,seq![tester::channel::<N>(last,j,false)]+after,z,v,fuel) by{
            roster::<N,D,_,_,_>(pre,seq![tester::channel::<N>(last,j,false)]+after,p,v,fuel);
        }
    }
}
}
verus! {
// The complete-tape price now needs only the numeric normalized primitive cap at
// each positive participant ticket, once the independent handshake premises hold.
pub proof fn ticket<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(
    v:crate::complete::Case<S,K,T,L,R,Y>,params:crate::complete::Params<P>,choice:crate::complete::Choice,
    coins:Seq<x::Bytes>,d:nat)
    requires roster_ok::<N>(v.roster),v.roster.len()==coins.len(),v.roster.len()==params.platform.base.idx.len(),
    ensures ({
        let p=crate::complete::active(params,choice,coins);let initial=x::initial(p,crate::queue_game::fresh(()),crate::frame_backend::initial(),v.tape);
        crate::complete::good::<N,D,_,_,_,_,_,_,_>(v,params,choice,coins,d)
            ==crate::normalized::priced::<N,_>(v.roster,seq![],x::driver::<D,_,_,_>(p),initial,v.fuel,d,v.caps)
    }),
{
    let p=crate::complete::active(params,choice,coins);
    let initial=x::initial(p,crate::queue_game::fresh(()),crate::frame_backend::initial(),v.tape);
    roster::<N,D,_,_,_>(v.roster,seq![],p,initial,v.fuel);
}
}
