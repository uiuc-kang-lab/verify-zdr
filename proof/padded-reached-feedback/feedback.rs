//! Side observations delivered in causal order to the existing stopped raw observer.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,stream::Raw};
use roster::{noise,support,traffic,two,workers as w};
use crate::{actors,byte_cuts as bc,exterior as e,feedback_monitor as mon,hybrid as h,joint as g,
    machine as m,mixed,normalized,population as pop,prices,raw_application as j,raw_driver as r,
    raw_experiment as x,raw_history as hist};
verus! {
pub enum Counter {AllocationBytes,Occupancy,TrafficBudget,ExecutionBudget}
pub enum Signal {
    Clock(u64),Monitor(mon::Public),Memory{address:u64,write:bool,width:u64},
    Resource(Counter,u64),Available(bool),
}
pub type Batch=Seq<Signal>;
pub type Recorded=Option<Batch>;
pub open spec fn val(o:Recorded)->Batch{match o{Some(v)=>v,None=>seq![]}}
pub struct Sensor {
    pub before:spec_fn(r::Public)->Recorded,
    pub between:spec_fn(r::Public,g::Bytes)->Recorded,
    pub during:spec_fn(r::Public,g::Bytes,r::Visible)->Recorded,
    pub after:spec_fn(r::Public)->Recorded,
}
pub struct Slot {pub before:Batch,pub between:Batch,pub during:Batch,pub after:Batch}
pub open spec fn last(s:Sensor,h:r::Public)->Slot{
    let q=h.drop_last();let(t,v)=h.last();
    Slot{before:val((s.before)(q)),between:val((s.between)(q,t)),during:val((s.during)(q,t,v)),after:val((s.after)(h))}
}
pub open spec fn valid_slot(s:Sensor,h:r::Public)->bool{
    let q=h.drop_last();let(t,v)=h.last();
    (s.before)(q).is_some() && (s.between)(q,t).is_some() && (s.during)(q,t,v).is_some() && (s.after)(h).is_some()
}
pub open spec fn past(s:Sensor,h:r::Public)->Seq<Slot> decreases h.len(){
    if h.len()==0{seq![]}else{past(s,h.drop_last()).push(last(s,h))}
}
pub open spec fn valid(s:Sensor,h:r::Public)->bool decreases h.len(){
    h.len()==0 || (valid(s,h.drop_last()) && valid_slot(s,h))
}
pub proof fn ordered(s:Sensor,h:r::Public,t:g::Bytes,v:r::Visible)
    ensures ({
        let new=h.push((t,v));let end=past(s,new);
        &&& end.drop_last()==past(s,h)
        &&& end.last().before==val((s.before)(h)) && end.last().between==val((s.between)(h,t))
        &&& end.last().during==val((s.during)(h,t,v)) && end.last().after==val((s.after)(new))
    }),
{assert(h.push((t,v)).drop_last() =~= h);}
pub struct Observer{
    pub env:spec_fn(r::Full,Seq<Slot>,Batch)->(Option<(g::Bytes,g::Bytes)>,mixed::Trace),
    pub host:spec_fn(r::Public,Seq<Slot>,Batch,Batch,g::Bytes)->(hist::Choice,mixed::Trace),
    pub vote:spec_fn(r::Full,Seq<Slot>,Map<nat,g::Bytes>,Map<nat,Seq<g::PrivateReply>>)->(bool,mixed::Trace),
}
pub open spec fn observer(z:Observer,s:Sensor)->r::Observer{
    r::Observer{
        env:|h:r::Full|{let q=g::host_history(h);(z.env)(h,past(s,q),val((s.before)(q)))},
        host:|h:r::Public,t:g::Bytes|(z.host)(h,past(s,h),val((s.before)(h)),val((s.between)(h,t)),t),
        vote:|h:r::Full,save,inbox|(z.vote)(h,past(s,g::host_history(h)),save,inbox),
    }
}
pub proof fn host_view(h:hist::Full)
    ensures g::host_history(r::full(h))==r::public(g::host_history(h)),
{assert(g::host_history(r::full(h)) =~= r::public(g::host_history(h)));}
pub proof fn next(z:Observer,s:Sensor,h:hist::Full)
    ensures ({
        let full=r::full(h);let q=g::host_history(full);let prev=past(s,q);let b=val((s.before)(q));
        let env=(z.env)(full,prev,b);let turn=hist::turn(r::lift(observer(z,s)),h);
        match env.0{None=>turn==(None,env.1),Some((input,t))=>{
            let host=(z.host)(q,prev,b,val((s.between)(q,t)),t);
            turn==(Some((input,t,host.0)),env.1+host.1)
        }}
    }),
{host_view(h);}
// An explicit record stream is one instantiation. Only the requested segment of
// the current record is returned; unprovided segments remain missing.
pub struct Record{pub before:Recorded,pub between:Recorded,pub during:Recorded,pub after:Recorded}
pub open spec fn stream(t:Seq<Record>)->Sensor{
    Sensor{before:|q:r::Public|if q.len()<t.len(){t[q.len() as int].before}else{None},
        between:|q:r::Public,_|if q.len()<t.len(){t[q.len() as int].between}else{None},
        during:|q:r::Public,_,_|if q.len()<t.len(){t[q.len() as int].during}else{None},
        after:|q:r::Public|if 0<q.len()<=t.len(){t[q.len()-1].after}else{None}}
}
proof fn prefix(a:Seq<Record>,b:Seq<Record>,q:r::Public)
    requires q.len()<=a.len(),q.len()<=b.len(),forall|i:int|0<=i<q.len() ==> #[trigger] a[i]==b[i],
    ensures past(stream(a),q)==past(stream(b),q),decreases q.len(),
{
    if q.len()>0{assert(a[q.len()-1]==b[q.len()-1]);prefix(a,b,q.drop_last());}
}
pub proof fn future(z:Observer,a:Seq<Record>,b:Seq<Record>,h:hist::Full)
    requires h.len()<a.len(),h.len()<b.len(),
        forall|i:int|0<=i<h.len() ==> #[trigger] a[i]==b[i],
        a[h.len() as int].before==b[h.len() as int].before,
    ensures ({
        let raw=r::full(h);let q=g::host_history(raw);let n=h.len() as int;
        let u=observer(z,stream(a));let v=observer(z,stream(b));
        &&& (u.env)(raw)==(v.env)(raw)
        &&& a[n].between==b[n].between ==> forall|tag:g::Bytes| #[trigger] (u.host)(q,tag)==(v.host)(q,tag)
    }),
{
    let raw=r::full(h);let q=g::host_history(raw);assert(q.len()==h.len());prefix(a,b,q);
}
// A witness with identical raw history changes the next decision from the actually
// supplied pre-environment or between-callback segment.
pub open spec fn example(k:crate::wire_port::Read)->Observer{
    Observer{env:|_,_,v:Batch| (if v.contains(Signal::Available(false)){None}else{Some((seq![],seq![]))},seq![]),
        host:|_,_,_,w:Batch,_| (if w.contains(Signal::Monitor(mon::Public::Schedule(Some(k.socket)))){hist::Choice::Receive(k)}
            else{hist::Choice::Finish(k)},seq![]),
        vote:|_,_,_,_|(false,seq![])}
}
pub proof fn reaction(k:crate::wire_port::Read,s:Sensor,h:hist::Full)
    ensures ({
        let q=g::host_history(r::full(h));let act=hist::turn(r::lift(observer(example(k),s)),h).0;
        if val((s.before)(q)).contains(Signal::Available(false)){act.is_none()}else{
            &&& act.is_some()
            &&& (act.unwrap().2==hist::Choice::Receive(k))==val((s.between)(q,seq![])).contains(Signal::Monitor(mon::Public::Schedule(Some(k.socket))))
        }
    }),
{next(example(k),s,h);}
pub open spec fn install<T,K,B,C,G>(p:r::Setup<T,K,B,C,G>,z:Observer,s:Sensor)->r::Setup<T,K,B,C,G>{
    r::Setup{observer:observer(z,s),..p}
}
// The canonical cut includes exactly the completed rows and the before-environment
// batch on a consulted stop. The host was never invoked on that final stop.
pub struct Cut{pub raw:r::Full,pub prior:Seq<Slot>,pub stopped:bool,pub terminal:Batch}
pub open spec fn cut(s:Sensor,h:hist::Full,stop:bool)->Option<Cut>{
    let raw=r::full(h);let q=g::host_history(raw);
    if valid(s,q) && (!stop || (s.before)(q).is_some()){
        Some(Cut{raw,prior:past(s,q),stopped:stop,terminal:if stop{val((s.before)(q))}else{seq![]}})
    }else{None}
}
pub proof fn same(p:actors::Config,z:Observer,l:Sensor,r:Sensor,a:hist::Full,b:hist::Full,u:bool,v:bool)
    requires cut(l,a,u).is_some(),cut(l,a,u)==cut(r,b,v),
    ensures hist::score(p,r::lift(observer(z,l)),a,u).0==hist::score(p,r::lift(observer(z,r)),b,v).0,
{
    // The canonical predecessor already proves that equal byte histories preserve
    // the actor replay's saved state and inbox for every byte-aware scorer.
    let lo=observer(z,l);let ro=observer(z,r);
    bc::same_score(p,lo,a,b,u);
    assert((lo.vote)(r::full(b),actors::replay(p,hist::project(b)).saved,actors::replay(p,hist::project(b)).inbox)
        ==(ro.vote)(r::full(b),actors::replay(p,hist::project(b)).saved,actors::replay(p,hist::project(b)).inbox));
}
pub open spec fn ballot<N:noise::Primitives,S:Raw,T,K,B,C,G>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,z:Observer,sim:Sensor,physical:Sensor,out:e::Source<S,T,K,B,C>)->e::Ballot{
    let ps=install(p,z,sim);let src=j::source(install(p,z,physical),out);
    let pkt=j::packet::<N,_,_,_,_,_>(s,row,bit,ps,start,fuel);let end=m::run(pkt.channels,pkt.driver,pkt.initial,pkt.fuel);
    let mc=match j::cut(ps,end){None=>None,Some((h,stop))=>cut(sim,h,stop)};
    let sc=match x::run(src.runtime,src.initial,src.ticks){None=>None,Some((t,stop))=>cut(physical,t.history,stop)};
    let good=sc.is_some();let actual=match x::evaluate(src.runtime,src.initial,src.ticks){None=>out.unresolved_vote,Some(v)=>v.0};
    let missing=!good || mc.is_none();
    e::Ballot{exterior:if good{actual}else{out.unresolved_vote},middle:(pkt.driver.vote)(end),
        missing,different:!missing && sc!=mc,vote_mismatch:false}
}
pub proof fn unresolved<N:noise::Primitives,S:Raw,T,K,B,C,G>(s:h::Roster,row:w::Rows,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,z:Observer,sim:Sensor,physical:Sensor,out:e::Source<S,T,K,B,C>)
    ensures ({
        let b=ballot::<N,_,_,_,_,_,_>(s,row,bit,p,start,fuel,z,sim,physical,out);
        let src=j::source(install(p,z,physical),out);let reached=x::run(src.runtime,src.initial,src.ticks);
        &&& e::loss(b)<=1 && (b.exterior!=b.middle ==> e::loss(b)==1)
        &&& (match reached{None=>true,Some((t,stop))=>cut(physical,t.history,stop).is_none()}) ==> b.missing && b.exterior==out.unresolved_vote
    }),
{
    let ps=install(p,z,sim);let src=j::source(install(p,z,physical),out);let pkt=j::packet::<N,_,_,_,_,_>(s,row,bit,ps,start,fuel);
    let end=m::run(pkt.channels,pkt.driver,pkt.initial,pkt.fuel);j::resolved(ps,end);
    if let Some((a,u))=x::run(src.runtime,src.initial,src.ticks){
        if let Some((b,v))=j::cut(ps,end){
            if cut(physical,a.history,u).is_some() && cut(physical,a.history,u)==cut(sim,b,v){same(p.base.config,z,physical,sim,a.history,b,u,v);}
        }
    }
}
// Each source sample can provide its own causal sensor. The tester has a single one.
pub open spec fn ballots<N:noise::Primitives,S:Raw,T,K,B,C,G,A>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,z:Observer,sim:Sensor,out:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>,
    physical:spec_fn((w::Rows,A))->Sensor)->spec_fn((w::Rows,A))->e::Ballot{
    |x:(w::Rows,A)|ballot::<N,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,z,sim,physical(x),out(x))
}
pub proof fn arm<N:noise::Primitives,S:Raw,T,K,B,C,G,A>(s:h::Roster,bit:bool,p:r::Setup<T,K,B,C,G>,
    start:r::State<T,B,K,C,G>,fuel:nat,k:j::Kernel<A>,n:nat,z:Observer,sim:Sensor,out:spec_fn((w::Rows,A))->e::Source<S,T,K,B,C>,
    physical:spec_fn((w::Rows,A))->Sensor)
    requires j::balanced(pop::rows(h::laws(s)),k,n),
    ensures ({
        let rows=j::paired(pop::rows(h::laws(s)),k);let get=ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,z,sim,out,physical);
        &&& e::applicable(rows,get)
        &&& e::mid(rows,get)==n*h::score::<N,_>(s,seq![],r::driver(install(p,z,sim)),start,fuel,bit)
        &&& f::weight(rows)==n*support::mass(h::laws(s))
    }),
{
    let rows=j::paired(pop::rows(h::laws(s)),k);let ps=install(p,z,sim);
    let old=j::ballots::<N,_,_,_,_,_,_,_>(s,bit,ps,start,fuel,out);
    let get=ballots::<N,_,_,_,_,_,_,_>(s,bit,p,start,fuel,z,sim,out,physical);
    j::arm::<N,_,_,_,_,_,_,_>(s,bit,ps,start,fuel,k,n,out);
    f::agree(rows,|x:(w::Rows,A)|e::bit(get(x).middle),|x:(w::Rows,A)|e::bit(old(x).middle));
    assert forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies
        e::loss(get(rows[i].0))<=1 && (get(rows[i].0).exterior!=get(rows[i].0).middle ==> e::loss(get(rows[i].0))==1) by{
        let x=rows[i].0;unresolved::<N,_,_,_,_,_,_>(s,x.0,bit,p,start,fuel,z,sim,physical(x),out(x));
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
    s:h::Roster,p:r::Setup<T,K,B,C,G>,start:r::State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>,
    left:j::Kernel<A>,nl:nat,lout:spec_fn((w::Rows,A))->e::Source<SL,T,K,B,C>,
    z:Observer,sim:Sensor,lside:spec_fn((w::Rows,A))->Sensor,rside:spec_fn((w::Rows,J))->Sensor,
    right:j::Kernel<J>,nr:nat,rout:spec_fn((w::Rows,J))->e::Source<SR,T,K,B,C>)
    requires d>0,two::scale()>0,nl>0,nr>0,support::mass(h::laws(s))>0,
        h::valid::<N,_>(s,seq![],r::driver(install(p,z,sim)),start,fuel),normalized::priced::<N,_>(s,seq![],r::driver(install(p,z,sim)),start,fuel,d,caps),
        j::balanced(pop::rows(h::laws(s)),left,nl),j::balanced(pop::rows(h::laws(s)),right,nr),
    ensures ({
        let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
        let a=ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,z,sim,lout,lside);let b=ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,z,sim,rout,rside);
        let al=f::weight(l);let ar=f::weight(rr);let cl=e::cost(l,a);let cr=e::cost(rr,b);
        &&& al==nl*support::mass(ws) && ar==nr*support::mass(ws)
        &&& d*e::distance(e::ext(l,a)*ar,e::ext(rr,b)*al) <= al*ar*prices::total(caps)+d*(cl*ar+cr*al)
    }),
{
    let ws=h::laws(s);let rows=pop::rows(ws);let l=j::paired(rows,left);let rr=j::paired(rows,right);
    let a=ballots::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,z,sim,lout,lside);let b=ballots::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,z,sim,rout,rside);
    arm::<N,_,_,_,_,_,_,_>(s,true,p,start,fuel,left,nl,z,sim,lout,lside);arm::<N,_,_,_,_,_,_,_>(s,false,p,start,fuel,right,nr,z,sim,rout,rside);
    r::comparison::<N,_,_,_,_,_>(s,install(p,z,sim),start,fuel,d,caps);
    let m=support::mass(ws);let fee=prices::total(caps);let al=f::weight(l);let ar=f::weight(rr);
    let v=h::score::<N,_>(s,seq![],r::driver(install(p,z,sim)),start,fuel,true);let w=h::score::<N,_>(s,seq![],r::driver(install(p,z,sim)),start,fuel,false);
    let n=nl*nr*m;
    assert(e::mid(l,a)*ar==v*n && e::mid(rr,b)*al==w*n) by(nonlinear_arith)
        requires e::mid(l,a)==nl*v,e::mid(rr,b)==nr*w,ar==nr*m,al==nl*m,n==nl*nr*m;
    scale(v,w,n);let gap=traffic::dist(v,w);
    assert(d*(gap*n)<=al*ar*fee) by(nonlinear_arith) requires d*gap<=m*fee,n==nl*nr*m,al==nl*m,ar==nr*m;
    e::compose(l,rr,a,b,d,al*ar*fee);
}
}
