//! Launches, addressed byte reads and private receipt returns on a single V2 history.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::{self,Address},delivery as d,duplex::Frame,joint,joint_view as j,noise,
    probability::Population,queue_game as e,routing as r,service,stopped,two,workers as w,traffic};
verus! {
pub enum Action {NextLaunch,Read(r::Read),Receive(Address,j::Policy,service::Input),Poll(Address),Confirm(Address,service::Input)}
pub enum Public {Launched(nat),Read(r::Read,r::Answer),Delivery(d::Public),Confirmation(Address,Seq<u8>,bool)}
pub type Trace=joint::History<Public>;
pub struct Schedule {pub env:joint::Env<Public,()>,pub host:joint::Host<Public,Action>,pub test:spec_fn(Trace)->bool}
pub type Frames=(Frame,Frame);
pub struct State {
    pub h:Trace,pub c:Seq<r::Cursor>,pub queue:d::State,pub seen:Seq<Frames>,
    pub pending:Map<e::Address,(j::Policy,Frame,Frame)>,
}
pub struct Cut {pub state:State,pub left:nat,pub waiting:bool}
pub open spec fn initial(queue:e::State<()>)->State {
    State{h:seq![],c:seq![],queue:(queue,Map::empty()),seen:seq![],pending:Map::empty()}
}
pub open spec fn log(s:State,signal:Seq<u8>,public:Public,private:Seq<joint::PrivateReply>)->State {
    State{h:s.h.push(joint::Round{signal,public,private}),..s}
}
pub open spec fn record(seen:Seq<Frames>,pos:r::Cursor,q:r::Read,a:r::Answer)->Seq<Frames> {
    match a {
        r::Answer::Bytes(b,_) if q.address<seen.len() && (pos.phase==3 || pos.phase==4)=>{
            let i=q.address as int;let (req,resp)=seen[i];
            seen.update(i,if pos.phase==3 {(Some(j::bytes(req)+b),resp)}else{(req,Some(j::bytes(resp)+b))})
        },_=>seen,
    }
}
// Only bytes delivered by previous Read events populate these frames.
pub open spec fn published(s:State)->w::Views {
    s.seen.map(|_:int,pair:Frames|two::View{history:stopped::History{offer:None,first:None,second:None},traffic:Some(pair)})
}
pub open spec fn eligible(s:State,idx:Seq<Address>,a:Address)->bool {
    a.socket<s.c.len() && s.c[a.socket as int].phase==5 && d::bound(idx,published(s),a)
}
pub open spec fn through(p:j::Policy)->j::Policy {
    j::Policy{request:j::through(),response:|_:Seq<u8>|j::through(),..p}
}
pub open spec fn advance<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,signal:Seq<u8>,act:Action)->State {
    match act {
        Action::NextLaunch=>if s.c.len()<v.len() {
            log(State{c:s.c.push(r::origin()),seen:s.seen.push((None,None)),..s},signal,Public::Launched(s.c.len()),seq![])
        }else{s},
        Action::Read(q)=>{
            let view=v.take(s.c.len() as int);let a=r::answer(view,s.c,q);
            let pos=if q.address<s.c.len(){s.c[q.address as int]}else{r::origin()};
            log(State{c:r::next(s.c,q,a),seen:record(s.seen,pos,q,a),..s},signal,Public::Read(q,a),seq![])
        },
        Action::Receive(a,p,input)=>{
            if !eligible(s,idx,a) {log(s,signal,Public::Delivery(d::Public::Refused(a)),seq![])}else{
                let policy=through(p);let v=published(s);let k=addressed::key(a);
                let (next,pubout,private)=d::step::<D>(v,idx,s.queue,d::Action::Receive(a,policy,input));
                let (req,resp)=d::packets(v[a.socket as int],policy);
                let pending=match pubout {
                    d::Public::Receive(_,o) if resp.is_some() && input(o.request,o.response,o.written).is_none()=>
                        s.pending.insert(k,(policy,req,resp)),_=>s.pending,
                };
                log(State{queue:next,pending,..s},signal,Public::Delivery(pubout),private)
            }
        },
        Action::Poll(a)=>{
            let (next,pubout,private)=d::step::<D>(published(s),idx,s.queue,d::Action::Poll(a));
            log(State{queue:next,..s},signal,Public::Delivery(pubout),private)
        },
        Action::Confirm(a,input)=>{
            let k=addressed::key(a);
            if !eligible(s,idx,a) || !s.pending.contains_key(k) {log(s,signal,Public::Delivery(d::Public::Refused(a)),seq![])}
            else {
                let (p,q,r)=s.pending[k];let o=service::observe::<D>(p,input,q,r).0;
                if input(o.request,o.response,o.written).is_none() {log(s,signal,Public::Delivery(d::Public::Refused(a)),seq![])}
                else {log(State{pending:s.pending.remove(k),..s},signal,Public::Confirmation(a,o.received,o.confirmed),seq![])}
            }
        }
    }
}
pub open spec fn decision(s:State,z:Schedule)->Option<(Seq<u8>,Action)> {
    match (z.env)(s.h) {None=>None,Some((_,signal))=>Some((signal,(z.host)(joint::host_history(s.h),signal)))}
}
pub open spec fn walk<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,z:Schedule,fuel:nat)->Cut decreases fuel {
    if fuel==0 {Cut{state:s,left:0,waiting:false}}else{match decision(s,z) {
        None=>Cut{state:s,left:fuel,waiting:false},Some((signal,a))=>
            if a is NextLaunch && s.c.len()>=v.len() {Cut{state:s,left:fuel,waiting:true}}
            else {walk::<D>(v,idx,advance::<D>(v,idx,s,signal,a),z,(fuel-1) as nat)}
    }}
}
pub open spec fn tester<D:Hash>(idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat)->w::Test {
    |v:w::Views|(z.test)(walk::<D>(v,idx,initial(q),z,n).state.h)
}
pub proof fn access<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,b:Seq<u8>,a:Action)
    requires s.c.len()<=v.len(),s.c.len()==s.seen.len(),r::valid(v.take(s.c.len() as int),s.c),d::consistent(s.queue),
        !(a is NextLaunch) || s.c.len()<v.len(),
    ensures ({
        let t=advance::<D>(v,idx,s,b,a);
        &&& t.h.len()==s.h.len()+1 && t.h.drop_last()==s.h && t.h.last().signal==b
        &&& t.seen.len()==t.c.len() && t.c.len()==s.c.len()+(if a is NextLaunch{1nat}else{0nat})
        &&& r::valid(v.take(t.c.len() as int),t.c) && d::consistent(t.queue)
        &&& !(a is Receive) ==> t.h.last().private.len()==0
        &&& a is Confirm ==> t.queue==s.queue
        &&& match a {Action::Receive(addr,_,_)=>!eligible(s,idx,addr) ==> t.queue==s.queue && t.h.last().private.len()==0,_=>true}
    }),
{
    match a {
        Action::NextLaunch=>{
            let online=crate::online::State{log:seq![],cursors:s.c};crate::online::launch_step(v,online);
        },
        Action::Read(q)=>r::progress(v.take(s.c.len() as int),s.c,q),
        Action::Poll(addr)=>d::preserved::<D>(published(s),idx,s.queue,d::Action::Poll(addr)),
        Action::Receive(addr,p,input)=>if eligible(s,idx,addr){
            d::preserved::<D>(published(s),idx,s.queue,d::Action::Receive(addr,through(p),input));
        },
        _=>{},
    }
    assert(advance::<D>(v,idx,s,b,a).h.drop_last() =~= s.h);
}
pub proof fn confirmation<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,b:Seq<u8>,a:Address,input:service::Input)
    requires eligible(s,idx,a),s.pending.contains_key(addressed::key(a)),
        ({let (p,q,r)=s.pending[addressed::key(a)];let o=service::observe::<D>(p,input,q,r).0;input(o.request,o.response,o.written).is_some()}),
    ensures ({
        let t=advance::<D>(v,idx,s,b,Action::Confirm(a,input));let(p,q,r)=s.pending[addressed::key(a)];
        let o=service::observe::<D>(p,input,q,r).0;
        &&& t.h.last().public==Public::Confirmation(a,o.received,o.confirmed)
        &&& t.queue==s.queue && t.h.last().private.len()==0 && !t.pending.contains_key(addressed::key(a))
        &&& advance::<D>(v,idx,t,b,Action::Confirm(a,input)).h.last().public==Public::Delivery(d::Public::Refused(a))
    }),
{}
pub proof fn rows<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,z:Schedule,n:nat)
    requires s.c.len()<=v.len(),s.c.len()==s.seen.len(),r::valid(v.take(s.c.len() as int),s.c),d::consistent(s.queue),
    ensures ({
        let cut=walk::<D>(v,idx,s,z,n);let t=cut.state;
        &&& t.seen.len()==t.c.len() && s.c.len()<=t.c.len()<=v.len() && d::consistent(t.queue)
        &&& r::valid(v.take(t.c.len() as int),t.c) && s.h.is_prefix_of(t.h)
        &&& t.h.len()+cut.left==s.h.len()+n
        &&& cut.waiting ==> cut.left>0 && t.c.len()==v.len() && decision(t,z).unwrap().1 is NextLaunch && decision(t,z).is_some()
    }),decreases n,
{
    if n>0 {if let Some((b,a))=decision(s,z) {if !(a is NextLaunch) || s.c.len()<v.len() {
        access::<D>(v,idx,s,b,a);let t=advance::<D>(v,idx,s,b,a);rows::<D>(v,idx,t,z,(n-1) as nat);
        assert(s.h.is_prefix_of(t.h));assert(s.h.is_prefix_of(walk::<D>(v,idx,t,z,(n-1) as nat).state.h));
    }}}
}
pub proof fn extension<D:Hash>(v:w::Views,more:w::Views,idx:Seq<Address>,s:State,z:Schedule,n:nat)
    requires v.is_prefix_of(more),s.c.len()<=v.len(),s.c.len()==s.seen.len(),r::valid(v.take(s.c.len() as int),s.c),d::consistent(s.queue),
    ensures ({
        let cut=walk::<D>(v,idx,s,z,n);walk::<D>(more,idx,s,z,n)==
            if cut.waiting {walk::<D>(more,idx,cut.state,z,cut.left)}else{cut}
    }),decreases n,
{
    if n>0 {if let Some((b,a))=decision(s,z) {if !(a is NextLaunch) || s.c.len()<v.len() {
        access::<D>(v,idx,s,b,a);let t=advance::<D>(v,idx,s,b,a);
        assert(v.take(s.c.len() as int) =~= more.take(s.c.len() as int));
        assert(advance::<D>(more,idx,s,b,a)==t);
        extension::<D>(v,more,idx,t,z,(n-1) as nat);
    }}}
}
pub struct Source {pub law:Population,pub choose:spec_fn(joint::HostHistory<Public>,Seq<u8>)->two::Following}
pub type Sources=Seq<Source>;
pub open spec fn prepared<D:Hash>(a:Source,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat)->w::Worker {
    w::Worker{law:a.law,choose:|v:w::Views|{
        let t=walk::<D>(v,idx,initial(q),z,n).state;let b=match decision(t,z){Some((b,_))=>b,None=>seq![]};
        (a.choose)(joint::host_history(t.h),b)
    }}
}
pub open spec fn roster<D:Hash>(s:Sources,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat)->w::Workers {
    s.map(|_:int,a:Source|prepared::<D>(a,idx,q,z,n))
}
pub struct Run {pub launched:w::Views,pub cut:Cut}
pub open spec fn online<P:noise::Primitives,D:Hash>(s:Sources,u:w::Rows,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat,b:bool)->Run
    decreases s.len(),
{
    if s.len()==0 {Run{launched:seq![],cut:walk::<D>(seq![],idx,initial(q),z,n)}}else{
        let prev=online::<P,D>(s.drop_last(),u.drop_last(),idx,q,z,n,b);
        if !prev.cut.waiting {prev}else{
            let t=prev.cut.state;let worker=s.last();let signal=decision(t,z).unwrap().0;
            let f=(worker.choose)(joint::host_history(t.h),signal);
            let view=two::project::<P>(two::start(worker.law,f),f.policies,u.last(),b);
            let next=prev.launched.push(view);Run{launched:next,cut:walk::<D>(next,idx,t,z,prev.cut.left)}
        }
    }
}
pub proof fn agrees<P:noise::Primitives,D:Hash>(s:Sources,u:w::Rows,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat,b:bool)
    ensures ({
        let view=w::views::<P>(roster::<D>(s,idx,q,z,n),u,b);
        let actual=online::<P,D>(s,u,idx,q,z,n,b);
        &&& actual.cut==walk::<D>(view,idx,initial(q),z,n)
        &&& actual.launched==view.take(actual.cut.state.c.len() as int)
    }),decreases s.len(),
{
    hide(two::project);hide(w::view);hide(advance);
    let start=initial(q);
    if s.len()==0 {
        let v=w::views::<P>(roster::<D>(s,idx,q,z,n),u,b);
        assert(v =~= Seq::<two::View>::empty());rows::<D>(v,idx,start,z,n);
    }else{
        let sub=s.drop_last();let saved=u.drop_last();
        let prior=roster::<D>(sub,idx,q,z,n);let ws=roster::<D>(s,idx,q,z,n);let worker=prepared::<D>(s.last(),idx,q,z,n);
        assert(ws.drop_last() =~= prior);assert(ws.last()==worker);
        let v=w::views::<P>(prior,saved,b);let more=v.push(w::view::<P>(worker,v,u.last(),b));
        assert(w::views::<P>(ws,u,b)==more) by {reveal(w::views);}
        agrees::<P,D>(sub,saved,idx,q,z,n,b);
        rows::<D>(v,idx,start,z,n);assert(v.is_prefix_of(more));extension::<D>(v,more,idx,start,z,n);
        let cut=walk::<D>(v,idx,start,z,n);let actual=online::<P,D>(sub,saved,idx,q,z,n,b);
        if cut.waiting {
            assert(actual.launched =~= v);
            let t=cut.state;let sig=decision(t,z).unwrap().0;
            assert(decision(t,z)==Some((sig,Action::NextLaunch)));
            reveal(w::view);
            assert(v.take(t.c.len() as int) =~= more.take(t.c.len() as int));
            access::<D>(more,idx,t,sig,Action::NextLaunch);
            let next=advance::<D>(more,idx,t,sig,Action::NextLaunch);
            rows::<D>(more,idx,next,z,(cut.left-1) as nat);
            let reached=walk::<D>(more,idx,next,z,(cut.left-1) as nat).state;
            assert(reached.c.len()==more.len());assert(more.take(reached.c.len() as int) =~= more);
        }else{
            assert(more.take(cut.state.c.len() as int) =~= v.take(cut.state.c.len() as int));
        }
    }
}
pub open spec fn count<P:noise::Primitives,D:Hash>(s:Sources,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat,b:bool)->nat {
    w::integrate(roster::<D>(s,idx,q,z,n),|u:w::Rows|w::value((z.test)(online::<P,D>(s,u,idx,q,z,n,b).cut.state.h)))
}
pub proof fn counted<P:noise::Primitives,D:Hash>(s:Sources,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat,b:bool)
    ensures count::<P,D>(s,idx,q,z,n,b)==w::endpoint::<P>(roster::<D>(s,idx,q,z,n),tester::<D>(idx,q,z,n),b),
{
    hide(online);hide(roster);hide(w::integrate);hide(w::value);hide(w::views);hide(walk);
    let ws=roster::<D>(s,idx,q,z,n);let test=tester::<D>(idx,q,z,n);
    let l=|u:w::Rows|w::value((z.test)(online::<P,D>(s,u,idx,q,z,n,b).cut.state.h));
    let r=|u:w::Rows|w::value(test(w::views::<P>(ws,u,b)));
    assert(l =~= r) by {assert forall|u:w::Rows|l(u)==#[trigger] r(u) by {agrees::<P,D>(s,u,idx,q,z,n,b);}}
}
pub proof fn compare<P:noise::Primitives,D:Hash>(s:Sources,idx:Seq<Address>,q:e::State<()>,z:Schedule,n:nat)
    requires w::good::<P>(roster::<D>(s,idx,q,z,n)),
    ensures ({
        let ws=roster::<D>(s,idx,q,z,n);let test=tester::<D>(idx,q,z,n);
        traffic::dist(two::scale()*count::<P,D>(s,idx,q,z,n,false),two::scale()*count::<P,D>(s,idx,q,z,n,true))
            <=w::cost::<P>(ws,test)
    }),
{w::comparison::<P>(roster::<D>(s,idx,q,z,n),tester::<D>(idx,q,z,n));
 counted::<P,D>(s,idx,q,z,n,false);counted::<P,D>(s,idx,q,z,n,true);}
}
