//! Adaptive addressed polls on actual projected worker traffic and a common genuine return queue.
use vstd::prelude::*;
use confined_boundary::effects::{self,Hash};
use crate::{addressed::{self,Address},duplex::Frame,joint,joint_view as j,noise,queue_game as e,
    service,two,workers as w,traffic};
verus! {
pub enum Action {
    Receive(Address,j::Policy,service::Input),
    Poll(Address),
}
pub enum Public { Refused(Address),Receive(Address,j::Public),Poll(Address) }
pub type State=(e::State<()>,Map<e::Address,bool>);
pub type Trace=joint::History<Public>;
pub struct Schedule {
    pub env:joint::Env<Public,()>,pub host:joint::Host<Public,Action>,pub test:spec_fn(Trace)->bool,
}
pub open spec fn bound(addrs:Seq<Address>,views:w::Views,a:Address)->bool {
    a.socket<views.len() && a.socket<addrs.len() && addrs[a.socket as int]==a
}
// A truncated or absent request suppresses the candidate response at the public transfer boundary.
pub open spec fn packets(v:two::View,p:j::Policy)->(Frame,Frame) {
    match v.traffic {None=>(None,None),Some((q,r))=>
        (q,if q.is_some() && j::project(q,p.request)==q {r}else{None})}
}
pub open spec fn step<D:Hash>(views:w::Views,addrs:Seq<Address>,s:State,act:Action)
    ->(State,Public,Seq<joint::PrivateReply>) {
    match act {
        Action::Receive(a,p,input)=>{
            let k=addressed::key(a);
            if !bound(addrs,views,a) || s.1.contains_key(k) { (s,Public::Refused(a),seq![]) }else{
                let (q,r)=packets(views[a.socket as int],p);
                let (o,done)=service::observe::<D>(p,input,q,r);
                let res=addressed::poll(s.0,a,done);
                ((res.0,s.1.insert(k,done)),Public::Receive(a,o),res.2)
            }
        },
        Action::Poll(a)=>{
            let k=addressed::key(a);
            if !bound(addrs,views,a) || !s.1.contains_key(k) { (s,Public::Refused(a),seq![]) }else{
                let res=addressed::poll(s.0,a,s.1[k]);
                ((res.0,s.1),Public::Poll(a),res.2)
            }
        },
    }
}
// Every remembered successful writer consumed its protected entry, or found no such entry.
pub open spec fn consistent(s:State)->bool {
    forall|k:e::Address| s.1.contains_key(k) && #[trigger] s.1[k] ==> !s.0.0.awaiting_receipt.contains_key(k)
}
pub proof fn preserved<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,a:Action)
    requires consistent(s),
    ensures consistent(step::<D>(v,idx,s,a).0),step::<D>(v,idx,s,a).0.0.1==s.0.1,
        a is Poll ==> step::<D>(v,idx,s,a).2.len()==0 && step::<D>(v,idx,s,a).0==s,
{
    match a {
        Action::Poll(_)=>{},
        Action::Receive(address,p,input)=>{
            let k=addressed::key(address);
            if bound(idx,v,address) && !s.1.contains_key(k) {
                let (q,r)=packets(v[address.socket as int],p);let done=service::observe::<D>(p,input,q,r).1;
                let out=step::<D>(v,idx,s,a).0;
                assert forall|j:e::Address|out.1.contains_key(j) && #[trigger] out.1[j]
                    implies !out.0.0.awaiting_receipt.contains_key(j) by {
                    if j!=k {assert(s.1[j]);}
                }
            }
        },
    }
}
pub proof fn delivery<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,a:Address,p:j::Policy,input:service::Input)
    requires bound(idx,v,a),!s.1.contains_key(addressed::key(a)),
    ensures ({
        let k=addressed::key(a);let (q,r)=packets(v[a.socket as int],p);let (o,done)=service::observe::<D>(p,input,q,r);
        let out=step::<D>(v,idx,s,Action::Receive(a,p,input));
        let issued=s.0.0.awaiting_receipt.contains_key(k);
        &&& out.1==Public::Receive(a,o)
        &&& out.2==if done && issued {seq![addressed::reply(a,s.0.0.awaiting_receipt[k].record)]}else{seq![]}
        &&& out.0.0.0.awaiting_receipt==if done && issued {s.0.0.awaiting_receipt.remove(k)} else {s.0.0.awaiting_receipt}
        &&& done ==> r.is_some() && o.response==r && o.written==effects::frame(D::digest(j::bytes(r).skip(4))@)
        &&& o.written.len()<36 || !(p.writer_ok)(j::bytes(o.request),j::bytes(r),o.written) ==> out.2.len()==0
        &&& o.confirmed && !done ==> out.2.len()==0
        &&& done && !o.confirmed && issued ==> out.2.len()==1
        &&& step::<D>(v,idx,out.0,Action::Poll(a)).2.len()==0
    }),
{}
// A returned service activation on this response can be matched independently of client writer success.
pub proof fn returned<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,a:Address,p:j::Policy,input:service::Input,
    wire:Seq<u8>,service_before:Seq<u8>,service_after:Seq<u8>,confirmed:bool,
    client_before:Seq<u8>,client_after:Seq<u8>,writer_ok:bool)
    requires bound(idx,v,a),!s.1.contains_key(addressed::key(a)),wire.len()>=4,
        packets(v[a.socket as int],p).1==Some(wire),
        crate::returned_receipt::observation(service_before,service_after,D::digest(wire.skip(4))@,confirmed),
        ({
            let q=packets(v[a.socket as int],p).0;let o=j::observe::<D>(p,q,Some(wire)).0;
            &&& input(o.request,o.response,o.written)==Some(service_after.skip(service_before.len() as int))
            &&& client_after==client_before+o.written
            &&& (p.writer_ok)(j::bytes(o.request),wire,o.written)==writer_ok
        }),
    ensures ({
        let q=packets(v[a.socket as int],p).0;
        let o=service::observe::<D>(p,input,q,Some(wire)).0;
        let out=step::<D>(v,idx,s,Action::Receive(a,p,input));
        let k=addressed::key(a);
        &&& out.1==Public::Receive(a,o) && o.confirmed==confirmed
        &&& o.received==service_after.skip(service_before.len() as int)
        &&& o.written==client_after.skip(client_before.len() as int)
        &&& out.2==if s.0.0.awaiting_receipt.contains_key(k) && o.response==Some(wire) &&
            client_after==client_before+effects::frame(D::digest(wire.skip(4))@) && writer_ok {
                seq![addressed::reply(a,s.0.0.awaiting_receipt[k].record)]
            }else{seq![]}
    }),
{
    let q=packets(v[a.socket as int],p).0;
    service::actual_read::<D>(p,input,q,wire,service_before,service_after,confirmed);
    delivery::<D>(v,idx,s,a,p,input);
    let o=service::observe::<D>(p,input,q,Some(wire)).0;
    assert(client_after.skip(client_before.len() as int) =~= o.written);
    let receipt=effects::frame(D::digest(wire.skip(4))@);
    assert((client_before+receipt).skip(client_before.len() as int) =~= receipt);
}
pub proof fn refused<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,a:Address,p:j::Policy,input:service::Input)
    requires !bound(idx,v,a),
    ensures step::<D>(v,idx,s,Action::Receive(a,p,input))==(s,Public::Refused(a),Seq::empty()),
        step::<D>(v,idx,s,Action::Poll(a))==(s,Public::Refused(a),Seq::empty()),
{}
pub open spec fn run<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,h:Trace,z:Schedule,n:nat)->Trace decreases n {
    if n==0 {h}else{match (z.env)(h) {
        None=>h,Some((_,signal))=>{
            let action=(z.host)(joint::host_history(h),signal);
            let (next,public,private)=step::<D>(v,idx,s,action);
            run::<D>(v,idx,next,h.push(joint::Round{signal,public,private}),z,(n-1) as nat)
        }
    }}
}
pub open spec fn silent_repolls(h:Trace)->bool {
    forall|i:int|0<=i<h.len() ==> (#[trigger] h[i].public is Receive) || h[i].private.len()==0
}
pub proof fn no_repeat<D:Hash>(v:w::Views,idx:Seq<Address>,s:State,h:Trace,z:Schedule,n:nat)
    requires consistent(s),silent_repolls(h),
    ensures silent_repolls(run::<D>(v,idx,s,h,z,n)),
    decreases n,
{
    if n>0 {
        if let Some((_,signal))=(z.env)(h) {
            let act=(z.host)(joint::host_history(h),signal);let (next,public,private)=step::<D>(v,idx,s,act);
            preserved::<D>(v,idx,s,act);
            assert(!(public is Receive) ==> private.len()==0) by {match act {Action::Receive(..)=>{},Action::Poll(..)=>{}}}
            let tail=h.push(joint::Round{signal,public,private});
            assert forall|i:int|0<=i<tail.len() implies (#[trigger] tail[i].public is Receive) || tail[i].private.len()==0
                by {if i<h.len() {assert(tail[i]==h[i]);}}
            no_repeat::<D>(v,idx,next,tail,z,(n-1) as nat);
        }
    }
}
pub proof fn host_input(z:Schedule,h:Trace,g:Trace,signal:Seq<u8>)
    requires h.len()==g.len(),forall|i:int|0<=i<h.len() ==> #[trigger] h[i].signal==g[i].signal && h[i].public==g[i].public,
    ensures (z.host)(joint::host_history(h),signal)==(z.host)(joint::host_history(g),signal),
{joint::host_prefix_equal(h,g);}
pub open spec fn tester<D:Hash>(idx:Seq<Address>,queue:e::State<()>,z:Schedule,n:nat)->w::Test {
    |v:w::Views|(z.test)(run::<D>(v,idx,(queue,Map::empty()),seq![],z,n))
}
pub proof fn compare<P:noise::Primitives,D:Hash>(s:w::Workers,idx:Seq<Address>,queue:e::State<()>,z:Schedule,n:nat)
    requires w::good::<P>(s),
    ensures ({
        let test=tester::<D>(idx,queue,z,n);
        let count=|bit:bool|w::integrate(s,|u:w::Rows|w::value((z.test)(run::<D>(
            w::views::<P>(s,u,bit),idx,(queue,Map::empty()),seq![],z,n))));
        traffic::dist(two::scale()*count(false),two::scale()*count(true))<=w::cost::<P>(s,test)
    }),
{
    let test=tester::<D>(idx,queue,z,n);
    w::comparison::<P>(s,test);
    assert forall|bit:bool| w::endpoint::<P>(s,test,bit)==w::integrate(s,|u:w::Rows|w::value((z.test)(
        run::<D>(w::views::<P>(s,u,bit),idx,(queue,Map::empty()),seq![],z,n)))) by {
        assert((|u:w::Rows|w::value(test(w::views::<P>(s,u,bit)))) =~= (|u:w::Rows|w::value((z.test)(
            run::<D>(w::views::<P>(s,u,bit),idx,(queue,Map::empty()),seq![],z,n)))));
    }
}
}
