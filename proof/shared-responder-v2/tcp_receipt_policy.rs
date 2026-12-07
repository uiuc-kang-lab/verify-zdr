//! Receipt-policy rounds on the returned physical send interface.
//! Local CPU progress can run between any two rounds without calling this module.
use super::{client, Checkpoint, Sessions, RawPort, ApplicationRoute, TrafficOracle, PublicProjection,
    Digest, Primitives, Handler, SecondReply, Ledger, Grant, original_recipient::Writers,
    general_receipt_observer::{self as observer, Trace, V2Arm, OriginalArm, Sample},
    generic_receipt_driver as driver, receipt_policy::{self, Policy}, receipt_tcp_projection as tcp};
use super::receipt_tcp_projection::{SendPort, Transfer, Call};
use application_scheduler::PrivateResponse;
use mixed_receipt::{Return, HostCall, RawWrite};
use owned_application::{PrivatePort, PrivateResult, borrowed_ideal_receipt::retry_private_port::LegacyStep};
#[cfg(verus_keep_ghost)]
use owned_application::borrowed_ideal_receipt::retry_private_port::quiet;
use vstd::prelude::*;

verus! {
pub open spec fn physical_window(window:Option<(bool,Seq<u8>)>)->Option<(bool,Seq<u8>)>{
    match window {Some((false,b)) if b.len()>0=>Some((false,b)), _=>None}
}
pub open spec fn from_transfer(t:Option<Transfer>)->Option<Return>{
    match t{Some(x)=>Some(Return::Write{address:x.address,offered:x.offered,raw:x.raw,bytes:x.bytes}),None=>None}
}
pub open spec fn only_sends<A>(t:Trace<A>)->bool {
    forall|i:int| 0<=i<t.rows().len() ==> {
        let x=#[trigger] t.rows()[i];
        physical_window(x.window)==x.window && !(x.raw matches Some(Return::Flush{..}))
    }
}
struct Sender<'a,Q:Policy>{policy:&'a Q, signal:&'a [u8], calls:Ghost<Seq<Call>>}
impl<'a,Q:Policy> Sender<'a,Q>{
    #[verifier::type_invariant]
    spec fn valid(&self)->bool{self.policy.valid()}
}
impl<'a,Q:Policy> SendPort for Sender<'a,Q>{
    closed spec fn calls(&self)->Seq<Call>{self.calls@}
    closed spec fn allows(&self,c:Call)->bool{
        receipt_policy::permitted(self.policy.laws(),self.policy.rounds(),self.signal@,HostCall::Write(c.0,c.1,c.2))
    }
    fn send(&mut self,label:usize,offered:usize)->(r:RawWrite){
        proof {use_type_invariant(&*self);}
        let r=self.policy.on_write(self.signal,label,offered);
        proof {self.calls=Ghost(self.calls@.push((label,offered,r)));}
        r
    }
}
fn raw(t:Option<Transfer>)->(r:Option<Return>) ensures r==from_transfer(t){
    match t{Some(x)=>Some(Return::Write{address:x.address,offered:x.offered,raw:x.raw,bytes:x.bytes}),None=>None}
}

/// There is a callback exactly for a nonempty physical send. Zero and errno are still returned calls.
proof fn source<Q:Policy>(policy:Q,signal:Seq<u8>,window:Option<(bool,Seq<u8>)>,actual:Option<Transfer>,
    calls:Seq<Call>)
    requires if let Some(label)=driver::choice(policy,signal){tcp::sent(Seq::empty(),calls,label,window,actual)}
             else{actual.is_none() && calls.len()==0},
        actual matches Some(t) ==> receipt_policy::permitted(policy.laws(),policy.rounds(),signal,HostCall::Write(t.address,t.offered,t.raw)),
    ensures driver::returned(policy,signal,physical_window(window),from_transfer(actual)),
        calls==match actual{Some(t)=>seq![t.call()],None=>Seq::empty()},
{
    if let Some(t)=actual{
        assert(t.exact(driver::choice(policy,signal).unwrap(),window));
        assert(calls =~= seq![t.call()]);
    }else{assert(calls =~= Seq::empty());}
}
proof fn keep<A>(t:Trace<A>,u:Trace<A>,x:Sample)
    requires observer::extended(t,u,x),only_sends(t),physical_window(x.window)==x.window,!(x.raw matches Some(Return::Flush{..})),
    ensures only_sends(u),
{
    assert forall|i:int| 0<=i<u.rows().len() implies ({
        let row=#[trigger] u.rows()[i];physical_window(row.window)==row.window && !(row.raw matches Some(Return::Flush{..}))
    }) by {if i<t.rows().len(){assert(u.rows()[i]==t.rows()[i]);}else{assert(u.rows()[i]==x);}}
}

pub fn v2<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,Q:Policy>(
    app:&mut Sessions<'p,C,N,R,H,P>,policy:&mut Q,signal:&[u8],private:Option<usize>,Ghost(t):Ghost<Trace<V2Arm>>,
)->(out:((Option<Return>,bool,Ghost<Option<PrivateResult<H>>>),Ghost<Trace<V2Arm>>))
    requires old(app).valid(),observer::aligned(t,*old(policy)),(t.environment())(t.history())==Some((private,signal@)),
    ensures final(app).valid(),final(app).log()==old(app).log(),observer::aligned(out.1@,*final(policy)),
        out.0.1==out.0.2@.is_some(),!(out.0.0 matches Some(Return::Flush{..})),
        only_sends(t) ==> only_sends(out.1@),private.is_none() ==> !out.0.1,
        out.0.0.is_some() && private==driver::choice(*old(policy),signal@) ==> !out.0.1,
        out.0.2@ matches Some(v) ==> private==Some(v.order().socket()) && v.valid::<C>(),
        ({let choice=driver::choice(*old(policy),signal@);
            let window=match choice{Some(s)=>physical_window(old(app).receipt_window(s)),None=>None};
            let delivered=super::v2_recipient::replies(out.0.2@);
            &&& driver::recorded(*old(policy),*final(policy),signal@,window,out.0.0)
            &&& observer::extended(t,out.1@,Sample{signal:signal@,wire:choice,private,raw:out.0.0,window,observed:delivered,authorized:delivered})
        }),
{
    let ghost before=*policy;
    let choice=policy.select(signal);
    let ghost w=match choice{Some(s)=>app.receipt_window(s),None=>None};
    let result={
        let mut port=Sender{policy:&*policy,signal,calls:Ghost(Seq::empty())};
        let net=match choice{Some(s)=>tcp::v2_wire(app,s,&mut port),None=>None};
        proof { source(before,signal@,w,net,port.calls()); }
        raw(net)
    };
    let (done,value)=match private{Some(s)=>tcp::v2_private(app,s),None=>(false,Ghost(None))};
    receipt_policy::record(policy,signal,&result);
    let ghost next;
    proof{
        let delivered=super::v2_recipient::replies(value@);
        let row=Sample{signal:signal@,wire:choice,private,raw:result,window:physical_window(w),observed:delivered,authorized:delivered};
        next=observer::observe(t,before,*policy,row);
        if only_sends(t){keep(t,next,row);}
    }
    ((result,done,value),Ghost(next))
}

pub fn original<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,Q:Policy>(
    writers:&mut Writers<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,policy:&mut Q,signal:&[u8],private:Option<usize>,
    Ghost(t):Ghost<Trace<OriginalArm>>,
)->(out:((Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>),Ghost<Trace<OriginalArm>>))
    where G::Reply:SecondReply,
    requires old(writers).valid(),old(ledger).valid(),observer::aligned(t,*old(policy)),(t.environment())(t.history())==Some((private,signal@)),
    ensures final(writers).valid(),final(ledger).valid(),observer::aligned(out.1@,*final(policy)),
        !(out.0.0 matches Some(Return::Flush{..})),only_sends(t) ==> only_sends(out.1@),
        out.0.2@.0==match private{Some(s)=>old(writers).grant(s),None=>None},out.0.2@.1.returned==out.0.1,
        private.is_none() ==> out.0.1.is_none() && out.0.2@.1==quiet(),
        out.0.2@.1.authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()),
        ({let choice=driver::choice(*old(policy),signal@);
            let window=match choice{Some(s)=>physical_window(old(writers).window(old(ledger),s)),None=>None};
            &&& driver::recorded(*old(policy),*final(policy),signal@,window,out.0.0)
            &&& observer::extended(t,out.1@,Sample{signal:signal@,wire:choice,private,raw:out.0.0,window,
                observed:out.0.2@.1.observed,authorized:out.0.2@.1.authorized})
        }),
{
    let ghost before=*policy;
    let choice=policy.select(signal);
    let ghost w=match choice{Some(s)=>writers.window(ledger,s),None=>None};
    let result={
        let mut port=Sender{policy:&*policy,signal,calls:Ghost(Seq::empty())};
        let net=match choice{Some(s)=>tcp::original_wire(writers,ledger,s,&mut port),None=>None};
        proof{ source(before,signal@,w,net,port.calls()); }
        raw(net)
    };
    let (value,delta)=match private{Some(s)=>tcp::original_private(writers,ledger,s),None=>(None,Ghost((None,quiet())))};
    receipt_policy::record(policy,signal,&result);
    let ghost next;
    proof{
        let row=Sample{signal:signal@,wire:choice,private,raw:result,window:physical_window(w),
            observed:delta@.1.observed,authorized:delta@.1.authorized};
        next=observer::observe(t,before,*policy,row);
        if only_sends(t){keep(t,next,row);}
    }
    ((result,value,delta),Ghost(next))
}
}
