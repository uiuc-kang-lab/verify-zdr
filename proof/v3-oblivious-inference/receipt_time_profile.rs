//! Isolated V3 epoch with an online, one-shot notification-receipt clock release.
use crate::{isolated_application as app,joint as j};
use vstd::prelude::*;
#[path="signed_receipt_order.rs"]
pub mod signed;

verus! {
pub type Stamp=Option<nat>;
pub type Candidate=Option<(bool,nat)>;
pub type View<O>=(app::View<O>,Stamp);
// The trusted receiver provides only a candidate for *this* epoch at this
// cut. Its private state and randomness can correlate with the bounded input.
pub type Receiver<R,A,O,K>=spec_fn(R,Seq<u8>,A,app::Action<O>,Option<bool>,K)->(R,Candidate);
pub type Drive<M,A,T,O>=spec_fn(M,Option<bool>,Stamp,A,T)->(M,app::Action<O>);
pub struct Real<M,R> {pub core:app::Real<M>,pub receiver:R,pub seen:Stamp}
pub struct Ideal<R> {pub core:app::IdealState,pub receiver:R,pub bit:Option<bool>,pub seen:Stamp}
pub struct Sim<M> {pub core:app::Sim<M>,pub seen:Stamp}
pub open spec fn retain<V>(old:Option<V>,fresh:Option<V>)->Option<V> {
    if fresh.is_some() {fresh} else {old}
}
pub open spec fn at_receipt(seen:Stamp,bit:Option<bool>,now:Candidate)->Stamp {
    match now {
        Some((b,t)) if seen.is_none() && bit==Some(b)=>Some(t),
        _=>None,
    }
}
pub open spec fn real<M,R,A,O,T,K>(drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address)
    ->j::World<Real<M,R>,(K,T),View<O>,Seq<u8>,A> {
    |s:Real<M,R>,u:Seq<u8>,a:A,c:(K,T)| {
        let d=|m:M,b:Option<bool>,a:A,t:T|drive(m,b,s.seen,a,t);
        let x=app::real(d,eval,done,addr)(s.core,u,a,c);
        let e=d(s.core.machine,s.core.latch,a,c.1).1;
        let (r,event)=recv(s.receiver,u,a,e,x.0.latch,c.0);
        let stamp=at_receipt(s.seen,x.0.latch,event);
        (Real{core:x.0,receiver:r,seen:retain(s.seen,stamp)},(x.1,stamp),x.2)
    }
}
pub open spec fn trusted<R,A,O,K>(recv:Receiver<R,A,O,K>,eval:app::Eval<K>,done:app::Finish<K>,
    addr:j::Address)->j::Functionality<Ideal<R>,Seq<u8>,A,app::Action<O>,K,(Option<bool>,Stamp)> {
    |s:Ideal<R>,u:Seq<u8>,a:A,e:app::Action<O>,k:K| {
        let x=app::functionality(eval,done,addr)(s.core,u,a,e,k);
        let bit=retain(s.bit,x.1);
        let (r,event)=recv(s.receiver,u,a,e,bit,k);
        let stamp=at_receipt(s.seen,bit,event);
        (Ideal{core:x.0,receiver:r,bit,seen:retain(s.seen,stamp)},(x.1,stamp),x.2)
    }
}
pub open spec fn simulator<M,R,A,O,T,K>(drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address)
    ->j::World<(Ideal<R>,Sim<M>),(K,T),View<O>,Seq<u8>,A> {
    j::ideal(
        |s:Sim<M>,a:A,t:T|drive(s.core.machine,s.core.bit,s.seen,a,t).1,
        trusted(recv,eval,done,addr),
        |s:Sim<M>,a:A,e:app::Action<O>,release:(Option<bool>,Stamp),t:T|{
            let bit=retain(s.core.bit,release.0);
            let take=e.op==app::Op::Receive && bit.is_some() && !s.core.closed;
            let core=app::Sim{machine:drive(s.core.machine,s.core.bit,s.seen,a,t).0,bit,
                closed:s.core.closed || e.op==app::Op::Receive || e.op==app::Op::Retire};
            (Sim{core,seen:retain(s.seen,release.1)},
             ((e.observation,release.0,if take {bit} else {None}),release.1))
        })
}
pub open spec fn corresponding<M,R>(s:Real<M,R>)->(Ideal<R>,Sim<M>) {
    let c=app::corresponding(s.core);
    (Ideal{core:c.0,receiver:s.receiver,bit:s.core.latch,seen:s.seen},Sim{core:c.1,seen:s.seen})
}
pub open spec fn valid<M,R>(s:Real<M,R>)->bool {
    &&& s.core.latch==Some(true) && !s.core.consumed ==> s.core.worker.record.is_some()
    &&& s.core.consumed ==> s.core.worker==app::empty()
}
pub proof fn one_step<M,R,A,O,T,K>(drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,s:Real<M,R>,u:Seq<u8>,a:A,c:(K,T))
    requires valid(s),
    ensures ({
        let x=real(drive,recv,eval,done,addr)(s,u,a,c);
        let y=simulator(drive,recv,eval,done,addr)(corresponding(s),u,a,c);
        &&& y.0==corresponding(x.0) && y.1==x.1 && y.2==x.2 && valid(x.0)
    }),
{
    let d=|m:M,b:Option<bool>,a:A,t:T|drive(m,b,s.seen,a,t);
    app::corresponding_step(d,eval,done,addr,s.core,u,a,c);
}
pub proof fn stopped_application<M,R,A,O,T,K>(drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,s:Real<M,R>,
    env:j::Env<View<O>,Seq<u8>>,host:j::Host<View<O>,A>,h:j::History<View<O>>,coins:Seq<(K,T)>)
    requires valid(s),
    ensures j::run(real(drive,recv,eval,done,addr),env,host,s,h,coins)==
        j::run(simulator(drive,recv,eval,done,addr),env,host,corresponding(s),h,coins),
    decreases coins.len(),
{
    if coins.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let w=real(drive,recv,eval,done,addr);
        one_step(drive,recv,eval,done,addr,s,cmd.0,a,coins[0]);
        let x=w(s,cmd.0,a,coins[0]);let row=j::advance(w,host,s,h,cmd,coins[0]).1;
        stopped_application(drive,recv,eval,done,addr,x.0,env,host,h.push(row),coins.skip(1));
    }
}
pub enum SealedReader { Waiting, Body(Seq<u8>), Closed }
pub type Decode=spec_fn(Seq<u8>)->Option<Seq<u8>>;
pub open spec fn sealed_recipient<S,C,P,A>(world:j::World<S,C,P,Seq<u8>,A>,addr:j::Address,decode:Decode)
    ->j::World<(S,SealedReader),C,P,crate::isolated_stream::Request,A> {
    |s:(S,SealedReader),req:crate::isolated_stream::Request,a:A,c:C| {
        let row=world(s.0,req.0,a,c);
        let r=match (s.1,crate::isolated_stream::handoff(row.2,addr)) {
            (SealedReader::Waiting,Some(record))=>match decode(record) {
                Some(body)=>SealedReader::Body(body),None=>SealedReader::Waiting,
            },
            (prior,_)=>prior,
        };
        let (next,reply)=match (r,req.1) {
            (_,crate::isolated_stream::Read::Close)=>(SealedReader::Closed,None),
            (SealedReader::Body(body),crate::isolated_stream::Read::UpTo(cap))=>{
                let (suffix,out)=crate::sealed_reader::sealed_piece(body,cap);
                (SealedReader::Body(suffix),Some(match out {None=>j::Reply::Closed,Some(v)=>j::Reply::Record(v)}))
            },
            (prior,_)=>(prior,None),
        };
        ((row.0,next),row.1,match reply {Some(v)=>seq![j::PrivateReply{address:addr,reply:v}],None=>seq![]})
    }
}
pub proof fn sealed_stopped_application<M,R,A,O,T,K>(drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,decode:Decode,s:Real<M,R>,reader:SealedReader,
    env:j::Env<View<O>,crate::isolated_stream::Request>,host:j::Host<View<O>,A>,
    h:j::History<View<O>>,coins:Seq<(K,T)>)
    requires valid(s),
    ensures j::run(sealed_recipient(real(drive,recv,eval,done,addr),addr,decode),env,host,(s,reader),h,coins)==
        j::run(sealed_recipient(simulator(drive,recv,eval,done,addr),addr,decode),env,host,
               (corresponding(s),reader),h,coins),
    decreases coins.len(),
{
    if coins.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let w=sealed_recipient(real(drive,recv,eval,done,addr),addr,decode);
        one_step(drive,recv,eval,done,addr,s,cmd.0.0,a,coins[0]);
        let (next,row)=j::advance(w,host,(s,reader),h,cmd,coins[0]);
        sealed_stopped_application(drive,recv,eval,done,addr,decode,next.0,next.1,env,host,h.push(row),coins.skip(1));
    }
}
// Concrete one-epoch specialization of the receipt-time experiment. Both
// request evaluation and post-handoff rendering use the pinned Qwen models.
pub proof fn sealed_qwen_epoch<M,R,A,O,T>(weights:Seq<f32>,drive:Drive<M,A,T,O>,recv:Receiver<R,A,O,bool>,
    done:app::Finish<bool>,addr:j::Address,m:M,receiver:R,env:j::Env<View<O>,crate::isolated_stream::Request>,
    host:j::Host<View<O>,A>,tape:Seq<(bool,T)>)
    ensures ({
        let eval=crate::isolated_qwen::evaluator(weights);
        let decode=|b:Seq<u8>|crate::sealed_reader::text(b);
        let s=Real{core:app::Real{machine:m,worker:app::empty(),latch:None,consumed:false},receiver,seen:None};
        j::run(sealed_recipient(real(drive,recv,eval,done,addr),addr,decode),env,host,
               (s,SealedReader::Waiting),Seq::empty(),tape)==
        j::run(sealed_recipient(simulator(drive,recv,eval,done,addr),addr,decode),env,host,
               (corresponding(s),SealedReader::Waiting),Seq::empty(),tape)
    }),
{
    let s=Real{core:app::Real{machine:m,worker:app::empty(),latch:None,consumed:false},receiver,seen:None};
    sealed_stopped_application(drive,recv,crate::isolated_qwen::evaluator(weights),done,addr,
        |b:Seq<u8>|crate::sealed_reader::text(b),s,SealedReader::Waiting,env,host,Seq::empty(),tape);
}
pub proof fn qwen_first_read<S,C,P,A>(w:j::World<S,C,P,Seq<u8>,A>,addr:j::Address,s:S,
    u:Seq<u8>,a:A,c:C,cap:nat)
    ensures ({
        let base=w(s,u,a,c);
        let record=crate::isolated_stream::handoff(base.2,addr);
        let text=crate::isolated_qwen::render(record);
        let row=sealed_recipient(w,addr,|b:Seq<u8>|crate::sealed_reader::text(b))(
            (s,SealedReader::Waiting),(u,crate::isolated_stream::Read::UpTo(cap)),a,c);
        &&& row.1==base.1
        &&& match text {
            None=>row.0.1==SealedReader::Waiting && row.2.len()==0,
            Some(body)=>{
                let (rest,out)=crate::sealed_reader::sealed_piece(body,cap);
                let reply=match out {Some(part)=>j::Reply::Record(part),None=>j::Reply::Closed};
                row.0.1==SealedReader::Body(rest) && row.2==seq![j::PrivateReply{address:addr,reply}]
            },
        }
    }),
{}
// The same rule applies to either readiness value. A missing event does not
// announce a future time, and a repeated receipt yields no second release.
pub proof fn disclosure_boundary(bit:bool,t:nat,repeat:nat)
    ensures at_receipt(None,Some(bit),None)==None,
        at_receipt(None,None,Some((bit,t)))==None,
        at_receipt(None,Some(bit),Some((!bit,t)))==None,
        at_receipt(None,Some(bit),Some((bit,t)))==Some(t),
        at_receipt(Some(t),Some(bit),Some((bit,repeat)))==None,
{}
// Two secret-dependent receipt times can disclose one whole private bit
// even with identical readiness and perfect simulation under this profile.
pub proof fn cost_of_disclosure(bit:bool,early:nat,late:nat)
    requires early<late,
    ensures at_receipt(None,Some(bit),Some((bit,early)))==Some(early)
        && at_receipt(None,Some(bit),Some((bit,late)))!=Some(early),
{}
}

verus! {
// A receiver can deliver the same readiness byte early or late solely
// as a function of a secret. At a public stop between those times the
// one-shot leakage prefix itself recovers the secret.
pub open spec fn example_receiver(secret:bool,bit:bool,now:nat,early:nat,late:nat)->Candidate {
    let at=if secret {early} else {late};
    if now==at {Some((bit,now))} else {None}
}
pub proof fn same_bit_prefix_discloses(secret:bool,bit:bool,early:nat,late:nat)
    requires early<late,
    ensures at_receipt(None,Some(bit),example_receiver(secret,bit,early,early,late)).is_some()==secret,
{}
// Finite-law accounting after establishing the same leakage marginal for
// this stopped strategy. Conditional rates are an analysis device only;
// no future timestamp enters the simulator's scheduling interface.
pub proof fn residual_advantage(n:nat,p:spec_fn(nat)->real,x:spec_fn(nat)->real,
        y:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires forall|i:nat|i<n ==> #[trigger] p(i)>=0real &&
        (p(i)>0real ==> -e(i)<=x(i)-y(i)<=e(i)),
    ensures ({
        let gap=crate::read_risk::avg(n,p,x)-crate::read_risk::avg(n,p,y);
        let fee=crate::read_risk::avg(n,p,e);
        -fee<=gap<=fee
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;residual_advantage(i,p,x,y,e);
        assert(crate::read_risk::avg(n,p,x)==crate::read_risk::avg(i,p,x)+p(i)*x(i));
        assert(crate::read_risk::avg(n,p,y)==crate::read_risk::avg(i,p,y)+p(i)*y(i));
        assert(crate::read_risk::avg(n,p,e)==crate::read_risk::avg(i,p,e)+p(i)*e(i));
        assert(-(p(i)*e(i))<=p(i)*x(i)-p(i)*y(i)<=p(i)*e(i)) by(nonlinear_arith)
            requires p(i)>=0real,p(i)>0real ==> -e(i)<=x(i)-y(i)<=e(i);
    }
}
}

verus! {
// Inspect only steps reached with a shared history. If both components
// differ in the first unequal row, charge that row to the receipt source.
pub enum FirstMismatch { Receipt, Remainder }
pub open spec fn first_mismatch<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    env:j::Env<View<O>,U>,host:j::Host<View<O>,A>,s:S,r:R,h:j::History<View<O>>,
    lc:Seq<C>,rc:Seq<T>)->Option<FirstMismatch>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() { None }
    else {
        let cmd=env(h).unwrap();
        let (sl,x)=j::advance(left,host,s,h,cmd,lc[0]);
        let (sr,y)=j::advance(right,host,r,h,cmd,rc[0]);
        if x.public.1!=y.public.1 { Some(FirstMismatch::Receipt) }
        else if x!=y { Some(FirstMismatch::Remainder) }
        else { first_mismatch(left,right,env,host,sl,sr,h.push(x),lc.skip(1),rc.skip(1)) }
    }
}

pub proof fn classify_prefix<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    env:j::Env<View<O>,U>,host:j::Host<View<O>,A>,s:S,r:R,h:j::History<View<O>>,
    lc:Seq<C>,rc:Seq<T>)
    requires lc.len()==rc.len(),
    ensures first_mismatch(left,right,env,host,s,r,h,lc,rc).is_none()
        ==j::first(left,right,env,host,s,r,h,lc,rc).is_none(),
    decreases lc.len(),
{
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (sl,x)=j::advance(left,host,s,h,cmd,lc[0]);
        let (sr,y)=j::advance(right,host,r,h,cmd,rc[0]);
        if x.public==y.public && x.private==y.private {
            assert(x==y);
            classify_prefix(left,right,env,host,sl,sr,h.push(x),lc.skip(1),rc.skip(1));
        }
    }
}

pub type Pair<S,R,C,T,O,U,A>=j::Pair<S,R,C,T,View<O>,U,A>;
pub open spec fn mismatch<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    p:Pair<S,R,C,T,O,U,A>)->Option<FirstMismatch> {
    first_mismatch(left,right,p.env,p.host,p.left,p.right,Seq::empty(),j::ltrial(p).tape,j::rtrial(p).tape)
}

pub open spec fn mismatch_charge(c:Option<FirstMismatch>)->real {
    (if c==Some(FirstMismatch::Receipt) {1real} else {0real})
    + (if c==Some(FirstMismatch::Remainder) {1real} else {0real})
}

// With normalized weights these averages are probabilities. The paired
// trials must have the real and ideal execution laws as their marginals.
pub proof fn online_prefix_bound<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    n:nat,weight:spec_fn(nat)->real,trial:spec_fn(nat)->Pair<S,R,C,T,O,U,A>)
    requires forall|i:nat| i<n ==> #[trigger] weight(i)>=0real,
    ensures ({
        let x=|i:nat| j::bit(left,j::ltrial(trial(i))) as real;
        let y=|i:nat| j::bit(right,j::rtrial(trial(i))) as real;
        let fee=|i:nat| mismatch_charge(mismatch(left,right,trial(i)));
        let gap=crate::read_risk::avg(n,weight,x)-crate::read_risk::avg(n,weight,y);
        -crate::read_risk::avg(n,weight,fee)<=gap<=crate::read_risk::avg(n,weight,fee)
    }),
{
    let x=|i:nat| j::bit(left,j::ltrial(trial(i))) as real;
    let y=|i:nat| j::bit(right,j::rtrial(trial(i))) as real;
    let fee=|i:nat| mismatch_charge(mismatch(left,right,trial(i)));
    assert forall|i:nat| i<n implies #[trigger] weight(i)>=0real &&
        (weight(i)>0real ==> -fee(i)<=x(i)-y(i)<=fee(i)) by {
        let p=trial(i);
        let lc=j::ltrial(p).tape; let rc=j::rtrial(p).tape;
        classify_prefix(left,right,p.env,p.host,p.left,p.right,Seq::empty(),lc,rc);
        j::exact_first(left,right,p.env,p.host,p.left,p.right,Seq::empty(),lc,rc);
        match mismatch(left,right,p) {
            None=>{ assert(x(i)==y(i)); assert(fee(i)==0real); },
            Some(FirstMismatch::Receipt)=>{ assert(fee(i)==1real); },
            Some(FirstMismatch::Remainder)=>{ assert(fee(i)==1real); },
        }
    }
    residual_advantage(n,weight,x,y,fee);
}
}

verus! {
// Observation of the first datagram, using the sample taken just after recv.
// A socket error or timeout supplies no datagram. recv(2) retains two bytes
// of oversized datagrams, enough to rule out a one-byte readiness record.
pub open spec fn dispatch_packet(target:nat,raw:Option<(Seq<u8>,nat)>)->Candidate {
    match raw {
        Some((bytes,t)) if t>=target && bytes.len()==1 && bytes[0]<=1 =>
            Some((bytes[0]==1,t)),
        _=>None,
    }
}

pub proof fn dispatch_receipt_support(target:nat,raw:Option<(Seq<u8>,nat)>,
    seen:Stamp,bit:Option<bool>,t:nat)
    ensures (at_receipt(seen,bit,dispatch_packet(target,raw))==Some(t)) ==
        (seen.is_none() && t>=target && (raw matches Some((bytes,at)) &&
            at==t && bytes.len()==1 &&
            ((bit==Some(true) && bytes[0]==1) || (bit==Some(false) && bytes[0]==0)))),
{}

// At a common cut strictly before the target, the two observers can have
// unrelated datagrams, clock samples, readiness bits and receipt histories.
pub proof fn no_early_receipt_difference(target:nat,cut:nat,
    a:Option<(Seq<u8>,nat)>,b:Option<(Seq<u8>,nat)>,sa:Stamp,sb:Stamp,
    ba:Option<bool>,bb:Option<bool>)
    requires cut<target, a matches Some((_,t)) ==> t<=cut,
        b matches Some((_,t)) ==> t<=cut,
    ensures at_receipt(sa,ba,dispatch_packet(target,a))==None,
        at_receipt(sb,bb,dispatch_packet(target,b))==None,
{}
}

verus! {
// None is a pending raw read. A terminal read supplies either a packet or
// a socket failure. After either terminal outcome the observer never retries.
pub type RawRead=Option<Option<(Seq<u8>,nat)>>;
pub type RawReceiver<R,A,O,K>=spec_fn(R,Seq<u8>,A,app::Action<O>,Option<bool>,K)->(R,RawRead);
pub open spec fn dispatch_receiver<R,A,O,K>(target:nat,read:RawReceiver<R,A,O,K>)
    ->Receiver<(R,bool),A,O,K> {
    |state:(R,bool),u:Seq<u8>,a:A,e:app::Action<O>,bit:Option<bool>,k:K| {
        if state.1 { (state,None) }
        else {
            let (next,outcome)=read(state.0,u,a,e,bit,k);
            let event=match outcome {Some(packet)=>dispatch_packet(target,packet),None=>None};
            ((next,outcome.is_some()),event)
        }
    }
}

pub proof fn dispatch_application_step<M,R,A,O,T,K>(target:nat,read:RawReceiver<R,A,O,K>,
    drive:Drive<M,A,T,O>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,
    s:Real<M,(R,bool)>,u:Seq<u8>,a:A,c:(K,T))
    requires valid(s),
    ensures ({
        let recv=dispatch_receiver(target,read);
        let x=real(drive,recv,eval,done,addr)(s,u,a,c);
        let y=simulator(drive,recv,eval,done,addr)(corresponding(s),u,a,c);
        &&& x.1==y.1 && x.2==y.2 && corresponding(x.0)==y.0 && valid(x.0)
        &&& x.1.1 matches Some(t) ==> t>=target && x.0.receiver.1
        &&& s.receiver.1 ==> x.1.1.is_none() && x.0.receiver==s.receiver
    }),
{
    one_step(drive,dispatch_receiver(target,read),eval,done,addr,s,u,a,c);
}
}

verus! {
// The credential is the kernel-reported process number at this receive,
// already decoded from a complete control message. Process identity and
// integrity of the enrolled sender are separate platform obligations.
pub struct CredentialPacket {
    pub pid:Option<nat>, pub bytes:Seq<u8>, pub sample:nat,
}
pub type CredentialRead=Option<Option<CredentialPacket>>;
pub open spec fn check_sender(enrolled:Option<nat>,outcome:CredentialRead)->RawRead {
    match outcome {
        None=>None,
        Some(Some(p)) if enrolled.is_some() && enrolled==p.pid && enrolled.unwrap()>0 =>
            Some(Some((p.bytes,p.sample))),
        _=>Some(None),
    }
}

pub proof fn wrong_sender_terminal<R,A,O,K>(target:nat,enrolled:Option<nat>,p:CredentialPacket,
    r:R,next:R,u:Seq<u8>,a:A,e:app::Action<O>,bit:Option<bool>,k:K)
    requires enrolled.is_none() || enrolled==Some(0nat) || enrolled!=p.pid,
    ensures ({
        let read:RawReceiver<R,A,O,K>=|_r:R,_u:Seq<u8>,_a:A,_e:app::Action<O>,_b:Option<bool>,_k:K|
            (next,check_sender(enrolled,Some(Some(p))));
        dispatch_receiver(target,read)((r,false),u,a,e,bit,k)==((next,true),None)
    }),
{}

// With an enrolled ID, acceptance is determined by the single receiving
// syscall's credential, byte and clock sample. No global condition on other
// senders, including later datagrams, enters this characterization.
pub proof fn credential_receipt_support(target:nat,enrolled:Option<nat>,p:CredentialPacket,
    seen:Stamp,bit:Option<bool>,t:nat)
    ensures ({
        let raw=check_sender(enrolled,Some(Some(p))).unwrap();
        (at_receipt(seen,bit,dispatch_packet(target,raw))==Some(t)) ==
            (enrolled.is_some() && enrolled.unwrap()>0 && p.pid==enrolled &&
             seen.is_none() && p.sample==t && t>=target && p.bytes.len()==1 &&
             ((bit==Some(true) && p.bytes[0]==1) || (bit==Some(false) && p.bytes[0]==0)))
    }),
{
    dispatch_receipt_support(target,check_sender(enrolled,Some(Some(p))).unwrap(),seen,bit,t);
}
}

verus! {
// The key is the 64-bit pidfs inode on this boot, obtained independently
// from the enrollment pidfd and the packet pidfd. A missing key fails closed.
pub open spec fn check_process(pid:Option<nat>,enrolled:Option<nat>,sender:Option<nat>,
    outcome:CredentialRead)->RawRead {
    if outcome.is_some() && (enrolled.is_none() || sender!=enrolled) {Some(None)}
    else {check_sender(pid,outcome)}
}

pub proof fn process_receipt_support<P>(child:P,subject:P,key:spec_fn(P)->nat,
    pid:Option<nat>,p:CredentialPacket,seen:Stamp,bit:Option<bool>,target:nat,t:nat)
    requires key(child)==key(subject) ==> child==subject,
    ensures ({
        let raw=check_process(pid,Some(key(child)),Some(key(subject)),Some(Some(p))).unwrap();
        (at_receipt(seen,bit,dispatch_packet(target,raw))==Some(t)) ==
            (child==subject && pid.is_some() && pid.unwrap()>0 && p.pid==pid &&
             seen.is_none() && p.sample==t && t>=target && p.bytes.len()==1 &&
             ((bit==Some(true) && p.bytes[0]==1) || (bit==Some(false) && p.bytes[0]==0)))
    }),
{
    credential_receipt_support(target,pid,p,seen,bit,t);
}

pub proof fn process_mismatch_terminal<R,A,O,K>(pid:Option<nat>,enrolled:Option<nat>,
    sender:Option<nat>,p:CredentialPacket,target:nat,r:R,next:R,u:Seq<u8>,a:A,
    e:app::Action<O>,bit:Option<bool>,k:K)
    requires enrolled.is_none() || enrolled!=sender,
    ensures ({
        let read:RawReceiver<R,A,O,K>=|_r:R,_u:Seq<u8>,_a:A,_e:app::Action<O>,_b:Option<bool>,_k:K|
            (next,check_process(pid,enrolled,sender,Some(Some(p))));
        dispatch_receiver(target,read)((r,false),u,a,e,bit,k)==((next,true),None)
    }),
{}
}

verus! {
use crate::{checkpoint_queue as fifo,atomic_receiver_game as receiver};

// Compare the deployed byte/PID/pidfd tests with a source that knows which
// queue entry came from the dispatcher. Both use the actual post-read clock.
pub proof fn dispatch_origin_cut(q:fifo::Queue,latched:bool,target:nat,t:nat,
    enrolled_pid:nat,reported_pid:Option<nat>,enrolled_key:nat,reported_key:Option<nat>)
    requires fifo::sound(q,latched),q.pending.len()>0,enrolled_pid>0,
    ensures ({
        let item=q.pending.first();
        let data=match item {
            fifo::Item::Notification(b)=>seq![receiver::wire(b)],
            fifo::Item::Foreign(bytes)=>bytes,
        };
        let p=CredentialPacket{pid:reported_pid,bytes:data,sample:t};
        let raw=check_process(Some(enrolled_pid),Some(enrolled_key),reported_key,Some(Some(p))).unwrap();
        let actual=dispatch_packet(target,raw);
        let genuine=if item is Notification && t>=target {Some((latched,t))} else {None};
        let identity=reported_pid==Some(enrolled_pid) && reported_key==Some(enrolled_key);
        &&& actual!=genuine <==> t>=target && match item {
            fifo::Item::Notification(_)=>!identity,
            fifo::Item::Foreign(bytes)=>identity && bytes.len()==1 && bytes[0]<=1,
        }
        &&& item is Notification && actual.is_some() ==> actual==Some((latched,t))
    }),
{
    if let fifo::Item::Notification(b)=q.pending.first() {
        receiver::head(q,latched,b);
        assert(seq![receiver::wire(b)][0]==receiver::wire(b));
    }
}
}

verus! {
// Only syscall records are indexed. Any ordering preserving task-local
// records is sufficient. The checker counts short returns and failed
// one-byte attempts as candidates, including writes to unrelated fds.
pub struct Sendto { pub requested:nat, pub returned:Option<nat> }
pub open spec fn candidate(r:Sendto)->bool {r.requested==1 || r.returned==Some(1nat)}
pub open spec fn census_count(rows:Seq<Sendto>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {census_count(rows.drop_last())+
        if candidate(rows.last()) {1nat} else {0nat}}
}
pub proof fn count_two_calls(rows:Seq<Sendto>,i:int,j:int)
    requires 0<=i<rows.len(),0<=j<rows.len(),candidate(rows[i]),candidate(rows[j]),
    ensures census_count(rows)>=1, i!=j ==> census_count(rows)>=2,
    decreases rows.len(),
{
    let last=rows.len()-1;
    let pre=rows.drop_last();
    if i<last && j<last {
        assert(pre[i]==rows[i] && pre[j]==rows[j]);
        count_two_calls(pre,i,j);
    } else {
        if i<last { assert(pre[i]==rows[i]); count_two_calls(pre,i,i); }
        if j<last { assert(pre[j]==rows[j]); count_two_calls(pre,j,j); }
    }
}

// For a one-byte packet actually attributable to a recorded sendto, the
// unique candidate fixes its origin even if the task has aliases for its
// descriptor or a receiver runs before the syscall returns.
pub proof fn recorded_sendto_receipt(rows:Seq<Sendto>,dispatcher:int,origin:int,
    q:fifo::Queue,latched:bool,t:nat,target:nat,pid:nat,key:nat)
    requires census_count(rows)==1,0<=dispatcher<rows.len(),candidate(rows[dispatcher]),
        0<=origin<rows.len(),candidate(rows[origin]),
        fifo::sound(q,latched),q.pending.len()>0,pid>0,
        origin==dispatcher ==> q.pending.first() is Notification,
    ensures origin==dispatcher, ({
        let b=match q.pending.first() {fifo::Item::Notification(v)=>v,_=>!latched};
        let p=CredentialPacket{pid:Some(pid),bytes:seq![receiver::wire(b)],sample:t};
        let raw=check_process(Some(pid),Some(key),Some(key),Some(Some(p))).unwrap();
        &&& b==latched
        &&& dispatch_packet(target,raw)==if t>=target {Some((latched,t))} else {None}
    }),
{
    count_two_calls(rows,dispatcher,origin);
    if let fifo::Item::Notification(b)=q.pending.first() {
        receiver::head(q,latched,b);
        assert(seq![receiver::wire(b)][0]==receiver::wire(b));
    }
}
}

verus! {
// Classify by destination at the kernel's file lookup. 'Other' includes
// closed descriptors and streams unrelated to the public datagram receiver.
// A binding event records an effective change (including close or dup2);
// an unsuccessful operation contributes no event.
pub enum TicketRoute { TicketStream, PublicDatagram, Other }
pub struct Binding {pub fd:nat,pub route:TicketRoute}
pub open spec fn last_binding(events:Seq<Binding>,fd:nat)->Option<TicketRoute>
    decreases events.len(),
{
    if events.len()==0 {None}
    else if events.last().fd==fd {Some(events.last().route)}
    else {last_binding(events.drop_last(),fd)}
}
pub open spec fn table_after(initial:spec_fn(nat)->TicketRoute,events:Seq<Binding>,fd:nat)->TicketRoute
    decreases events.len(),
{
    if events.len()==0 {initial(fd)}
    else {
        let last=events.last();
        if last.fd==fd {last.route} else {table_after(initial,events.drop_last(),fd)}
    }
}
pub proof fn lookup_binding(initial:spec_fn(nat)->TicketRoute,events:Seq<Binding>,fd:nat)
    ensures table_after(initial,events,fd)==last_binding(events,fd).unwrap_or(initial(fd)),
    decreases events.len(),
{
    if events.len()>0 {lookup_binding(initial,events.drop_last(),fd);}
}

// On successful F_DUPFD_CLOEXEC the fresh descriptor references the same
// open file description as stdin at duplication. Only changes before the
// actual write lookup matter, even when the table changes before return.
pub proof fn ticket_write_destination(initial:spec_fn(nat)->TicketRoute,
    before_dup:Seq<Binding>,port:nat,before_write:Seq<Binding>)
    requires initial(0)==TicketRoute::TicketStream,port>=3,
    ensures ({
        let source=table_after(initial,before_dup,0);
        let duplicated=|fd:nat| if fd==port {source} else {table_after(initial,before_dup,fd)};
        let at_write=table_after(duplicated,before_write,port);
        let recent=last_binding(before_write,port);
        let prior=last_binding(before_dup,0);
        &&& (at_write==TicketRoute::PublicDatagram) ==
            (recent==Some(TicketRoute::PublicDatagram) ||
             (recent.is_none() && prior==Some(TicketRoute::PublicDatagram)))
        &&& (at_write==TicketRoute::TicketStream) ==
            (recent==Some(TicketRoute::TicketStream) ||
             (recent.is_none() && (prior.is_none() || prior==Some(TicketRoute::TicketStream))))
    }),
{
    lookup_binding(initial,before_dup,0);
    let source=table_after(initial,before_dup,0);
    let duplicated=|fd:nat| if fd==port {source} else {table_after(initial,before_dup,fd)};
    lookup_binding(duplicated,before_write,port);
}
}

verus! {
// One row per effective byte transfer, including untraced producers. A
// syscall row counts its entire positive return on its one destination.
// The mass premise models a lossless stream observed exclusively to EOF.
pub enum TicketProducer { CoordinatorWrite, DispatcherSend, OtherRecorded, Untraced }
pub struct TicketTransfer {pub source:TicketProducer,pub accepted:nat,pub on_stream:bool,pub issued:nat}
pub open spec fn stream_mass(rows:Seq<TicketTransfer>)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {stream_mass(rows.drop_last())+
        if rows.last().on_stream {rows.last().accepted} else {0nat}}
}
pub proof fn ticket_contributor(rows:Seq<TicketTransfer>,i:int)
    requires 0<=i<rows.len(),rows[i].on_stream,
    ensures rows[i].accepted<=stream_mass(rows),
    decreases rows.len(),
{
    if i+1<rows.len() {
        assert(rows.drop_last()[i]==rows[i]);
        ticket_contributor(rows.drop_last(),i);
    }
}

// origin denotes the row that supplied the observed byte. A read can
// precede syscall return, so causality uses issuance and never return time.
pub proof fn early_ticket_origin(rows:Seq<TicketTransfer>,origin:int,observed:nat,target:nat)
    requires 0<=origin<rows.len(),rows[origin].on_stream,rows[origin].accepted>0,
        stream_mass(rows)==1, rows[origin].issued<=observed,observed<target,
        forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).source==TicketProducer::DispatcherSend
            ==> rows[i].issued>=target,
        forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).source==TicketProducer::OtherRecorded
            ==> rows[i].accepted!=1,
    ensures rows[origin].accepted==1,
        rows[origin].source==TicketProducer::CoordinatorWrite || rows[origin].source==TicketProducer::Untraced,
{
    ticket_contributor(rows,origin);
}
}

verus! {
// Each accepted byte belongs to the single file resolved for its transfer.
// The deployment interpretation of FileKey requires a live pinned inode.
pub struct FileKey {pub device:nat,pub inode:nat}
pub proof fn two_ticket_transfers(rows:Seq<TicketTransfer>,i:int,j:int)
    requires 0<=i<rows.len(),0<=j<rows.len(),i!=j,rows[i].on_stream,rows[j].on_stream,
    ensures rows[i].accepted+rows[j].accepted<=stream_mass(rows),
    decreases rows.len(),
{
    let last=rows.len()-1;
    let pre=rows.drop_last();
    if i<last {assert(pre[i]==rows[i]);}
    if j<last {assert(pre[j]==rows[j]);}
    if i==last {ticket_contributor(pre,j);}
    else if j==last {ticket_contributor(pre,i);}
    else {two_ticket_transfers(pre,i,j);}
}

// Keep all untraced producers in the sequence. An observed, successful
// coordinator write to the pinned endpoint consumes the full stream mass.
pub proof fn resolved_ticket_origin(rows:Seq<TicketTransfer>,files:Seq<FileKey>,
    write:int,origin:int,ticket:FileKey,notification:FileKey)
    requires files.len()==rows.len(),0<=write<rows.len(),0<=origin<rows.len(),
        ticket!=notification,files[write]==ticket,
        rows[write].on_stream==(files[write]==ticket),
        rows[write].source==TicketProducer::CoordinatorWrite,rows[write].accepted==1,
        rows[origin].on_stream,rows[origin].accepted>0,stream_mass(rows)==1,
    ensures files[write]!=notification,origin==write,rows[origin].source==TicketProducer::CoordinatorWrite,
{
    if write!=origin {two_ticket_transfers(rows,write,origin);}
}
}

verus! {
// Queue membership by packet instance, independent of contents and order.
// A distinct enqueue gets a fresh identity even if its storage is recycled.
pub enum DatagramOp { Insert(nat), SelectedRead(nat), OtherRemoval(nat), Preserve }
pub open spec fn packet_step(queue:Set<nat>,op:DatagramOp)->Set<nat> {
    match op {
        DatagramOp::Insert(id)=>queue.insert(id),
        DatagramOp::SelectedRead(id)=>queue.remove(id),
        DatagramOp::OtherRemoval(id)=>queue.remove(id),
        DatagramOp::Preserve=>queue,
    }
}
pub open spec fn packet_queue(queue:Set<nat>,steps:Seq<DatagramOp>)->Set<nat>
    decreases steps.len(),
{
    if steps.len()==0 {queue} else {packet_step(packet_queue(queue,steps.drop_last()),steps.last())}
}

// The final empty read is a retrospective witness. All packets except
// the dispatcher's may be reordered, dropped, or consumed elsewhere.
pub proof fn drained_dispatch_origin(queue:Set<nat>,steps:Seq<DatagramOp>,sent:nat,received:nat)
    requires queue.contains(sent),
        forall|i:int| 0<=i<steps.len() && (#[trigger] steps[i]) is SelectedRead ==>
            steps[i]==DatagramOp::SelectedRead(received),
    ensures !packet_queue(queue,steps).contains(sent) ==>
        sent==received || steps.contains(DatagramOp::OtherRemoval(sent)),
    decreases steps.len(),
{
    if steps.len()>0 {
        let pre=steps.drop_last();
        assert forall|i:int| 0<=i<pre.len() && (#[trigger] pre[i]) is SelectedRead implies
            pre[i]==DatagramOp::SelectedRead(received) by {assert(pre[i]==steps[i]);}
        drained_dispatch_origin(queue,pre,sent,received);
        let removed=DatagramOp::OtherRemoval(sent);
        if pre.contains(removed) {
            let i=choose|i:int|0<=i<pre.len() && pre[i]==removed;
            assert(steps[i]==removed);
        }
        if steps.last()==removed {assert(steps[steps.len()-1]==removed);}
    }
}
}

verus! {
pub proof fn drained_dispatch_timestamp(queue:Set<nat>,steps:Seq<DatagramOp>,sent:nat,received:nat,
    bytes:spec_fn(nat)->Seq<u8>,latched:bool,pid:nat,key:nat,stamp:nat,target:nat,seen:Stamp)
    requires queue.contains(sent),!packet_queue(queue,steps).contains(sent),
        !steps.contains(DatagramOp::OtherRemoval(sent)),
        forall|i:int| 0<=i<steps.len() && (#[trigger] steps[i]) is SelectedRead ==>
            steps[i]==DatagramOp::SelectedRead(received),
        bytes(sent)==seq![receiver::wire(latched)],pid>0,
    ensures ({
        let packet=CredentialPacket{pid:Some(pid),bytes:bytes(received),sample:stamp};
        let raw=check_process(Some(pid),Some(key),Some(key),Some(Some(packet))).unwrap();
        at_receipt(seen,Some(latched),dispatch_packet(target,raw))==
            if seen.is_none() && stamp>=target {Some(stamp)} else {None}
    }),
{
    drained_dispatch_origin(queue,steps,sent,received);
    assert(seq![receiver::wire(latched)][0]==receiver::wire(latched));
}
}

verus! {
// A cut can end immediately after the selected receive. 'None' means the
// analysis has no verified enqueue by that cut, including missing evidence.
pub struct EnqueueAudit {pub start:Set<nat>,pub steps:Seq<DatagramOp>,pub sent:nat}
pub enum OriginFee { Uncertified, OtherRemoval, StillQueued }
pub open spec fn origin_fee(a:Option<EnqueueAudit>)->Option<OriginFee> {
    match a {
        None=>Some(OriginFee::Uncertified),
        Some(w)=>if !w.start.contains(w.sent) {Some(OriginFee::Uncertified)}
            else if w.steps.contains(DatagramOp::OtherRemoval(w.sent)) {Some(OriginFee::OtherRemoval)}
            else if packet_queue(w.start,w.steps).contains(w.sent) {Some(OriginFee::StillQueued)}
            else {None},
    }
}

// Test outcomes differ here only through the source of the selected
// packet. Lack of an audit is always charged, including early host stops.
pub proof fn stopped_origin_budget(n:nat,p:spec_fn(nat)->real,audit:spec_fn(nat)->Option<EnqueueAudit>,
    selected:spec_fn(nat)->nat,left:spec_fn(nat)->bool,right:spec_fn(nat)->bool)
    requires forall|i:nat|i<n ==> #[trigger] p(i)>=0real,
        forall|i:nat|i<n && (#[trigger] audit(i)).is_some() ==> ({
            let w=audit(i).unwrap();
            &&& (forall|k:int| 0<=k<w.steps.len() && (#[trigger] w.steps[k]) is SelectedRead ==>
                     w.steps[k]==DatagramOp::SelectedRead(selected(i)))
            &&& (selected(i)==w.sent ==> left(i)==right(i))
        }),
    ensures ({
        let gap=crate::read_risk::avg(n,p,|i:nat|left(i) as int as real)
            -crate::read_risk::avg(n,p,|i:nat|right(i) as int as real);
        let fee=crate::read_risk::avg(n,p,|i:nat|if origin_fee(audit(i)).is_some(){1real}else{0real});
        -fee<=gap<=fee
    }),
{
    let x=|i:nat|left(i) as int as real;
    let y=|i:nat|right(i) as int as real;
    let f=|i:nat|if origin_fee(audit(i)).is_some(){1real}else{0real};
    assert forall|i:nat|i<n implies #[trigger] p(i)>=0real && (p(i)>0real ==> -f(i)<=x(i)-y(i)<=f(i)) by {
        if origin_fee(audit(i)).is_none() {
            let w=audit(i).unwrap();
            drained_dispatch_origin(w.start,w.steps,w.sent,selected(i));
        }
    }
    residual_advantage(n,p,x,y,f);
}
}

verus! {
// Logical event order, not clock ticks. Reusing a buffer address creates a
// new packet instance. Each instance occupies its address throughout its
// lifetime; allocation, enqueue and the successful copy lie within it.
pub struct PacketLife {pub addr:nat,pub birth:nat,pub end:nat}
pub struct QueueInsert {pub instance:nat,pub order:nat}
pub struct PacketCopy {
    pub life:spec_fn(nat)->PacketLife,pub rows:Seq<QueueInsert>,
    pub sent:nat,pub selected:nat,pub send_at:nat,pub selected_insert:nat,pub copy_at:nat,
}
pub open spec fn covered_copy(w:PacketCopy)->bool {
    let s=(w.life)(w.sent);let r=(w.life)(w.selected);
    &&& s.birth<=w.send_at<s.end && w.send_at<w.copy_at
    &&& r.birth<=w.selected_insert<w.copy_at<r.end
    &&& s.addr==r.addr
    &&& (w.sent!=w.selected ==> s.end<=r.birth || r.end<=s.birth)
    // A competing selected packet inserted on this queue during this
    // interval must have its insertion represented. Older enqueues
    // need no audit. Other queues and buffer addresses are unrestricted.
    &&& (w.send_at<w.selected_insert ==>
            w.rows.contains(QueueInsert{instance:w.selected,order:w.selected_insert}))
    &&& (forall|i:int| 0<=i<w.rows.len() && w.send_at<(#[trigger] w.rows[i]).order<w.copy_at
            ==> (w.life)(w.rows[i].instance).addr!=s.addr)
}
pub proof fn copied_dispatch_origin(w:PacketCopy)
    requires covered_copy(w),
    ensures w.selected==w.sent,
{
    if w.sent!=w.selected {
        assert(w.send_at<w.selected_insert);
        let sel=QueueInsert{instance:w.selected,order:w.selected_insert};
        let i=choose|i:int|0<=i<w.rows.len() && w.rows[i]==sel;
        assert((w.life)(w.rows[i].instance).addr==(w.life)(w.sent).addr);
    }
}

// An offline auditor can furnish a witness at the receiver cut. Neither
// the host's strategy nor the online simulator receives these fields.
pub struct CopyEvidence {
    pub copy:PacketCopy,pub bytes:spec_fn(nat)->Seq<u8>,pub latched:bool,pub pid:nat,pub key:nat,
    pub stamp:nat,pub target:nat,pub seen:Stamp,
}
// Each physical transition belongs to this address and epoch. The role
// checks express deployment ownership; arbitrary callers can try either
// operation. 'Idle' also covers a failed operation before queue mutation.
pub struct Owners {pub dispatcher:nat,pub receiver:nat}
pub enum ChannelOp { Send(nat,nat), Remove(nat), StopSender, Idle, Teardown }
pub type OwnedChannel=Option<fifo::Queue>;
pub open spec fn enrolled_channel()->OwnedChannel {
    Some(fifo::Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false})
}
pub open spec fn owned_step(q:OwnedChannel,o:Owners,b:bool,op:ChannelOp)->OwnedChannel {
    match (q,op) {
        (_,ChannelOp::Teardown)=>None,
        (Some(v),ChannelOp::Send(actor,cap)) if actor==o.dispatcher =>
            Some(fifo::advance(v,cap,b,fifo::Step::Send)),
        (Some(v),ChannelOp::Remove(actor)) if actor==o.receiver =>
            Some(fifo::advance(v,0,b,fifo::Step::Receive)),
        (Some(v),ChannelOp::StopSender)=>Some(fifo::advance(v,0,b,fifo::Step::StopSender)),
        _=>q,
    }
}
pub proof fn exclusive_authority(q:OwnedChannel,o:Owners,b:bool,actor:nat,cap:nat,op:ChannelOp)
    ensures actor!=o.dispatcher ==> owned_step(q,o,b,ChannelOp::Send(actor,cap))==q,
        actor!=o.receiver ==> owned_step(q,o,b,ChannelOp::Remove(actor))==q,
        owned_step(q,o,b,ChannelOp::Teardown).is_none(),
        owned_step(None,o,b,op).is_none(),
{}
pub open spec fn owned_prefix(o:Owners,b:bool,ops:Seq<ChannelOp>)->OwnedChannel
    decreases ops.len(),
{
    if ops.len()==0 {enrolled_channel()}
    else {owned_step(owned_prefix(o,b,ops.drop_last()),o,b,ops.last())}
}
pub open spec fn exclusive_inventory(q:OwnedChannel,b:bool)->bool {
    match q {
        None=>true,
        Some(v)=>v.received+v.pending==if v.sent {seq![fifo::Item::Notification(b)]} else {Seq::empty()},
    }
}
pub proof fn exclusive_prefix(o:Owners,b:bool,ops:Seq<ChannelOp>)
    ensures exclusive_inventory(owned_prefix(o,b,ops),b),
    decreases ops.len(),
{
    if ops.len()>0 {
        let pre=ops.drop_last();
        exclusive_prefix(o,b,pre);
        if let Some(v)=owned_prefix(o,b,pre) {
            let after=owned_step(Some(v),o,b,ops.last());
            if let Some(w)=after {
                match ops.last() {
                    ChannelOp::Send(actor,cap) if actor==o.dispatcher && !v.sent && !v.stopped && v.pending.len()<cap =>{
                        assert(w.received+w.pending =~= (v.received+v.pending).push(fifo::Item::Notification(b)));
                    },
                    ChannelOp::Remove(actor) if actor==o.receiver && v.pending.len()>0 =>{
                        assert(w.received+w.pending =~= v.received+v.pending);
                    },
                    _=>{},
                }
            }
        }
    } else {assert(Seq::<fifo::Item>::empty()+Seq::empty() =~= Seq::empty());}
}
pub open spec fn removed_item(q:OwnedChannel,o:Owners,actor:nat)->Option<fifo::Item> {
    match q {
        Some(v) if actor==o.receiver && v.pending.len()>0=>Some(v.pending.first()),
        _=>None,
    }
}
pub proof fn exclusive_receive(o:Owners,b:bool,ops:Seq<ChannelOp>,actor:nat)
    ensures ({
        let before=owned_prefix(o,b,ops);
        let item=removed_item(before,o,actor);
        item.is_some() ==> item==Some(fifo::Item::Notification(b)) && actor==o.receiver &&
            before.unwrap().received.len()==0 &&
            owned_step(before,o,b,ChannelOp::Remove(actor)).unwrap().pending.len()==0
    }),
{
    exclusive_prefix(o,b,ops);
    if let Some(q)=owned_prefix(o,b,ops) {
        if q.pending.len()>0 {
            let all=q.received+q.pending;
            assert(all.len()==q.received.len()+q.pending.len());
            assert(all[q.received.len() as int]==q.pending.first());
        }
    }
}

// The prefix ends just before unlink. The actual copy, validation and
// clock sample can follow at different cuts. Only a qualified receipt
// with a faithful online release can use this witness.
pub struct OwnedReceipt {
    pub owners:Owners,pub ops:Seq<ChannelOp>,pub reader:nat,pub bit:bool,
    pub target:nat,pub stamp:nat,pub seen:Stamp,
}
pub open spec fn owned_packet(w:OwnedReceipt)->Option<(Seq<u8>,nat)> {
    match removed_item(owned_prefix(w.owners,w.bit,w.ops),w.owners,w.reader) {
        Some(fifo::Item::Notification(b))=>Some((seq![receiver::wire(b)],w.stamp)),
        Some(fifo::Item::Foreign(raw))=>Some((raw,w.stamp)),
        None=>None,
    }
}
pub open spec fn owned_stamps(w:OwnedReceipt,left:Stamp,right:Stamp)->bool {
    &&& owned_packet(w).is_some()
    &&& left==at_receipt(w.seen,Some(w.bit),dispatch_packet(w.target,owned_packet(w)))
    &&& right==if w.seen.is_none() && w.stamp>=w.target {Some(w.stamp)} else {None}
}
pub proof fn exclusive_qualified_receipt(w:OwnedReceipt)
    requires owned_packet(w).is_some(),
    ensures ({
        let left=at_receipt(w.seen,Some(w.bit),dispatch_packet(w.target,owned_packet(w)));
        let right=if w.seen.is_none() && w.stamp>=w.target {Some(w.stamp)} else {None};
        &&& left==right
        &&& owned_stamps(w,left,right)
    }),
{
    exclusive_receive(w.owners,w.bit,w.ops,w.reader);
    assert(seq![receiver::wire(w.bit)][0]==receiver::wire(w.bit));
}
// Competing readers can consume the sole notification. Preserve every
// removal in the queue projection, including failed copies after unlink.
pub open spec fn shared_read_step(q:OwnedChannel,o:Owners,b:bool,op:ChannelOp)->OwnedChannel {
    match (q,op) {
        (Some(v),ChannelOp::Remove(_))=>Some(fifo::advance(v,0,b,fifo::Step::Receive)),
        _=>owned_step(q,o,b,op),
    }
}
pub open spec fn shared_read_prefix(o:Owners,b:bool,ops:Seq<ChannelOp>)->OwnedChannel
    decreases ops.len(),
{
    if ops.len()==0 {enrolled_channel()} else {
        shared_read_step(shared_read_prefix(o,b,ops.drop_last()),o,b,ops.last())
    }
}
pub open spec fn queue_projection(o:Owners,ops:Seq<ChannelOp>)->Seq<ChannelOp>
    decreases ops.len(),
{
    if ops.len()==0 {seq![]} else {
        queue_projection(o,ops.drop_last()).push(match ops.last() {
            ChannelOp::Remove(_)=>ChannelOp::Remove(o.receiver),
            other=>other,
        })
    }
}
pub proof fn shared_read_refinement(o:Owners,b:bool,ops:Seq<ChannelOp>)
    ensures shared_read_prefix(o,b,ops)==owned_prefix(o,b,queue_projection(o,ops)),
    decreases ops.len(),
{
    if ops.len()>0 {
        let pre=queue_projection(o,ops.drop_last());
        shared_read_refinement(o,b,ops.drop_last());
        assert(queue_projection(o,ops).drop_last() =~= pre);
    }
}
// Only the actual enrolled receiver can qualify the selected cut. Other
// readers' identities and their observations stay in the original history.
pub proof fn shared_reader_receipt(w:OwnedReceipt)
    requires removed_item(shared_read_prefix(w.owners,w.bit,w.ops),w.owners,w.reader).is_some(),
    ensures ({
        let witness=OwnedReceipt{ops:queue_projection(w.owners,w.ops),..w};
        let packet=removed_item(shared_read_prefix(w.owners,w.bit,w.ops),w.owners,w.reader);
        let stamp=if w.seen.is_none() && w.stamp>=w.target {Some(w.stamp)} else {None};
        &&& packet==Some(fifo::Item::Notification(w.bit)) && w.reader==w.owners.receiver
        &&& receipt_certified(ReceiptEvidence::Owned(witness),stamp,stamp)
    }),
{
    shared_read_refinement(w.owners,w.bit,w.ops);
    let witness=OwnedReceipt{ops:queue_projection(w.owners,w.ops),..w};
    exclusive_receive(w.owners,w.bit,witness.ops,w.reader);
    exclusive_qualified_receipt(witness);
}
pub proof fn competing_reader_cuts(o:Owners,b:bool,other:nat)
    requires other!=o.receiver,
    ensures ({
        let send=ChannelOp::Send(o.dispatcher,1);
        let take=ChannelOp::Remove(other);
        let before=shared_read_prefix(o,b,seq![take,send]);
        let after=shared_read_prefix(o,b,seq![send,take]);
        &&& removed_item(before,o,o.receiver)==Some(fifo::Item::Notification(b))
        &&& removed_item(before,o,other).is_none()
        &&& removed_item(after,o,o.receiver).is_none()
    }),
{
    reveal_with_fuel(shared_read_prefix,3);
}
// Positions are local event ordinals starting at one. Zero denotes an
// absent event. No physical clock is shared between these order summaries.
pub struct ChannelOrder {pub admitted:nat,pub last_read:nat,pub stopped:bool,pub retired:bool}
pub open spec fn channel_order(o:Owners,ops:Seq<ChannelOp>)->ChannelOrder
    decreases ops.len(),
{
    if ops.len()==0 {ChannelOrder{admitted:0,last_read:0,stopped:false,retired:false}}
    else {
        let prev=channel_order(o,ops.drop_last());
        if prev.retired {prev} else {
            match ops.last() {
                ChannelOp::Send(actor,cap) if actor==o.dispatcher && cap>0 && !prev.stopped && prev.admitted==0 =>
                    ChannelOrder{admitted:ops.len(),..prev},
                ChannelOp::Remove(actor) if actor==o.receiver =>ChannelOrder{last_read:ops.len(),..prev},
                ChannelOp::StopSender=>ChannelOrder{stopped:true,..prev},
                ChannelOp::Teardown=>ChannelOrder{retired:true,..prev},
                _=>prev,
            }
        }
    }
}
pub proof fn owned_order_refinement(o:Owners,b:bool,ops:Seq<ChannelOp>)
    ensures ({
        let t=channel_order(o,ops);
        let q=owned_prefix(o,b,ops);
        &&& t.admitted<=ops.len() && t.last_read<=ops.len()
        &&& (t.admitted==t.last_read ==> t.admitted==0)
        &&& q.is_none()==t.retired
        &&& q matches Some(v) ==> {
            &&& v.sent==(t.admitted>0) && v.stopped==t.stopped
            &&& v.pending==if t.last_read<t.admitted {seq![fifo::Item::Notification(b)]} else {Seq::empty()}
        }
    }),
    decreases ops.len(),
{
    if ops.len()>0 {
        let pre=ops.drop_last();owned_order_refinement(o,b,pre);
        if let Some(v)=owned_prefix(o,b,pre) {
            match ops.last() {
                ChannelOp::Remove(actor) if actor==o.receiver && v.pending.len()>0 =>{
                    assert(v.pending.drop_first() =~= Seq::empty());
                },
                ChannelOp::Send(actor,cap) if actor==o.dispatcher && !v.sent && !v.stopped && cap>0 =>{
                    assert(v.pending.push(fifo::Item::Notification(b)) =~= seq![fifo::Item::Notification(b)]);
                },
                _=>{},
            }
        }
    }
}

// Inclusive bounds on local ordinals are enough at a read or a
// non-consuming observation. Positive ordinals uniquely name an operation.
pub struct OrderBand {pub admission_lo:nat,pub admission_hi:nat,pub read_lo:nat,pub read_hi:nat}
pub open spec fn encloses(b:OrderBand,t:ChannelOrder)->bool {
    b.admission_lo<=t.admitted<=b.admission_hi && b.read_lo<=t.last_read<=b.read_hi
}
pub open spec fn bounded_presence(b:OrderBand,retired:bool)->Option<bool> {
    if retired || b.admission_hi<=b.read_lo {Some(false)}
    else if b.admission_lo>0 && b.read_hi<=b.admission_lo {Some(true)}
    else {None}
}
pub open spec fn occupied(q:OwnedChannel)->bool {
    match q {Some(v)=>v.pending.len()>0,None=>false}
}
pub proof fn occupancy_from_order_bounds(o:Owners,bit:bool,ops:Seq<ChannelOp>,band:OrderBand)
    requires encloses(band,channel_order(o,ops)),
    ensures ({
        let answer=bounded_presence(band,channel_order(o,ops).retired);
        answer.is_some() ==> answer==Some(occupied(owned_prefix(o,bit,ops)))
    }),
{
    owned_order_refinement(o,bit,ops);
}
// A retired epoch cannot supply a packet. Include retirement in the
// admission marginal by assigning that cut the absent position zero.
pub open spec fn active_admission(t:ChannelOrder)->nat {if t.retired {0} else {t.admitted}}
pub open spec fn order_mass(n:nat,w:spec_fn(nat)->real,p:spec_fn(nat)->bool)->real
    decreases n,
{
    if n==0 {0real} else {let i=(n-1) as nat;order_mass(i,w,p)+if p(i){w(i)}else{0real}}
}
// A host test may use the entire continuation after a reached cut. Split its
// acceptance by occupancy. Conditional rates in zero-mass strata are arbitrary.
pub proof fn weighted_stratum(m:real,x:real,y:real,e:real)
    requires m>=0real, m>0real ==> -e<=x-y<=e,
    ensures -(m*e)<=m*(x-y)<=m*e,
{
    assert(-(m*e)<=m*(x-y)<=m*e) by(nonlinear_arith)
        requires m>=0real,m>0real ==> -e<=x-y<=e;
}
pub proof fn occupancy_continuation_bound(p:real,q:real,x0:real,x1:real,y0:real,y1:real,e0:real,e1:real)
    requires 0real<=q<=p<=1real,0real<=x1<=1real,0real<=y0<=1real,
        p<1real ==> -e0<=x0-y0<=e0,q>0real ==> -e1<=x1-y1<=e1,
    ensures ({
        let gap=(1real-p)*x0+p*x1-((1real-q)*y0+q*y1);
        let bound=p-q+(1real-p)*e0+q*e1;
        -bound<=gap<=bound
    }),
{
    weighted_stratum(1real-p,x0,y0,e0);
    weighted_stratum(q,x1,y1,e1);
    weighted_stratum(p-q,x1,y0,1real);
    occupancy_distribute_right(1real-p,x0,y0);
    occupancy_distribute_right(q,x1,y1);
    occupancy_distribute_right(p-q,x1,y0);
    occupancy_distribute_left(p,q,x1);
    occupancy_distribute_left(1real-q,1real-p,y0);
}
proof fn occupancy_distribute_right(k:real,x:real,y:real)
    ensures k*(x-y)==k*x-k*y,
{assert(k*(x-y)==k*x-k*y) by(nonlinear_arith);}
proof fn occupancy_distribute_left(x:real,y:real,k:real)
    ensures (x-y)*k==x*k-y*k,
{assert((x-y)*k==x*k-y*k) by(nonlinear_arith);}
// The ordered fee increases with the larger pending probability and
// decreases with the smaller one. Both conditional gap caps are probabilities.
pub open spec fn ordered_fee(p:real,q:real,e0:real,e1:real)->real {
    p-q+(1real-p)*e0+q*e1
}
proof fn occupancy_discount(a:real,b:real,e:real)
    requires a<=b,0real<=e<=1real,
    ensures a-a*e<=b-b*e,
{
    assert(a-a*e<=b-b*e) by(nonlinear_arith) requires a<=b,0real<=e<=1real;
}
pub proof fn occupancy_interval_continuation(p:real,q:real,lp:real,hp:real,lq:real,hq:real,
    x0:real,x1:real,y0:real,y1:real,e0:real,e1:real)
    requires 0real<=lp<=p<=hp<=1real,0real<=lq<=q<=hq<=1real,
        0real<=e0<=1real,0real<=e1<=1real,
        0real<=x0<=1real,0real<=x1<=1real,0real<=y0<=1real,0real<=y1<=1real,
        p<1real && q<1real ==> -e0<=x0-y0<=e0,
        p>0real && q>0real ==> -e1<=x1-y1<=e1,
    ensures ({
        let a=ordered_fee(hp,lq,e0,e1);
        let b=ordered_fee(hq,lp,e0,e1);
        let limit=if a>b {a} else {b};
        let gap=(1real-p)*x0+p*x1-((1real-q)*y0+q*y1);
        -limit<=gap<=limit
    }),
{
    if p>=q {
        occupancy_continuation_bound(p,q,x0,x1,y0,y1,e0,e1);
        occupancy_discount(p,hp,e0);occupancy_discount(lq,q,e1);
        occupancy_distribute_left(1real,p,e0);occupancy_distribute_left(1real,hp,e0);
    } else {
        occupancy_continuation_bound(q,p,y0,y1,x0,x1,e0,e1);
        occupancy_discount(q,hq,e0);occupancy_discount(lp,p,e1);
        occupancy_distribute_left(1real,q,e0);occupancy_distribute_left(1real,hq,e0);
    }
}
// Predict the same occupancy in both arms at a particular cut. Each
// arm can use its own positive threshold. The four tail probabilities
// need only their respective within-arm marginals under this strategy.
pub open spec fn admission_exception(t:ChannelOrder,k:nat,pending:bool)->bool {
    if pending {active_admission(t)<k} else {active_admission(t)>k}
}
pub open spec fn read_exception(t:ChannelOrder,k:nat,pending:bool)->bool {
    if pending {t.last_read>k} else {t.last_read<k}
}
pub proof fn four_tail_occupancy_bound(n:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->OwnedReceipt,
    r:spec_fn(nat)->OwnedReceipt,kl:nat,kr:nat,pending:bool)
    requires pending ==> kl>0 && kr>0,forall|i:nat|i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let lo=|i:nat| channel_order(l(i).owners,l(i).ops);
        let ro=|i:nat| channel_order(r(i).owners,r(i).ops);
        let differs=|i:nat| occupied(owned_prefix(l(i).owners,l(i).bit,l(i).ops))!=
            occupied(owned_prefix(r(i).owners,r(i).bit,r(i).ops));
        order_mass(n,w,differs)<=
            order_mass(n,w,|i:nat|admission_exception(lo(i),kl,pending))+
            order_mass(n,w,|i:nat|read_exception(lo(i),kl,pending))+
            order_mass(n,w,|i:nat|admission_exception(ro(i),kr,pending))+
            order_mass(n,w,|i:nat|read_exception(ro(i),kr,pending))
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        four_tail_occupancy_bound(i,w,l,r,kl,kr,pending);
        owned_order_refinement(l(i).owners,l(i).bit,l(i).ops);
        owned_order_refinement(r(i).owners,r(i).bit,r(i).ops);
    }
}

// Previous empty read attempts do not consume the one notification.
// A failed copy after unlink *does* count as prior consumption here.
pub open spec fn previously_removed(q:OwnedChannel)->bool {
    match q {Some(v)=>v.received.len()>0,None=>false}
}
pub proof fn first_unlink_availability(o:Owners,b:bool,ops:Seq<ChannelOp>)
    ensures ({
        let q=owned_prefix(o,b,ops);
        !previously_removed(q) ==> occupied(q)==(active_admission(channel_order(o,ops))>0)
    }),
{
    exclusive_prefix(o,b,ops);owned_order_refinement(o,b,ops);
    if let Some(v)=owned_prefix(o,b,ops) {
        assert((v.received+v.pending).len()==v.received.len()+v.pending.len());
    }
}
// The selected read is evaluated at its unlink cut. 'qualified' means
// its copy, credentials and other receiver checks allow a report at the
// current public cut; earlier stops and failed copies may set it false.
pub struct ReadCut {pub w:OwnedReceipt,pub qualified:bool}
pub open spec fn order_releases(c:ReadCut)->bool {
    let w=c.w;
    let t=channel_order(w.owners,w.ops);
    c.qualified && !t.retired && w.reader==w.owners.receiver &&
        t.last_read<t.admitted && w.seen.is_none() && w.stamp>=w.target
}
pub open spec fn read_stamp(c:ReadCut)->Stamp {
    if c.qualified {at_receipt(c.w.seen,Some(c.w.bit),dispatch_packet(c.w.target,owned_packet(c.w)))}
    else {None}
}
pub proof fn stamp_from_order(c:ReadCut)
    ensures read_stamp(c)==if order_releases(c) {Some(c.w.stamp)} else {None},
{
    owned_order_refinement(c.w.owners,c.w.bit,c.w.ops);
    assert(seq![fifo::Item::Notification(c.w.bit)][0]==fifo::Item::Notification(c.w.bit));
    assert(seq![receiver::wire(c.w.bit)][0]==receiver::wire(c.w.bit));
}

// Occurrence and the disclosed stamp are the only order-sensitive
// requirements for this field. Bit differences or visible raw enqueue,
// poll, wake, failure and teardown observations remain in the full row.
pub proof fn paired_order_cut(l:ReadCut,r:ReadCut)
    ensures (read_stamp(l)==read_stamp(r)) ==
        (order_releases(l)==order_releases(r) && (order_releases(l) ==> l.w.stamp==r.w.stamp)),
{
    stamp_from_order(l);stamp_from_order(r);
}
pub open spec fn pending_stamp(c:ReadCut)->Stamp {
    let w=c.w;
    if c.qualified && w.reader==w.owners.receiver && w.seen.is_none() && w.stamp>=w.target {
        Some(w.stamp)
    } else {None}
}
pub open spec fn cut_occupied(c:ReadCut)->bool {
    occupied(owned_prefix(c.w.owners,c.w.bit,c.w.ops))
}
// A timing/qualification charge is needed only when both arms have a
// packet at this read. For equal empty queues the fresh field is absent.
pub proof fn receipt_mass_split(n:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->ReadCut,
    r:spec_fn(nat)->ReadCut)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real,
    ensures order_mass(n,w,|i:nat|read_stamp(l(i))!=read_stamp(r(i)))<=
        order_mass(n,w,|i:nat|cut_occupied(l(i))!=cut_occupied(r(i)))+
        order_mass(n,w,|i:nat|cut_occupied(l(i)) && cut_occupied(r(i)) && pending_stamp(l(i))!=pending_stamp(r(i))),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        receipt_mass_split(i,w,l,r);
        stamp_from_order(l(i));stamp_from_order(r(i));
        owned_order_refinement(l(i).w.owners,l(i).w.bit,l(i).w.ops);
        owned_order_refinement(r(i).w.owners,r(i).w.bit,r(i).w.ops);
    }
}
// Same bit, same teardown policy and the same final disclosed sample.
// A read-only queue observation between the sends distinguishes these
// schedules perfectly; the eventual selected receive cannot repair it.
pub proof fn intervening_poll_witness(o:Owners,bit:bool,target:nat)
    ensures ({
        let send=ChannelOp::Send(o.dispatcher,1);
        let early=seq![send];let late=seq![ChannelOp::Idle];
        let a=OwnedReceipt{owners:o,ops:early.push(ChannelOp::Idle),reader:o.receiver,
            bit,target,stamp:target,seen:None};
        let b=OwnedReceipt{ops:late.push(send),..a};
        &&& occupied(owned_prefix(o,bit,early)) && !occupied(owned_prefix(o,bit,late))
        &&& read_stamp(ReadCut{w:a,qualified:true})==Some(target)
        &&& read_stamp(ReadCut{w:b,qualified:true})==Some(target)
    }),
{
    let send=ChannelOp::Send(o.dispatcher,1);
    let early=seq![send];let late=seq![ChannelOp::Idle];
    assert(early.drop_last() =~= Seq::empty());
    assert(late.drop_last() =~= Seq::empty());
    assert(early.last()==send && late.last()==ChannelOp::Idle);
    assert(early.push(ChannelOp::Idle).drop_last() =~= early);
    assert(late.push(send).drop_last() =~= late);
    let a=OwnedReceipt{owners:o,ops:early.push(ChannelOp::Idle),reader:o.receiver,
        bit,target,stamp:target,seen:None};
    let b=OwnedReceipt{ops:late.push(send),..a};
    stamp_from_order(ReadCut{w:a,qualified:true});stamp_from_order(ReadCut{w:b,qualified:true});
    reveal_with_fuel(channel_order,3);
    reveal_with_fuel(owned_prefix,2);
}
// Selected entry at the enrolled read. The tag describes actual packet
// provenance and is private audit evidence. No condition on queue history.
pub struct CredentialCut {
    pub head:fifo::Item,pub bit:bool,pub seen:Stamp,pub stamp:nat,pub target:nat,
    pub pid:nat,pub key:nat,pub reported_pid:Option<nat>,pub reported_key:Option<nat>,
}
pub open spec fn checked_cut_stamp(c:CredentialCut)->Stamp {
    let bytes=match c.head {
        fifo::Item::Notification(b)=>seq![receiver::wire(b)],
        fifo::Item::Foreign(raw)=>raw,
    };
    let p=CredentialPacket{pid:c.reported_pid,bytes,sample:c.stamp};
    let raw=check_process(Some(c.pid),Some(c.key),c.reported_key,Some(Some(p))).unwrap();
    at_receipt(c.seen,Some(c.bit),dispatch_packet(c.target,raw))
}
// Receipt sample stored with the cover observer's first published message.
pub open spec fn cover_message(p:CredentialPacket,key:Option<nat>,pid:nat,enrolled:nat,
    target:nat,latch:Option<bool>,published:bool)->Option<(Seq<u8>,nat)> {
    if published && pid>0 && p.pid==Some(pid) && key==Some(enrolled) && p.sample>=target &&
        (latch matches Some(b) && p.bytes==seq![receiver::wire(b)]) {
        Some((p.bytes,p.sample))
    } else {None}
}
pub proof fn cover_wake_refinement(p:CredentialPacket,key:Option<nat>,pid:nat,enrolled:nat,
    target:nat,latch:Option<bool>,published:bool)
    ensures ({
        let msg=cover_message(p,key,pid,enrolled,target,latch,published);
        let raw=check_process(Some(pid),Some(enrolled),key,Some(Some(p))).unwrap();
        let stamp=at_receipt(None,latch,dispatch_packet(target,raw));
        &&& msg.is_some()==(published && stamp.is_some())
        &&& msg matches Some((bytes,t)) ==> stamp==Some(t) && bytes==seq![receiver::wire(latch.unwrap())]
    }),
{
    if let Some(b)=latch {
        if p.bytes.len()==1 && p.bytes[0]==receiver::wire(b) {
            assert(p.bytes =~= seq![receiver::wire(b)]);
        }
        assert(seq![receiver::wire(b)][0]==receiver::wire(b));
    }
}
// Store and Event.set are separate one-shot operations. Positions are in
// the observer's comparison order; the payload keeps the actual clock sample.
pub struct WakePath {
    pub packet:CredentialRead,pub key:Option<nat>,pub pid:nat,pub enrolled:nat,pub target:nat,
    pub store:Option<nat>,pub wake:Option<nat>,
}
pub type Timed<V>=Option<(nat,V)>;
pub open spec fn visible_at<V>(event:Timed<V>,cut:nat)->Option<V> {
    match event {Some((at,v)) if at<=cut=>Some(v),_=>None}
}
pub open spec fn observer_events(p:WakePath,cover:bool,latch:Option<bool>)
    ->(Timed<(bool,nat)>,Timed<()>) {
    let raw=check_process(Some(p.pid),Some(p.enrolled),p.key,p.packet);
    let candidate=match raw {Some(r)=>dispatch_packet(p.target,r),None=>None};
    match (candidate,p.store) {
        (Some((b,t)),Some(at)) if !cover || latch==Some(b) => (
            Some((at,(b,t))),match p.wake {Some(w) if at<=w=>Some((w,())),_=>None}),
        _=>(None,None),
    }
}
// Each reachable transition position suffices to detect any difference
// up to the horizon, including presence with identical payload but late onset.
pub open spec fn agrees_at_onset<V>(a:Timed<V>,b:Timed<V>,end:nat)->bool {
    match a {Some((at,v)) if at<=end=>visible_at(b,at)==Some(v),_=>true}
}
pub proof fn compare_onsets<V>(a:Timed<V>,b:Timed<V>,end:nat)
    ensures (agrees_at_onset(a,b,end) && agrees_at_onset(b,a,end)) ==
        (forall|t:nat| t<=end ==> #[trigger] visible_at(a,t)==visible_at(b,t)),
{
    if !(agrees_at_onset(a,b,end) && agrees_at_onset(b,a,end)) {
        if !agrees_at_onset(a,b,end) {let t=a.unwrap().0;assert(visible_at(a,t)!=visible_at(b,t));}
        else {let t=b.unwrap().0;assert(visible_at(a,t)!=visible_at(b,t));}
    }
}
pub proof fn stopped_receiver_wakes(genuine:WakePath,cover:WakePath,latch:Option<bool>,end:nat)
    ensures ({
        let (m,w)=observer_events(genuine,false,None);
        let (n,v)=observer_events(cover,true,latch);
        (agrees_at_onset(m,n,end) && agrees_at_onset(n,m,end) &&
         agrees_at_onset(w,v,end) && agrees_at_onset(v,w,end)) ==
            (forall|t:nat| t<=end ==> (#[trigger] visible_at(m,t),visible_at(w,t))==
                                       (visible_at(n,t),visible_at(v,t)))
    }),
{
    let (m,w)=observer_events(genuine,false,None);
    let (n,v)=observer_events(cover,true,latch);
    compare_onsets(m,n,end);
    compare_onsets(w,v,end);
    if !(agrees_at_onset(w,v,end) && agrees_at_onset(v,w,end)) {
        let t=if !agrees_at_onset(w,v,end) {w.unwrap().0} else {v.unwrap().0};
        assert((visible_at(m,t),visible_at(w,t))!=(visible_at(n,t),visible_at(v,t)));
    }
}
// API accessors sample the same immutable message under the publication
// lock. A waiting thread's eventual return is a separate observation.
pub open spec fn publication_view<V>(event:Timed<V>,cut:nat)->(Option<V>,bool) {
    let message=visible_at(event,cut);
    (message,message.is_some())
}
pub proof fn stopped_receipt_publication(genuine:WakePath,cover:WakePath,latch:Option<bool>,end:nat)
    ensures ({
        let m=observer_events(genuine,false,None).0;
        let n=observer_events(cover,true,latch).0;
        (agrees_at_onset(m,n,end) && agrees_at_onset(n,m,end)) ==
            (forall|t:nat| t<=end ==> #[trigger] publication_view(m,t)==publication_view(n,t))
    }),
{
    let m=observer_events(genuine,false,None).0;
    let n=observer_events(cover,true,latch).0;
    compare_onsets(m,n,end);
    if !agrees_at_onset(m,n,end) || !agrees_at_onset(n,m,end) {
        let t=if !agrees_at_onset(m,n,end) {m.unwrap().0} else {n.unwrap().0};
        assert(publication_view(m,t)!=publication_view(n,t));
    }
}
// Inclusive publication brackets, expressed on the chosen stop order.
// Only two opposite endpoint pairs are needed, even when payloads differ.
pub proof fn bracketed_publications<V>(lo:nat,hi:nat,left:V,low:nat,high:nat,right:V,t:nat)
    requires lo<=hi,low<=high,
    ensures ({
        let l=|a:nat|publication_view(Some((a,left)),t);
        let r=|b:nat|publication_view(Some((b,right)),t);
        (l(lo)==r(high) && l(hi)==r(low)) ==
            (forall|a:nat,b:nat| lo<=a<=hi && low<=b<=high ==> #[trigger] l(a)==#[trigger] r(b))
    }),
{
    let l=|a:nat|publication_view(Some((a,left)),t);
    let r=|b:nat|publication_view(Some((b,right)),t);
    if l(lo)!=r(high) {assert(!(l(lo)==r(high)));}
    if l(hi)!=r(low) {assert(!(l(hi)==r(low)));}
}
// Receipt-relative presence only: independent completions of two measured
// publication calls, compared through the end of the specified clock tick.
pub proof fn publication_stop_windows(lo:nat,hi:nat,low:nat,high:nat,t:nat)
    requires lo<=hi,low<=high,
    ensures ({
        let unequal=|a:nat,b:nat| visible_at(Some((a,())),t)!=visible_at(Some((b,())),t);
        &&& (exists|a:nat,b:nat| lo<=a<=hi && low<=b<=high && #[trigger] unequal(a,b)) ==
            ((lo<=t || low<=t) && (t<hi || t<high))
        &&& (forall|a:nat,b:nat| lo<=a<=hi && low<=b<=high ==> #[trigger] unequal(a,b)) ==
            (hi<=t<low || high<=t<lo)
    }),
{
    let unequal=|a:nat,b:nat| visible_at(Some((a,())),t)!=visible_at(Some((b,())),t);
    if lo<=t<high {assert(unequal(lo,high));}
    if low<=t<hi {assert(unequal(hi,low));}
    if lo<=t && low<=t {assert(!unequal(lo,low));}
    if t<hi && t<high {assert(!unequal(hi,high));}
}
// Store may finish before or after the public gate. Each successful getter
// samples the immutable slot and its clock while holding the condition lock.
pub open spec fn gated_view<V>(installed:Timed<V>,gate:nat,t:nat)->(Option<V>,bool) {
    if t<gate {(None,false)} else {publication_view(installed,t)}
}
pub open spec fn gate_position(at:nat,gate:nat)->nat {
    if at<=gate {gate} else {at}
}
pub proof fn gated_publication<V>(installed:Timed<V>,gate:nat,t:nat)
    ensures gated_view(installed,gate,t)==publication_view(
        match installed {Some((at,v))=>Some((gate_position(at,gate),v)),None=>None},t),
{}
pub proof fn gated_publication_windows(lo:nat,hi:nat,low:nat,high:nat,gate:nat,t:nat)
    requires lo<=hi,low<=high,
    ensures ({
        let neq=|a:nat,b:nat| gated_view(Some((a,())),gate,t)!=gated_view(Some((b,())),gate,t);
        &&& (exists|a:nat,b:nat| lo<=a<=hi && low<=b<=high && #[trigger] neq(a,b)) ==
            (gate<=t && (lo<=t || low<=t) && (t<hi || t<high))
        &&& (forall|a:nat,b:nat| lo<=a<=hi && low<=b<=high ==> #[trigger] neq(a,b)) ==
            (gate<=t && (hi<=t<low || high<=t<lo))
        &&& hi<=gate && high<=gate ==> (forall|a:nat,b:nat| lo<=a<=hi && low<=b<=high ==> !#[trigger] neq(a,b))
    }),
{
    let neq=|a:nat,b:nat| gated_view(Some((a,())),gate,t)!=gated_view(Some((b,())),gate,t);
    if gate<=t && lo<=t<high {assert(neq(lo,high));}
    if gate<=t && low<=t<hi {assert(neq(hi,low));}
    if t<gate || (lo<=t && low<=t) {assert(!neq(lo,low));}
    if t<hi && t<high {assert(!neq(hi,high));}
}
// The publisher has installed the message and passed its clock check
// before it can signal. A stopped publisher may never reach notify_all.
pub struct PublisherSignal {pub installed:Option<nat>,pub checked:Option<nat>,pub notified:Option<nat>}
pub open spec fn gated_signal(p:PublisherSignal,gate:nat)->Timed<()> {
    match (p.installed,p.checked,p.notified) {
        (Some(i),Some(c),Some(n)) if i<=c && gate<=c && c<=n=>Some((n,())),
        _=>None,
    }
}
pub open spec fn signal_view(p:PublisherSignal,gate:nat,t:nat)->(bool,bool) {
    let installed=match p.installed {Some(i)=>Some((i,())),None=>None};
    (gated_view(installed,gate,t).1,visible_at(gated_signal(p,gate),t).is_some())
}
pub proof fn publisher_signal_cut(p:PublisherSignal,gate:nat,t:nat)
    ensures t<gate ==> signal_view(p,gate,t)==(false,false),
        signal_view(p,gate,t).1 ==> signal_view(p,gate,t).0,
{}
pub proof fn timely_install_signal_stops(l:PublisherSignal,r:PublisherSignal,gate:nat,end:nat)
    requires l.installed matches Some(i) && i<=gate, r.installed matches Some(i) && i<=gate,
    ensures ({
        let a=gated_signal(l,gate);
        let b=gated_signal(r,gate);
        (agrees_at_onset(a,b,end) && agrees_at_onset(b,a,end)) ==
            (forall|t:nat| t<=end ==> #[trigger] signal_view(l,gate,t)==signal_view(r,gate,t))
    }),
{
    let a=gated_signal(l,gate);
    let b=gated_signal(r,gate);
    compare_onsets(a,b,end);
    if !agrees_at_onset(a,b,end) || !agrees_at_onset(b,a,end) {
        let t=if !agrees_at_onset(a,b,end) {a.unwrap().0} else {b.unwrap().0};
        assert(signal_view(l,gate,t)!=signal_view(r,gate,t));
    }
}
// An optional onset determines the entire one-shot presence trace. Each
// coupled trial can apply its own common test of that trace, at any stops.
pub open spec fn gated_onset(at:Option<nat>,gate:nat)->Option<nat> {
    match at {Some(t)=>Some(gate_position(t,gate)),None=>None}
}
// A fresh wait owns its entry tick, polling period, and optional timeout.
pub enum WaitAction {Ready,Timeout,SleepUntil(nat)}
pub open spec fn probe_action(visible:bool,entry:nat,period:nat,deadline:Stamp,now:nat)->WaitAction {
    if visible {WaitAction::Ready}
    else if deadline matches Some(d) && now>=d {WaitAction::Timeout}
    else {
        let grid=(now + period - ((now-entry) as nat % period)) as nat;
        WaitAction::SleepUntil(match deadline {Some(d) if d<grid=>d,_=>grid})
    }
}
pub proof fn reader_sleep_bounds(entry:nat,period:nat,deadline:Stamp,now:nat)
    requires period>0,entry<=now,
    ensures probe_action(false,entry,period,deadline,now) matches WaitAction::SleepUntil(target) ==> {
        &&& now<target<=now+period
        &&& (deadline matches Some(d) ==> target<=d)
    },
{}
// The kernel sees the clipped deadline. Different probe samples can select
// the same syscall argument even when they are in different grid cells.
pub open spec fn next_grid(entry:nat,period:nat,now:nat)->nat {
    entry + (((now-entry) as nat / period)+1)*period
}
pub proof fn requested_grid(entry:nat,period:nat,now:nat,deadline:Stamp)
    requires period>0,entry<=now,deadline matches Some(d) ==> now<d,
    ensures probe_action(false,entry,period,deadline,now)==WaitAction::SleepUntil(
        match deadline {Some(d) if d<next_grid(entry,period,now)=>d,_=>next_grid(entry,period,now)}),
{
    let elapsed=(now-entry) as nat;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(elapsed as int,period as int);
    assert((elapsed/period)*period==period*(elapsed/period)) by(nonlinear_arith);
    assert(((elapsed/period)+1)*period==(elapsed/period)*period+period) by(nonlinear_arith);
    assert(next_grid(entry,period,now)==now+period-(elapsed%period));
}
pub proof fn same_sleep_target(left_entry:nat,right_entry:nat,period:nat,left:nat,right:nat,deadline:Stamp)
    requires period>0,left_entry<=left,right_entry<=right,
        deadline matches Some(d) ==> left<d && right<d,
    ensures ({
        let a=next_grid(left_entry,period,left);
        let b=next_grid(right_entry,period,right);
        (probe_action(false,left_entry,period,deadline,left)==probe_action(false,right_entry,period,deadline,right))
            ==(a==b || (deadline matches Some(d) && d<=a && d<=b))
    }),
{
    requested_grid(left_entry,period,left,deadline);
    requested_grid(right_entry,period,right,deadline);
}
pub open spec fn reader_probes(installed:Stamp,gate:nat,entry:nat,period:nat,deadline:Stamp,samples:Seq<nat>)
    ->Seq<(nat,WaitAction)> decreases samples.len(),
{
    if samples.len()==0 {seq![]} else {
        let t=samples[0];
        let present=installed matches Some(at) && at<=t && gate<=t;
        let action=probe_action(present,entry,period,deadline,t);
        let row=seq![(t,action)];
        if action is SleepUntil {row+reader_probes(installed,gate,entry,period,deadline,samples.skip(1))}
        else {row}
    }
}
// The reference wait uses only the effective visibility onset. The tape
// holds actual clock samples and can stop before any subsequent poll.
pub proof fn caller_timed_wait(installed:Stamp,gate:nat,entry:nat,period:nat,deadline:Stamp,samples:Seq<nat>)
    requires period>0,
    ensures reader_probes(installed,gate,entry,period,deadline,samples)==
        reader_probes(gated_onset(installed,gate),0,entry,period,deadline,samples),
    decreases samples.len(),
{
    if samples.len()>0 {
        caller_timed_wait(installed,gate,entry,period,deadline,samples.skip(1));
    }
}
pub struct WaitTrial {pub install:Stamp,pub entry:nat,pub deadline:Stamp,pub samples:Seq<nat>}
pub open spec fn wait_observations(trial:WaitTrial,gate:nat,period:nat,nominal:bool)->Seq<(nat,WaitAction)> {
    let at=if nominal && trial.install.is_some() {Some(gate)} else {trial.install};
    reader_probes(at,gate,trial.entry,period,trial.deadline,trial.samples)
}
// The nominal run can first observe the gate at only one probe. A timeout
// or an earlier host stop can end its tape before that probe is reached.
pub open spec fn first_ready_probe(gate:nat,entry:nat,period:nat,deadline:Stamp,samples:Seq<nat>)->Stamp
    decreases samples.len(),
{
    if samples.len()==0 {None} else {
        let t=samples[0];
        match probe_action(gate<=t,entry,period,deadline,t) {
            WaitAction::Ready=>Some(t),
            WaitAction::Timeout=>None,
            WaitAction::SleepUntil(_)=>first_ready_probe(gate,entry,period,deadline,samples.skip(1)),
        }
    }
}
pub open spec fn missed_probe(tr:WaitTrial,gate:nat,period:nat)->bool {
    tr.install matches Some(at) &&
        first_ready_probe(gate,tr.entry,period,tr.deadline,tr.samples) matches Some(t) && t<at
}
pub proof fn wait_probe_difference(tr:WaitTrial,gate:nat,period:nat)
    requires period>0,
    ensures (wait_observations(tr,gate,period,false)!=wait_observations(tr,gate,period,true))
        ==missed_probe(tr,gate,period),
    decreases tr.samples.len(),
{
    if tr.install.is_some() && tr.samples.len()>0 {
        let t=tr.samples[0];
        let tail=WaitTrial{samples:tr.samples.skip(1),..tr};
        wait_probe_difference(tail,gate,period);
        let a=wait_observations(tr,gate,period,false);
        let b=wait_observations(tr,gate,period,true);
        assert(a[0].1==probe_action(gate<=t && tr.install.unwrap()<=t,tr.entry,period,tr.deadline,t));
        assert(b[0].1==probe_action(gate<=t,tr.entry,period,tr.deadline,t));
        if b[0].1 is SleepUntil {
            assert(a.skip(1) =~= wait_observations(tail,gate,period,false));
            assert(b.skip(1) =~= wait_observations(tail,gate,period,true));
        }
    }
}
pub proof fn missed_probe_mass(n:nat,w:spec_fn(nat)->real,trials:spec_fn(nat)->WaitTrial,
    gate:nat,period:nat,test:spec_fn(nat,Seq<(nat,WaitAction)>)->bool)
    requires period>0,forall|i:nat| i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let actual=order_mass(n,w,|i:nat|test(i,wait_observations(trials(i),gate,period,false)));
        let nominal=order_mass(n,w,|i:nat|test(i,wait_observations(trials(i),gate,period,true)));
        let fee=order_mass(n,w,|i:nat|missed_probe(trials(i),gate,period));
        -fee<=actual-nominal<=fee
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        missed_probe_mass(i,w,trials,gate,period,test);
        wait_probe_difference(trials(i),gate,period);
    }
}
// The coupling may give each arm its own receipt gate, entry, deadline
// and clock samples. A trial that misses probes in both arms is paid once.
pub struct GatedWait {pub trial:WaitTrial,pub gate:nat}
pub proof fn paired_probe_mass(n:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->GatedWait,
    r:spec_fn(nat)->GatedWait,period:nat,test:spec_fn(nat,Seq<(nat,WaitAction)>)->bool)
    requires period>0,forall|i:nat| i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let view=|arm:GatedWait,nominal:bool|wait_observations(arm.trial,arm.gate,period,nominal);
        let gap=order_mass(n,w,|i:nat|test(i,view(l(i),false)))-
            order_mass(n,w,|i:nat|test(i,view(r(i),false)));
        let fee=order_mass(n,w,|i:nat|test(i,view(l(i),true))!=test(i,view(r(i),true))
            || missed_probe(l(i).trial,l(i).gate,period) || missed_probe(r(i).trial,r(i).gate,period));
        -fee<=gap<=fee
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        paired_probe_mass(i,w,l,r,period,test);
        wait_probe_difference(l(i).trial,l(i).gate,period);
        wait_probe_difference(r(i).trial,r(i).gate,period);
    }
}
// Each arm keeps its actual samples, timeouts, presence and finite tape.
pub proof fn reader_wait_mass(n:nat,w:spec_fn(nat)->real,trials:spec_fn(nat)->WaitTrial,
    gate:nat,period:nat,test:spec_fn(nat,Seq<(nat,WaitAction)>)->bool)
    requires period>0,forall|i:nat| i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let actual=order_mass(n,w,|i:nat|test(i,wait_observations(trials(i),gate,period,false)));
        let nominal=order_mass(n,w,|i:nat|test(i,wait_observations(trials(i),gate,period,true)));
        let late=order_mass(n,w,|i:nat|trials(i).install matches Some(t) && t>gate);
        -late<=actual-nominal<=late
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        reader_wait_mass(i,w,trials,gate,period,test);
        let tr=trials(i);
        if tr.install matches Some(t) && t<=gate {
            caller_timed_wait(tr.install,gate,tr.entry,period,tr.deadline,tr.samples);
            caller_timed_wait(Some(gate),gate,tr.entry,period,tr.deadline,tr.samples);
        }
    }
}
pub proof fn gated_presence_test_bound(n:nat,w:spec_fn(nat)->real,
    l:spec_fn(nat)->Option<nat>,r:spec_fn(nat)->Option<nat>,gate:nat,
    test:spec_fn(nat,Option<nat>)->bool)
    requires forall|i:nat| i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let gap=order_mass(n,w,|i:nat|test(i,gated_onset(l(i),gate))) -
            order_mass(n,w,|i:nat|test(i,gated_onset(r(i),gate)));
        let fee=order_mass(n,w,|i:nat|l(i).is_some()!=r(i).is_some()) +
            order_mass(n,w,|i:nat|l(i) matches Some(t) && t>gate) +
            order_mass(n,w,|i:nat|r(i) matches Some(t) && t>gate);
        -fee<=gap<=fee
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        gated_presence_test_bound(i,w,l,r,gate,test);
        if gated_onset(l(i),gate)!=gated_onset(r(i),gate) {
            assert(l(i).is_some()!=r(i).is_some() || (l(i) matches Some(t) && t>gate) ||
                (r(i) matches Some(t) && t>gate));
        }
    }
}
// Equal-mass empirical arms. The orders within the two arms are independent.
pub open spec fn publication_count(times:Seq<nat>,cut:nat)->nat
    decreases times.len(),
{
    if times.len()==0 {0} else {publication_count(times.drop_last(),cut)+
        if times.last()<=cut {1nat} else {0nat}}
}
pub proof fn bracket_counts(lo:Seq<nat>,actual:Seq<nat>,hi:Seq<nat>,cut:nat)
    requires lo.len()==actual.len()==hi.len(),
        forall|i:int| 0<=i<lo.len() ==> lo[i]<=#[trigger] actual[i]<=hi[i],
    ensures publication_count(hi,cut)<=publication_count(actual,cut)<=publication_count(lo,cut),
    decreases lo.len(),
{
    if lo.len()>0 {
        assert forall|i:int| 0<=i<lo.drop_last().len() implies
            lo.drop_last()[i]<=#[trigger] actual.drop_last()[i]<=hi.drop_last()[i] by {
            assert(actual.drop_last()[i]==actual[i]);
        }
        bracket_counts(lo.drop_last(),actual.drop_last(),hi.drop_last(),cut);
        assert(lo.last()<=actual.last()<=hi.last());
    }
}
pub proof fn empirical_publication_gap(l:Seq<nat>,a:Seq<nat>,h:Seq<nat>,
    r:Seq<nat>,b:Seq<nat>,s:Seq<nat>,cut:nat)
    requires l.len()==a.len()==h.len()==r.len()==b.len()==s.len(),
        forall|i:int| 0<=i<l.len() ==> l[i]<=#[trigger] a[i]<=h[i],
        forall|i:int| 0<=i<r.len() ==> r[i]<=#[trigger] b[i]<=s[i],
    ensures ({
        let gap=publication_count(a,cut) as int-publication_count(b,cut) as int;
        publication_count(h,cut) as int-publication_count(r,cut) as int <= gap <=
            publication_count(l,cut) as int-publication_count(s,cut) as int
    }),
{
    bracket_counts(l,a,h,cut);
    bracket_counts(r,b,s,cut);
}
pub open spec fn source_cut_stamp(c:CredentialCut)->Stamp {
    if c.head is Notification && c.seen.is_none() && c.stamp>=c.target {Some(c.stamp)} else {None}
}
pub open spec fn credential_cut_mismatch(c:CredentialCut)->bool {
    let identity=c.pid>0 && c.reported_pid==Some(c.pid) && c.reported_key==Some(c.key);
    c.seen.is_none() && c.stamp>=c.target && match c.head {
        fifo::Item::Notification(b)=>!identity || b!=c.bit,
        fifo::Item::Foreign(raw)=>identity && raw==seq![receiver::wire(c.bit)],
    }
}
pub proof fn selected_credential_stamp(c:CredentialCut)
    ensures (checked_cut_stamp(c)!=source_cut_stamp(c))==credential_cut_mismatch(c),
{
    match c.head {
        fifo::Item::Notification(b)=>{assert(seq![receiver::wire(b)][0]==receiver::wire(b));},
        fifo::Item::Foreign(raw)=>{
            if raw.len()==1 && raw[0]==receiver::wire(c.bit) {
                assert(raw =~= seq![receiver::wire(c.bit)]);
            }
            assert(seq![receiver::wire(c.bit)][0]==receiver::wire(c.bit));
        },
    }
}
pub enum ReceiptEvidence { Quiet, Credential(CredentialCut), Owned(OwnedReceipt), Ordered(ReadCut,ReadCut), Copied(CopyEvidence), Uncertified }
pub open spec fn receipt_certified(e:ReceiptEvidence,left:Stamp,right:Stamp)->bool {
    match e {
        ReceiptEvidence::Uncertified=>false,
        ReceiptEvidence::Credential(c)=>left==checked_cut_stamp(c) && right==source_cut_stamp(c)
            && !credential_cut_mismatch(c),
        ReceiptEvidence::Owned(w)=>owned_stamps(w,left,right),
        ReceiptEvidence::Ordered(l,r)=>left==read_stamp(l) && right==read_stamp(r) &&
            order_releases(l)==order_releases(r) && (order_releases(l) ==> l.w.stamp==r.w.stamp),
        ReceiptEvidence::Quiet=>left.is_none() && right.is_none(),
        ReceiptEvidence::Copied(w)=>{
            let p=CredentialPacket{pid:Some(w.pid),bytes:(w.bytes)(w.copy.selected),sample:w.stamp};
            let raw=check_process(Some(w.pid),Some(w.key),Some(w.key),Some(Some(p))).unwrap();
            &&& covered_copy(w.copy)
            &&& w.pid>0 && (w.bytes)(w.copy.sent)==seq![receiver::wire(w.latched)]
            &&& left==at_receipt(w.seen,Some(w.latched),dispatch_packet(w.target,raw))
            &&& right==if w.seen.is_none() && w.stamp>=w.target {Some(w.stamp)} else {None}
        }
    }
}
pub proof fn certified_stamps(e:ReceiptEvidence,left:Stamp,right:Stamp)
    requires receipt_certified(e,left,right),
    ensures left==right,
{
    if let ReceiptEvidence::Credential(c)=e {selected_credential_stamp(c);}
    if let ReceiptEvidence::Ordered(l,r)=e {paired_order_cut(l,r);}
    if let ReceiptEvidence::Owned(w)=e {
        exclusive_qualified_receipt(w);
    }
    if let ReceiptEvidence::Copied(w)=e {
        copied_dispatch_origin(w.copy);
        assert(seq![receiver::wire(w.latched)][0]==receiver::wire(w.latched));
    }
}

pub type Auditor<S,R,C,T,O>=spec_fn(j::History<View<O>>,S,R,C,T)->ReceiptEvidence;
pub open spec fn audited_prefix<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,audit:Auditor<S,R,C,T,O>,
    env:j::Env<View<O>,U>,host:j::Host<View<O>,A>,s:S,r:R,h:j::History<View<O>>,
    lc:Seq<C>,rc:Seq<T>)->bool
    decreases lc.len(),
{
    if env(h).is_none() {true}
    else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()}
    else {
        let cmd=env(h).unwrap();
        let (sl,x)=j::advance(left,host,s,h,cmd,lc[0]);
        let (sr,y)=j::advance(right,host,r,h,cmd,rc[0]);
        &&& x.public.0==y.public.0 && x.private==y.private
        &&& receipt_certified(audit(h,s,r,lc[0],rc[0]),x.public.1,y.public.1)
        &&& audited_prefix(left,right,audit,env,host,sl,sr,h.push(x),lc.skip(1),rc.skip(1))
    }
}
pub proof fn audited_histories<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,audit:Auditor<S,R,C,T,O>,
    env:j::Env<View<O>,U>,host:j::Host<View<O>,A>,s:S,r:R,h:j::History<View<O>>,
    lc:Seq<C>,rc:Seq<T>)
    requires audited_prefix(left,right,audit,env,host,s,r,h,lc,rc),
    ensures j::first(left,right,env,host,s,r,h,lc,rc).is_none(),
        j::run(left,env,host,s,h,lc)==j::run(right,env,host,r,h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (sl,x)=j::advance(left,host,s,h,cmd,lc[0]);
        let (sr,y)=j::advance(right,host,r,h,cmd,rc[0]);
        certified_stamps(audit(h,s,r,lc[0],rc[0]),x.public.1,y.public.1);
        assert(x==y);
        audited_histories(left,right,audit,env,host,sl,sr,h.push(x),lc.skip(1),rc.skip(1));
    }
}
// Each column keeps its original finite tape, including its own end.
pub open spec fn stopped_pair_audited<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,audit:Auditor<S,R,C,T,O>,
    l:j::Trial<S,C,View<O>,U,A>,r:j::Trial<R,T,View<O>,U,A>)->bool {
    l.env==r.env && l.host==r.host && l.test==r.test &&
        audited_prefix(left,right,audit,l.env,l.host,l.state,r.state,Seq::empty(),l.tape,r.tape)
}
pub proof fn separate_tape_application_bound<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    n:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->j::Trial<S,C,View<O>,U,A>,
    r:spec_fn(nat)->j::Trial<R,T,View<O>,U,A>,audits:spec_fn(nat)->Auditor<S,R,C,T,O>)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let gap=crate::read_risk::avg(n,w,|i:nat|j::bit(left,l(i)) as real)-
            crate::read_risk::avg(n,w,|i:nat|j::bit(right,r(i)) as real);
        let cost=crate::read_risk::avg(n,w,|i:nat|
            if stopped_pair_audited(left,right,audits(i),l(i),r(i)){0real}else{1real});
        -cost<=gap<=cost
    }),
{
    let x=|i:nat|j::bit(left,l(i)) as real;
    let y=|i:nat|j::bit(right,r(i)) as real;
    let f=|i:nat|if stopped_pair_audited(left,right,audits(i),l(i),r(i)){0real}else{1real};
    assert forall|i:nat|i<n implies #[trigger] w(i)>=0real && (w(i)>0real ==> -f(i)<=x(i)-y(i)<=f(i)) by {
        if stopped_pair_audited(left,right,audits(i),l(i),r(i)) {
            let a=l(i);let b=r(i);
            audited_histories(left,right,audits(i),a.env,a.host,a.state,b.state,Seq::empty(),a.tape,b.tape);
        }
    }
    residual_advantage(n,w,x,y,f);
}
proof fn assignment_mass(n:nat,w:spec_fn(nat)->real)
    ensures crate::read_risk::avg(n,w,|_:nat|1real)==crate::read_risk::sum(n,w),
    decreases n,
{
    if n>0 {assignment_mass((n-1) as nat,w);}
}
// A partial assignment can buy credit from the original trial laws
// without constructing any joint draw for their unmatched remainders.
pub proof fn audited_partial_assignment<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    a:nat,b:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:spec_fn(nat)->j::Trial<S,C,View<O>,U,A>,r:spec_fn(nat)->j::Trial<R,T,View<O>,U,A>,
    m:nat,w:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,
    audit:spec_fn(nat)->Auditor<S,R,C,T,O>)
    requires crate::read_risk::sum(a,p)==1real,crate::read_risk::sum(b,q)==1real,
        forall|i:nat|i<a ==> crate::read_risk::projected_mass(m,w,li,i)<=#[trigger] p(i),
        forall|i:nat|i<b ==> crate::read_risk::projected_mass(m,w,ri,i)<=#[trigger] q(i),
        forall|k:nat|k<m ==> #[trigger] w(k)>=0real && li(k)<a && ri(k)<b &&
            stopped_pair_audited(left,right,audit(k),l(li(k)),r(ri(k))),
    ensures ({
        let gap=crate::read_risk::avg(a,p,|i:nat|j::bit(left,l(i)) as real)-
            crate::read_risk::avg(b,q,|i:nat|j::bit(right,r(i)) as real);
        let limit=1real-crate::read_risk::sum(m,w);
        -limit<=gap<=limit
    }),
{
    let x=|i:nat|j::bit(left,l(i)) as real;
    let y=|i:nat|j::bit(right,r(i)) as real;
    let zero=|_:nat|0real;
    assert forall|k:nat|k<m implies #[trigger] w(k)>=0real && li(k)<a && ri(k)<b &&
        -zero(k)<=x(li(k))-y(ri(k))<=zero(k) by {
        assert(w(k)>=0real);
        assert(stopped_pair_audited(left,right,audit(k),l(li(k)),r(ri(k))));
        let u=l(li(k));let v=r(ri(k));
        audited_histories(left,right,audit(k),u.env,u.host,u.state,v.state,Seq::empty(),u.tape,v.tape);
    }
    crate::read_risk::transport_bound(a,b,m,p,q,w,li,ri,x,y,zero);
    assert((|k:nat|1real-zero(k)) =~= (|_:nat|1real));
    assignment_mass(m,w);
}
// Conditional atom masses are needed only inside positive-mass groups.
// Each atom index is one disjoint original trial outcome, including its tape.
pub open spec fn product_floor(i:nat,group:spec_fn(nat)->nat,
    group_floor:spec_fn(nat)->real,within_floor:spec_fn(nat)->real)->real {
    group_floor(group(i))*within_floor(i)
}
proof fn joint_atom_floor(g:real,h:real,u:real,v:real,p:real)
    requires 0real<=u<=g,0real<=v,0real<=p,
        g>0real ==> v<=h && p==g*h,
    ensures u*v<=p,
{
    assert(u*v<=p) by(nonlinear_arith)
        requires 0real<=u<=g,0real<=v,0real<=p,g>0real ==> v<=h && p==g*h;
}
pub proof fn grouped_assignment_capacity(n:nat,m:nat,w:spec_fn(nat)->real,end:spec_fn(nat)->nat,
    group:spec_fn(nat)->nat,group_mass:spec_fn(nat)->real,group_floor:spec_fn(nat)->real,
    within:spec_fn(nat)->real,within_floor:spec_fn(nat)->real,p:spec_fn(nat)->real)
    requires forall|i:nat|i<n ==> {
        let g=group_mass(group(i));
        &&& 0real<=#[trigger] p(i) && 0real<=group_floor(group(i))<=g && 0real<=within_floor(i)
        &&& (g>0real ==> within_floor(i)<=within(i) && p(i)==g*within(i))
        &&& crate::read_risk::projected_mass(m,w,end,i)<=product_floor(i,group,group_floor,within_floor)
    },
    ensures forall|i:nat|i<n ==> crate::read_risk::projected_mass(m,w,end,i)<=#[trigger] p(i),
{
    assert forall|i:nat|i<n implies crate::read_risk::projected_mass(m,w,end,i)<=#[trigger] p(i) by {
        joint_atom_floor(group_mass(group(i)),within(i),group_floor(group(i)),within_floor(i),p(i));
    }
}
// Both predicates use the same original finite law. Misses remain in its
// denominator, and neither predicate has to be sampled conditional on the other.
proof fn intersection_mass(n:nat,w:spec_fn(nat)->real,g:spec_fn(nat)->bool,e:spec_fn(nat)->bool)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let joint=order_mass(n,w,|i:nat|g(i) && e(i));
        &&& joint>=0real
        &&& joint>=order_mass(n,w,g)+order_mass(n,w,e)-crate::read_risk::sum(n,w)
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        intersection_mass(i,w,g,e);
        if g(i) && e(i) {} else if g(i) {} else if e(i) {}
    }
}
pub proof fn marginal_assignment_floor(n:nat,w:spec_fn(nat)->real,g:spec_fn(nat)->bool,e:spec_fn(nat)->bool,
    group_floor:real,event_floor:real)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real,crate::read_risk::sum(n,w)==1real,
        group_floor<=order_mass(n,w,g),event_floor<=order_mass(n,w,e),
    ensures ({
        let raw=group_floor+event_floor-1real;
        (if raw>0real {raw} else {0real})<=order_mass(n,w,|i:nat|g(i) && e(i))
    }),
{
    intersection_mass(n,w,g,e);
}
// Each row is one addressed payload read. EOF carries zero bytes. The
// interval uses samples bracketing the syscall in that arm's own clock.
pub struct ReadMilestone {pub begin:nat,pub actual:nat,pub end:nat,pub bytes:nat}
pub open spec fn cursor_at(rows:Seq<ReadMilestone>,tick:nat,which:int)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {
        let r=rows.last();
        let t=if which<0 {r.end} else if which>0 {r.begin} else {r.actual};
        cursor_at(rows.drop_last(),tick,which)+if t<=tick {r.bytes} else {0nat}
    }
}
pub proof fn receipt_relative_cursor(rows:Seq<ReadMilestone>,stamp:nat,delay:nat)
    requires forall|i:int|0<=i<rows.len() ==> (#[trigger] rows[i]).begin<=rows[i].actual<=rows[i].end,
    ensures cursor_at(rows,stamp+delay,-1)<=cursor_at(rows,stamp+delay,0)<=cursor_at(rows,stamp+delay,1),
    decreases rows.len(),
{
    if rows.len()>0 {
        receipt_relative_cursor(rows.drop_last(),stamp,delay);
        let i=rows.len() as int-1;
        assert(rows[i].begin<=rows[i].actual<=rows[i].end);
    }
}
pub open spec fn serial_reads(rows:Seq<ReadMilestone>)->bool {
    &&& forall|i:int|0<=i<rows.len() ==> (#[trigger] rows[i]).begin<=rows[i].actual<=rows[i].end
    &&& forall|i:int,j:int|0<=i<j<rows.len() ==> (#[trigger] rows[i]).end<=(#[trigger] rows[j]).begin
}
proof fn completed_cursor(rows:Seq<ReadMilestone>,tick:nat)
    requires serial_reads(rows),forall|i:int|0<=i<rows.len() ==> (#[trigger] rows[i]).end<=tick,
    ensures cursor_at(rows,tick,-1)==cursor_at(rows,tick,0),cursor_at(rows,tick,0)==cursor_at(rows,tick,1),
    decreases rows.len(),
{
    if rows.len()>0 {
        completed_cursor(rows.drop_last(),tick);
        assert(rows[rows.len() as int-1].end<=tick);
    }
}
// At most one serial read straddles a tick. Its bytes arrive together.
pub proof fn indivisible_cursor(rows:Seq<ReadMilestone>,tick:nat)
    requires serial_reads(rows),
    ensures cursor_at(rows,tick,0)==cursor_at(rows,tick,-1) ||
            cursor_at(rows,tick,0)==cursor_at(rows,tick,1),
    decreases rows.len(),
{
    if rows.len()>0 {
        let i=rows.len() as int-1;
        let r=rows[i];
        assert(r.begin<=r.actual<=r.end);
        if r.begin<=tick<r.end {
            assert forall|j:int|0<=j<rows.drop_last().len() implies
                (#[trigger] rows.drop_last()[j]).end<=tick by {assert(rows[j].end<=rows[i].begin);}
            completed_cursor(rows.drop_last(),tick);
        } else {indivisible_cursor(rows.drop_last(),tick);}
    }
}
// Width zero denotes the terminal EOF. Even when the byte counts catch up,
// a different completed width remains in the stopped sequence.
pub proof fn completed_read_prefixes(l:Seq<nat>,r:Seq<nat>,common:nat,a:nat,b:nat)
    requires a<=l.len(),b<=r.len(),common<=l.len(),common<=r.len(),
        forall|i:int|0<=i<common ==> #[trigger] l[i]==r[i],
        common<l.len() && common<r.len() ==> l[common as int]!=r[common as int],
    ensures (l.take(a as int)==r.take(b as int)) == (a==b && a<=common),
{
    assert(l.take(a as int).len()==a && r.take(b as int).len()==b);
    if a==b && a<=common {
        assert(l.take(a as int) =~= r.take(b as int));
    } else if a==b {
        assert(l.take(a as int)[common as int]!=r.take(b as int)[common as int]);
    }
}
// Signed nanoseconds relative to each arm's receipt. A single shift d
// explains a row to radius e iff its interval of possible differences
// intersects [d-e,d+e]. The chosen pair stays inside both original brackets.
pub proof fn bracket_shift(l:int,h:int,r:int,s:int,d:int,e:int,x:int,y:int)
    requires l<=h,r<=s,0<=e,
    ensures l<=x<=h && r<=y<=s && d-e<=x-y<=d+e ==> l-s<=d+e && d-e<=h-r,
        l-s<=d+e && d-e<=h-r ==> ({
            let z=if l-s>d-e {l-s} else {d-e};
            let v=if r>l-z {r} else {l-z};
            &&& r<=v<=s && l<=v+z<=h && d-e<=z<=d+e
        }),
{}
// Both timestamps are on one host clock. The read cannot return before the
// corresponding atomic pipe write, or before the final writer release for EOF.
pub proof fn causal_pipe_delay(lo:int,hi:int,begin:int,end:int,release:int,read:int,delay:int,offset:int)
    requires lo<=hi,begin<=end,lo<=end,
    ensures ({
        let min_delay=if begin>hi {begin-hi} else {0int};
        let max_delay=end-lo;
        &&& lo<=release<=hi && begin<=read<=end && release<=read ==>
            min_delay<=read-release<=max_delay
        &&& (read+offset)-(release+offset)==read-release
        &&& min_delay<=delay<=max_delay ==> {
            let at=if lo>begin-delay {lo} else {begin-delay};
            &&& lo<=at<=hi && begin<=at+delay<=end && at<=at+delay
        }
    }),
{}

// The entry and post-poll samples bracket a successful readiness observation.
pub open spec fn unavailable(entry:int,release:int)->int {
    if release>entry {release-entry} else {0int}
}
pub proof fn pipe_probe_spans(lo:int,hi:int,entry:int,polled:int,end:int,release:int,u:int,target:int,offset:int)
    requires lo<=hi,entry<=polled<=end,lo<=polled,
    ensures ({
        let low=unavailable(entry,lo);
        let high=unavailable(entry,if hi<polled {hi} else {polled});
        let width=polled-entry;
        &&& width==(target-entry)+(polled-target)
        &&& (target+offset)-(entry+offset)==target-entry && (polled+offset)-(target+offset)==polled-target
        &&& 0<=low<=high<=width
        &&& lo<=release<=hi && release<=polled ==> {
            let wait=unavailable(entry,release);
            let ready=polled-(if release>entry {release} else {entry});
            &&& low<=wait<=high && width-high<=ready<=width-low
            &&& wait+ready+(end-polled)==end-entry
        }
        &&& low<=u<=high ==> {
            let at=if u==0 {lo} else {entry+u};
            &&& lo<=at<=hi && at<=polled && unavailable(entry,at)==u
        }
    }),
{}
// The native absolute sleep gates a completed request. Each trace watcher
// sample supplies only an upper bound on the corresponding syscall event.
pub proof fn request_release_partition(entry_floor:int,target:int,entry_cap:int,return_cap:int,header:int,
    entry:int,returned:int,late:int,wake:int,transport:int)
    requires entry_floor<=entry_cap<=return_cap<=header,target<=return_cap,
    ensures ({
        let floor=if entry_floor>target {entry_floor} else {target};
        let max_late=if entry_cap>target {entry_cap-target} else {0int};
        &&& entry_floor<=entry<=entry_cap && entry<=returned<=return_cap && target<=returned ==> {
            let eligible=if entry>target {entry} else {target};
            &&& floor-target<=eligible-target<=max_late
            &&& 0<=returned-eligible<=return_cap-floor
            &&& header-return_cap<=header-returned<=header-floor
            &&& (eligible-target)+(returned-eligible)+(header-returned)==header-target
        }
        &&& floor-target<=late<=max_late && 0<=wake && header-return_cap<=transport &&
            late+wake+transport==header-target ==> {
            let e=if late>0 {target+late} else if entry_cap<target {entry_cap} else {target};
            let eligible=if e>target {e} else {target};
            let r=header-transport;
            &&& entry_floor<=e<=entry_cap && e<=r<=return_cap && target<=r
            &&& eligible-target==late && r-eligible==wake && header-r==transport
        }
    }),
{}
// The owner makes one decision byte available between its pre-send and
// post-send samples. The client consumes it before entering the release sleep.
// For older traces the completed prompt query supplies the pre-send floor.
pub proof fn owner_release_partition(target:int,floor:int,after:int,cap:int,
    available:int,entry:int,owner:int,rest:int)
    requires floor<=after, floor<=cap,
    ensures ({
        let high=if after<cap {after} else {cap};
        let low=unavailable(target,floor);
        let max_owner=unavailable(target,high);
        let max_total=unavailable(target,cap);
        &&& floor<=available<=after && available<=entry<=cap ==> {
            let x=unavailable(target,available);
            let total=unavailable(target,entry);
            &&& low<=x<=max_owner && 0<=total-x<=max_total-low && total<=max_total
            &&& x+(total-x)==total
        }
        &&& low<=owner<=max_owner && 0<=rest && owner+rest<=max_total ==> {
            let a=if owner==0 {floor} else {target+owner};
            let e=if owner+rest==0 {floor} else {target+owner+rest};
            &&& floor<=a<=after && a<=e<=cap
            &&& unavailable(target,a)==owner && unavailable(target,e)==owner+rest
        }
    }),
{}
// Compose owner availability with the native sleep and the first request
// header. Every admitted tuple of four durations has one common timeline.
pub proof fn cover_request_clock_witness(target:int,floor:int,after:int,cap:int,returned_cap:int,
    header:int,owner:int,rest:int,wake:int,transport:int)
    requires floor<=after, floor<=cap<=returned_cap<=header, target<=returned_cap,
        unavailable(target,floor)<=owner<=unavailable(target,if after<cap {after} else {cap}),
        0<=rest, owner+rest<=unavailable(target,cap), wake>=0, transport>=header-returned_cap,
        owner+rest+wake+transport==header-target,
    ensures ({
        let a=if owner==0 {floor} else {target+owner};
        let e=if owner+rest==0 {floor} else {target+owner+rest};
        let returned=header-transport;
        &&& floor<=a<=after && a<=e<=cap && e<=returned<=returned_cap && target<=returned
        &&& unavailable(target,a)==owner && unavailable(target,e)-owner==rest
        &&& returned-(if e>target {e} else {target})==wake && header-returned==transport
    }),
{
    owner_release_partition(target,floor,after,cap,floor,floor,owner,rest);
}
// The watcher upper-bounds the first decision read and its eventual return.
pub proof fn decision_read_partition(auth:int,entry_cap:int,send_floor:int,available_cap:int,return_cap:int,
    entry:int,available:int,returned:int,missing:int,duration:int)
    requires auth<=entry_cap<=return_cap, auth<=send_floor<=available_cap<=return_cap,
    ensures ({
        let low=unavailable(entry_cap,send_floor);
        &&& auth<=entry<=entry_cap && send_floor<=available<=available_cap &&
            entry<=returned<=return_cap && available<=returned ==> {
            let u=unavailable(entry,available);
            let d=returned-entry;
            &&& low<=u<=available_cap-auth && u<=d<=return_cap-auth
            &&& 0<=d-u<=return_cap-send_floor
        }
        &&& low<=missing<=available_cap-auth && missing<=duration<=return_cap-auth &&
            duration-missing<=return_cap-send_floor ==> {
            let begin=if auth>send_floor-missing {auth} else {send_floor-missing};
            let ready=begin+missing;
            let end=begin+duration;
            &&& auth<=begin<=entry_cap && send_floor<=ready<=available_cap
            &&& begin<=end<=return_cap && ready<=end
            &&& unavailable(begin,ready)==missing && end-begin==duration
        }
    }),
{}
// lo is the greatest row lower bound; hi is the least row upper bound.
pub proof fn integer_shift_radius(lo:int,hi:int,shift:int,radius:int)
    ensures ({
        let e=if lo<=hi {0int} else {(lo-hi+1)/2};
        let d=lo-e;
        &&& e>=0 && lo<=d+e && d-e<=hi
        &&& (radius>=0 && lo<=shift+radius && shift-radius<=hi ==> e<=radius)
    }),
{}
pub open spec fn audited_trial<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,a:Auditor<S,R,C,T,O>,
    p:Pair<S,R,C,T,O,U,A>)->bool {
    audited_prefix(left,right,a,p.env,p.host,p.left,p.right,Seq::empty(),j::ltrial(p).tape,j::rtrial(p).tape)
}
pub proof fn audited_application_bound<S,R,C,T,O,U,A>(
    left:j::World<S,C,View<O>,U,A>,right:j::World<R,T,View<O>,U,A>,
    n:nat,weight:spec_fn(nat)->real,trial:spec_fn(nat)->Pair<S,R,C,T,O,U,A>,
    audits:spec_fn(nat)->Auditor<S,R,C,T,O>)
    requires forall|i:nat| i<n ==> #[trigger] weight(i)>=0real,
    ensures ({
        let x=|i:nat|j::bit(left,j::ltrial(trial(i))) as real;
        let y=|i:nat|j::bit(right,j::rtrial(trial(i))) as real;
        let f=|i:nat|if audited_trial(left,right,audits(i),trial(i)){0real}else{1real};
        let gap=crate::read_risk::avg(n,weight,x)-crate::read_risk::avg(n,weight,y);
        -crate::read_risk::avg(n,weight,f)<=gap<=crate::read_risk::avg(n,weight,f)
    }),
{
    let l=|i:nat|j::ltrial(trial(i));
    let r=|i:nat|j::rtrial(trial(i));
    separate_tape_application_bound(left,right,n,weight,l,r,audits);
    assert((|i:nat|j::bit(left,l(i)) as real) =~= (|i:nat|j::bit(left,j::ltrial(trial(i))) as real));
    assert((|i:nat|j::bit(right,r(i)) as real) =~= (|i:nat|j::bit(right,j::rtrial(trial(i))) as real));
    assert((|i:nat|if stopped_pair_audited(left,right,audits(i),l(i),r(i)){0real}else{1real})
        =~= (|i:nat|if audited_trial(left,right,audits(i),trial(i)){0real}else{1real}));
}
}
