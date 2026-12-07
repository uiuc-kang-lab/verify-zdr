//! Finite comparisons of separately executed, adaptively selected receipt actions.
use vstd::prelude::*;
use super::receipt_policy::{self, Laws};
use mixed_receipt::{Return,mixed_observer::Public};
#[cfg(verus_keep_ghost)] use mixed_receipt::mixed_observer::visible;
use joint_environment::{self as env,Bytes,PrivateReply};

verus! {
pub type History=env::History<Public>;
pub type Environment=env::Env<Public,Option<usize>>;
pub type Stop=env::Test<Public>;
pub struct V2Arm;
pub struct OriginalArm;

/// Everything retained here was observed at a single completed driver invocation.
pub ghost struct Sample {
    pub signal:Bytes,pub wire:Option<usize>,pub private:Option<usize>,pub raw:Option<Return>,pub window:Option<(bool,Seq<u8>)>,
    pub observed:Seq<PrivateReply>,pub authorized:Seq<PrivateReply>,
}
impl Sample {
    pub open spec fn round(&self,authorized:bool)->env::Round<Public> {
        env::Round{signal:self.signal,public:visible(self.raw),private:if authorized{self.authorized}else{self.observed}}
    }
}
pub open spec fn sourced(laws:Laws,h:receipt_policy::History,x:Sample)->bool {
    &&& x.raw.is_some()==(x.wire.is_some() && super::callable_receipt(x.window))
    &&& (x.raw matches Some(r) ==> x.wire.is_some() && r.exact(x.wire.unwrap(),x.window) &&
        receipt_policy::permitted(laws,h,x.signal,r.call()))
}
pub ghost struct Trace<A>{
    samples:Seq<Sample>,seen:History,environment:Environment,laws:Laws,authorized:bool,
    marker:core::marker::PhantomData<A>,
}
impl<A> Trace<A>{
    pub closed spec fn rows(&self)->Seq<Sample>{self.samples}
    pub closed spec fn history(&self)->History{self.seen}
    pub closed spec fn laws(&self)->Laws{self.laws}
    pub closed spec fn environment(&self)->Environment{self.environment}
    pub closed spec fn authorized(&self)->bool{self.authorized}
    pub open spec fn legal(&self,i:int)->bool {
        let x=self.rows()[i];let h=self.history().take(i);let host=env::host_history(h);
        &&& self.history()[i]==x.round(self.authorized())
        &&& (self.environment())(h)==Some((x.private,x.signal))
        &&& x.wire==(self.laws().choose)(host,x.signal)
        &&& sourced(self.laws(),host,x)
    }
    pub open spec fn valid(&self)->bool {
        &&& self.rows().len()==self.history().len()
        &&& forall|i:int| 0<=i<self.rows().len() ==> #[trigger] self.legal(i)
    }
    pub proof fn empty(e:Environment,p:Laws,authorized:bool)->(t:Self)
        ensures t.valid(),t.history().len()==0,t.rows().len()==0,t.laws()==p,t.environment()==e,t.authorized()==authorized,
    {Self{samples:Seq::empty(),seen:Seq::empty(),environment:e,laws:p,authorized,marker:core::marker::PhantomData}}

    proof fn returned(&self,x:Sample)->(t:Self)
        requires self.valid(),(self.environment())(self.history())==Some((x.private,x.signal)),
            x.wire==(self.laws().choose)(env::host_history(self.history()),x.signal),
            sourced(self.laws(),env::host_history(self.history()),x),
        ensures t.valid(),t.rows()==self.rows().push(x),t.history()==self.history().push(x.round(self.authorized())),
            t.laws()==self.laws(),t.environment()==self.environment(),t.authorized()==self.authorized(),
    {
        let t=Self{samples:self.rows().push(x),seen:self.history().push(x.round(self.authorized())),
            environment:self.environment(),laws:self.laws(),authorized:self.authorized(),marker:core::marker::PhantomData};
        assert forall|i:int| 0<=i<t.rows().len() implies #[trigger] t.legal(i) by {
            if i<self.rows().len(){
                assert(self.legal(i));assert(t.history().take(i) =~= self.history().take(i));
            }else{assert(t.history().take(i) =~= self.history());}
        }
        t
    }
}

pub enum End { Budget, Stop, EnvironmentStop, MissingV2, MissingOriginal, MissingBoth, Public, Private }
pub ghost struct First {pub index:nat,pub end:End}
impl First{
    pub open spec fn differs(&self)->bool {self.end is Public || self.end is Private}
}
pub open spec fn ready(e:Environment,stop:Stop,h:History,n:nat)->bool {
    h.len()<n && !stop(h) && e(h).is_some()
}
pub open spec fn compatible(v:Trace<V2Arm>,o:Trace<OriginalArm>)->bool {
    v.valid() && o.valid() && v.environment()==o.environment() && v.laws()==o.laws()
}
pub open spec fn same_selection(x:Sample,y:Sample)->bool {
    x.signal==y.signal && x.wire==y.wire && x.private==y.private
}
pub open spec fn exact(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,f:First)->bool {
    let k=f.index as int;let a=v.history();let b=o.history();let h=a.take(k);
    &&& k<=n && k<=a.len() && k<=b.len() && h==b.take(k)
    &&& forall|i:int| 0<=i<k ==> ready(v.environment(),stop,#[trigger] a.take(i),n)
    &&& forall|i:int| 0<=i<k ==> same_selection(#[trigger] v.rows()[i],o.rows()[i])
    &&& match f.end {
        End::Budget=>k==n,
        End::Stop=>k<n && stop(h),
        End::EnvironmentStop=>k<n && !stop(h) && (v.environment())(h).is_none(),
        End::MissingV2=>ready(v.environment(),stop,h,n) && k==a.len() && k<b.len(),
        End::MissingOriginal=>ready(v.environment(),stop,h,n) && k<a.len() && k==b.len(),
        End::MissingBoth=>ready(v.environment(),stop,h,n) && k==a.len() && k==b.len(),
        End::Public=>ready(v.environment(),stop,h,n) && k<a.len() && k<b.len() &&
            same_selection(v.rows()[k],o.rows()[k]) && a[k].public!=b[k].public,
        End::Private=>ready(v.environment(),stop,h,n) && k<a.len() && k<b.len() &&
            same_selection(v.rows()[k],o.rows()[k]) && a[k].public==b[k].public && a[k].private!=b[k].private,
    }
}
proof fn scan(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,i:nat)->(f:First)
    requires compatible(v,o),i<=n,i<=v.rows().len(),i<=o.rows().len(),
        v.history().take(i as int)==o.history().take(i as int),
        forall|j:int| 0<=j<i ==> ready(v.environment(),stop,#[trigger] v.history().take(j),n),
        forall|j:int| 0<=j<i ==> same_selection(#[trigger] v.rows()[j],o.rows()[j]),
    ensures exact(v,o,n,stop,f),i<=f.index,
    decreases n-i,
{
    let a=v.history();let b=o.history();let k=i as int;let h=a.take(k);
    if i==n{return First{index:i,end:End::Budget};}
    if stop(h){return First{index:i,end:End::Stop};}
    if (v.environment())(h).is_none(){return First{index:i,end:End::EnvironmentStop};}
    if i==a.len(){return First{index:i,end:if i==b.len(){End::MissingBoth}else{End::MissingV2}};}
    if i==b.len(){return First{index:i,end:End::MissingOriginal};}
    assert(v.legal(k) && o.legal(k));
    assert(same_selection(v.rows()[k],o.rows()[k]));
    if a[k].public!=b[k].public{return First{index:i,end:End::Public};}
    if a[k].private!=b[k].private{return First{index:i,end:End::Private};}
    assert(a[k]==b[k]);
    assert(a.take(k+1) =~= h.push(a[k]));
    assert(b.take(k+1) =~= h.push(b[k]));
    scan(v,o,n,stop,i+1)
}
/// Compare actual prefixes until a committed stop, exhausted record, or first unequal observation.
pub proof fn first_difference(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop)->(f:First)
    requires compatible(v,o),ensures exact(v,o,n,stop,f),
{
    assert(v.history().take(0) =~= o.history().take(0));
    scan(v,o,n,stop,0)
}

pub open spec fn finished<A>(t:Trace<A>,n:nat,stop:Stop,k:nat)->bool {
    &&& k<=n && k<=t.history().len()
    &&& forall|i:int| 0<=i<k ==> ready(t.environment(),stop,#[trigger] t.history().take(i),n)
    &&& !ready(t.environment(),stop,t.history().take(k as int),n)
}
proof fn shorter<T>(a:Seq<T>,b:Seq<T>,k:nat,i:nat)
    requires i<=k<=a.len(),k<=b.len(),a.take(k as int)==b.take(k as int),
    ensures a.take(i as int)==b.take(i as int),
{assert(a.take(i as int) =~= a.take(k as int).take(i as int));
 assert(b.take(i as int) =~= b.take(k as int).take(i as int));}

/// A fixed test can distinguish complete stopped runs only after a differing actual return.
pub proof fn stopped_test(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,test:env::Test<Public>,l:nat,r:nat)->(f:First)
    requires compatible(v,o),finished(v,n,stop,l),finished(o,n,stop,r),
    ensures exact(v,o,n,stop,f),!(f.end is MissingV2 || f.end is MissingOriginal || f.end is MissingBoth),
        f.differs()==(v.history().take(l as int)!=o.history().take(r as int)),
        test(v.history().take(l as int))!=test(o.history().take(r as int)) ==> f.differs() && f.index<l && f.index<r,
{
    let f=first_difference(v,o,n,stop);let k=f.index;let a=v.history();let b=o.history();
    assert(k<=l) by {if l<k{assert(ready(v.environment(),stop,a.take(l as int),n));}}
    assert(k<=r) by {if r<k{shorter(a,b,k,r);assert(ready(v.environment(),stop,a.take(r as int),n));}}
    match f.end {
        End::Budget|End::Stop|End::EnvironmentStop=>{
            assert(!ready(v.environment(),stop,a.take(k as int),n));
            if k<l{assert(ready(v.environment(),stop,a.take(k as int),n));}
            if k<r{assert(ready(o.environment(),stop,b.take(k as int),n));}
        },
        _=>{
            assert(ready(v.environment(),stop,a.take(k as int),n));
            assert(k<l && k<r);
            assert(f.differs());
            assert(a.take(l as int)[k as int]==a[k as int] && b.take(r as int)[k as int]==b[k as int]);
        },
    }
    f
}
}

verus! {
proof fn no_later(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,f:First,g:First)
    requires exact(v,o,n,stop,f),exact(v,o,n,stop,g),compatible(v,o),f.index<g.index,
    ensures false,
{
    let k=f.index as int;let j=g.index as int;let a=v.history();let b=o.history();
    assert(ready(v.environment(),stop,a.take(k),n));
    assert(a.take(j)[k]==a[k] && b.take(j)[k]==b[k]);
    match f.end {
        End::Budget|End::Stop|End::EnvironmentStop|End::MissingBoth|End::MissingV2|End::MissingOriginal=>{},
        End::Public|End::Private=>{assert(a[k]==b[k]);}
    }
}
pub proof fn unique_first(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,f:First,g:First)
    requires compatible(v,o),exact(v,o,n,stop,f),exact(v,o,n,stop,g),
    ensures f==g,
{
    if f.index<g.index{no_later(v,o,n,stop,f,g);}
    if g.index<f.index{no_later(v,o,n,stop,g,f);}
    match f.end {
        End::Budget|End::Stop|End::EnvironmentStop|End::MissingBoth|End::MissingV2|End::MissingOriginal|End::Public|End::Private=>{}
    }
}
pub proof fn unique_stop<A>(t:Trace<A>,n:nat,stop:Stop,l:nat,r:nat)
    requires finished(t,n,stop,l),finished(t,n,stop,r),ensures l==r,
{
    if l<r{assert(ready(t.environment(),stop,t.history().take(l as int),n));}
    if r<l{assert(ready(t.environment(),stop,t.history().take(r as int),n));}
}
/// A public first difference requires different actual receipt offers or offered bytes.
pub proof fn public_window(v:Trace<V2Arm>,o:Trace<OriginalArm>,n:nat,stop:Stop,f:First)
    requires compatible(v,o),exact(v,o,n,stop,f),f.end is Public,
    ensures v.rows()[f.index as int].window!=o.rows()[f.index as int].window,
{
    let k=f.index as int;let x=v.rows()[k];let y=o.rows()[k];
    assert(v.legal(k) && o.legal(k));
    if x.window==y.window {
        if let Some(left)=x.raw {
            let right=y.raw.unwrap();
            match (left,right){
                (Return::Write{raw:r,bytes:a,..},Return::Write{raw:s,bytes:b,..})=>{
                    assert(r==s);
                    match r{mixed_receipt::RawWrite::Error(_)=>{assert(a@ =~= b@);},_=>{}}
                    assert(visible(x.raw)==visible(y.raw));
                },
                (Return::Flush{raw:r,..},Return::Flush{raw:s,..})=>{assert(r==s);}
                _=>{},
            }
        }
        assert(visible(x.raw)==visible(y.raw));
    }
}
}

use super::{Checkpoint,RawPort,ApplicationRoute,TrafficOracle,PublicProjection,Digest,Primitives,Handler,SecondReply,Ledger,Sessions,Grant,client};
use super::{generic_receipt_driver as driver,original_recipient::Writers};
use receipt_policy::Policy;
use application_scheduler::PrivateResponse;
use owned_application::{PrivatePort,PrivateResult,borrowed_ideal_receipt::retry_private_port::LegacyStep};

verus! {
pub open spec fn aligned<A,Q:Policy>(t:Trace<A>,p:Q)->bool {
    t.valid() && p.valid() && t.laws()==p.laws() && env::host_history(t.history())==p.rounds()
}
pub open spec fn extended<A>(t:Trace<A>,u:Trace<A>,x:Sample)->bool {
    &&& u.valid() && u.laws()==t.laws() && u.environment()==t.environment() && u.authorized()==t.authorized()
    &&& u.rows()==t.rows().push(x) && u.history()==t.history().push(x.round(t.authorized()))
}
proof fn observe<A,Q:Policy>(t:Trace<A>,p:Q,next:Q,x:Sample)->(u:Trace<A>)
    requires aligned(t,p),(t.environment())(t.history())==Some((x.private,x.signal)),
        x.wire==driver::choice(p,x.signal),driver::recorded(p,next,x.signal,x.window,x.raw),
    ensures aligned(u,next),extended(t,u,x),
{
    let u=t.returned(x);
    assert(env::host_history(u.history()) =~= env::host_history(t.history()).push((x.signal,visible(x.raw))));
    u
}

/// Extend this arm only after its actual independently addressed driver returns.
pub fn v2<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,Q:Policy>(
    app:&mut Sessions<'p,C,N,R,H,P>,policy:&mut Q,signal:&[u8],private:Option<usize>,Ghost(t):Ghost<Trace<V2Arm>>,
)->(out:((Option<Return>,bool,Ghost<Option<PrivateResult<H>>>),Ghost<Trace<V2Arm>>))
    requires old(app).valid(),aligned(t,*old(policy)),(t.environment())(t.history())==Some((private,signal@)),
    ensures final(app).valid(),final(app).log()==old(app).log(),aligned(out.1@,*final(policy)),out.0.1==out.0.2@.is_some(),
        ({let w=driver::choice(*old(policy),signal@);
            let window=match w{Some(s)=>old(app).receipt_window(s),None=>None};
            let delivered=super::v2_recipient::replies(out.0.2@);
            &&& driver::recorded(*old(policy),*final(policy),signal@,window,out.0.0)
            &&& extended(t,out.1@,Sample{signal:signal@,wire:w,private,raw:out.0.0,window,observed:delivered,authorized:delivered})
        }),
{
    let ghost p=*policy;let ghost wire=driver::choice(p,signal@);
    let ghost window=match wire{Some(s)=>app.receipt_window(s),None=>None};
    let actual=driver::v2(app,policy,signal,private);
    let ghost next;
    proof {
        let d=super::v2_recipient::replies(actual.2@);
        next=observe(t,p,*policy,Sample{signal:signal@,wire,private,raw:actual.0,window,observed:d,authorized:d});
    }
    (actual,Ghost(next))
}

pub fn original<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,Q:Policy>(
    writers:&mut Writers<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,policy:&mut Q,signal:&[u8],private:Option<usize>,Ghost(t):Ghost<Trace<OriginalArm>>,
)->(out:((Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>),Ghost<Trace<OriginalArm>>)) where G::Reply:SecondReply,
    requires old(writers).valid(),old(ledger).valid(),aligned(t,*old(policy)),(t.environment())(t.history())==Some((private,signal@)),
    ensures final(writers).valid(),final(ledger).valid(),aligned(out.1@,*final(policy)),out.0.2@.1.returned==out.0.1,
        out.0.2@.1.authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()),
        ({let w=driver::choice(*old(policy),signal@);
            let window=match w{Some(s)=>old(writers).window(old(ledger),s),None=>None};
            &&& driver::recorded(*old(policy),*final(policy),signal@,window,out.0.0)
            &&& extended(t,out.1@,Sample{signal:signal@,wire:w,private,raw:out.0.0,window,
                observed:out.0.2@.1.observed,authorized:out.0.2@.1.authorized})
        }),
{
    let ghost p=*policy;let ghost wire=driver::choice(p,signal@);
    let ghost window=match wire{Some(s)=>writers.window(ledger,s),None=>None};
    let actual=driver::original(writers,ledger,policy,signal,private);
    let ghost next;
    proof {
        next=observe(t,p,*policy,Sample{signal:signal@,wire,private,raw:actual.0,window,
            observed:actual.2@.1.observed,authorized:actual.2@.1.authorized});
    }
    (actual,Ghost(next))
}
}
