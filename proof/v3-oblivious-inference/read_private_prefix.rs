//! Count and decoded private reads after a single authorized record handoff.
use crate::{joint as j,isolated_counts as count,isolated_stream as st,isolated_application as app,
    isolated_qwen as qwen,read_authenticated_body as body};
use crate::{public_dispatcher as dispatch,checkpoint_queue::Queue,receipt_transport_cut as transport,
    readiness_checkpoint::qualifying};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{Hash,Io},noise_nk::Primitives};
use confined_inference::v3_wire as wire;
use crate::mailbox_pipe::owner;
use vstd::prelude::*;

verus! {
pub open spec fn head(s:Seq<u8>,n:nat)->Seq<u8> {
    s.take(count::min(n,s.len()) as int)
}
pub open spec fn seen(s:Option<Seq<u8>>,n:nat)->Option<Seq<u8>> {
    if n==0 {None} else {match s {Some(bytes)=>Some(head(bytes,n)),None=>None}}
}
pub open spec fn rest(s:Seq<u8>,n:nat)->Option<Seq<u8>> {
    if n<s.len() {Some(s.skip(n as int))} else {None}
}
proof fn partition(a:Seq<u8>,b:Seq<u8>,n:nat,d:nat)
    requires n>0,
    ensures (head(a,n+d)==head(b,n+d))==
        (head(a,n)==head(b,n) && seen(rest(a,n),d)==seen(rest(b,n),d)),
{
    assert(head(head(a,n+d),n) =~= head(a,n));
    assert(head(head(b,n+d),n) =~= head(b,n));
    if n<a.len() && n<b.len() {
        assert(head(a,n+d) =~= head(a,n)+head(a.skip(n as int),d));
        assert(head(b,n+d) =~= head(b,n)+head(b.skip(n as int),d));
        assert(head(a,n+d).skip(n as int) =~= head(a.skip(n as int),d));
        assert(head(b,n+d).skip(n as int) =~= head(b.skip(n as int),d));
    } else {
        if n>=a.len() {assert(head(a,n+d) =~= a);assert(head(a,n) =~= a);}
        if n>=b.len() {assert(head(b,n+d) =~= b);assert(head(b,n) =~= b);}
    }
}
proof fn fragments(x:st::Mailbox,y:st::Mailbox,n:nat,d:nat)
    requires x.0 ==> x.1.is_none(),y.0 ==> y.1.is_none(),
    ensures ({
        let a=st::mailbox_read(x,None,st::Read::UpTo(n));let b=st::mailbox_read(y,None,st::Read::UpTo(n));
        (seen(x.1,n+d)==seen(y.1,n+d))==(a.1==b.1 && seen(a.0.1,d)==seen(b.0.1,d))
    }),
{
    if n>0 {
        if let (Some(a),Some(b))=(x.1,y.1) {partition(a,b,n,d);}
    }
}
pub type Driver<M,A,C,O>=spec_fn(M,Seq<u8>,A,C)->(M,count::Io,O);
pub open spec fn real<M,A,C,O>(driver:Driver<M,A,C,O>,addr:j::Address)
    ->j::World<(M,count::State<Seq<u8>>,st::Reader),C,body::Row<O>,st::Request,A> {
    |s:(M,count::State<Seq<u8>>,st::Reader),u:st::Request,a:A,c:C|{
        let (m,op,o)=driver(s.0,u.0,a,c);let (b,n)=count::transfer(s.1,op,arbitrary());
        let (r,part)=st::cursor_read(s.2,None,u.1);
        ((m,b,r),(o,n),app::delivered(addr,part))
    }
}
pub open spec fn ideal<M,A,C,O>(driver:Driver<M,A,C,O>,addr:j::Address)
    ->j::World<(M,count::State<nat>,st::Mailbox),C,body::Row<O>,st::Request,A> {
    |s:(M,count::State<nat>,st::Mailbox),u:st::Request,a:A,c:C|{
        let (m,op,o)=driver(s.0,u.0,a,c);let (b,n)=count::count(s.1,op);
        let (r,part)=st::mailbox_read(s.2,None,u.1);
        ((m,b,r),(o,n),app::delivered(addr,part))
    }
}
pub open spec fn demand<S,C,P,A>(w:j::World<S,C,P,st::Request,A>,s:S,e:j::Env<P,st::Request>,
    f:j::Host<P,A>,h:j::History<P>,coins:Seq<C>)->nat decreases coins.len(),
{
    if coins.len()==0 || e(h).is_none() {0} else {
        let cmd=e(h).unwrap();
        match cmd.0.1 {st::Read::Close=>0,st::Read::UpTo(n)=>{
            let (z,row)=j::advance(w,f,s,h,cmd,coins[0]);
            n+demand(w,z,e,f,h.push(row),coins.skip(1))
        }}
    }
}
proof fn common_public<M,A,C,O>(driver:Driver<M,A,C,O>,addr:j::Address,m:M,b:count::State<Seq<u8>>,
    r:st::Reader,k:st::Mailbox,e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,
    h:j::History<body::Row<O>>,coins:Seq<C>)
    ensures public_match(real(driver,addr),ideal(driver,addr),(m,b,r),(m,count::remaining(b),k),e,f,h,coins,coins),
    decreases coins.len(),
{
    if coins.len()>0 && e(h).is_some() {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);let c=coins[0];
        let (z,row)=j::advance(real(driver,addr),f,(m,b,r),h,cmd,c);
        let (t,other)=j::advance(ideal(driver,addr),f,(m,count::remaining(b),k),h,cmd,c);
        count::count_step(b,driver(m,cmd.0.0,a,c).1,arbitrary());
        assert(t.0==z.0 && t.1==count::remaining(z.1) && other.public==row.public);
        common_public(driver,addr,z.0,z.1,z.2,t.2,e,f,h.push(row),coins.skip(1));
    }
}
pub open spec fn reader(text:Option<Seq<u8>>)->st::Reader {
    (false,match text {Some(bytes)=>Some(st::Cursor{record:bytes,offset:0}),None=>None})
}
pub open spec fn recipient(record:Option<Seq<u8>>,owner:j::Address,dest:j::Address,grant:bool)->Option<Seq<u8>> {
    let rows=app::delivered(dest,if grant {record} else {None});
    qwen::render(st::handoff(rows,owner))
}
pub proof fn application<M,A,C,O>(record:Option<Seq<u8>>,authorized:Option<Seq<u8>>,
    driver:Driver<M,A,C,O>,addr:j::Address,dest:j::Address,grant:bool,m:M,e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,
    h:j::History<body::Row<O>>,coins:Seq<C>)
    requires record matches Some(b) ==> b.len()==16,
    ensures ({
        let l=real(driver,addr);let v=ideal(driver,addr);
        let x=(m,body::buffer(record),reader(recipient(record,addr,dest,grant)));
        let y=(m,body::counter(record.is_some()),(false,recipient(authorized,addr,dest,grant)));
        let d=demand(l,x,e,f,h,coins);
        (j::run(l,e,f,x,h,coins)==j::run(v,e,f,y,h,coins))==
            (seen(recipient(record,addr,dest,grant),d)==seen(recipient(authorized,addr,dest,grant),d))
    }),
{
    let l=real(driver,addr);let v=ideal(driver,addr);
    let text=recipient(record,addr,dest,grant);let r=reader(text);let k=(false,recipient(authorized,addr,dest,grant));
    let b=body::buffer(record);
    if let Some(bytes)=text {assert(bytes.skip(0) =~= bytes);}
    assert(st::pending(r).1==text);
    common_public(driver,addr,m,b,r,k,e,f,h,coins);
    separate(driver,driver,addr,(m,b,r),(m,body::counter(record.is_some()),k),e,f,h,coins,coins);
}

pub proof fn cancellation<M,A,C,O>(weights:Seq<f32>,user:Seq<u8>,request:Seq<u8>,a:Seq<u8>,b:Seq<u8>,
    ls:bool,rs:bool,bit:bool,driver:Driver<M,A,C,O>,addr:j::Address,dest:j::Address,grant:bool,m:M,
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,h:j::History<body::Row<O>>,coins:Seq<C>)
    requires qwen::request_for(user,request),wire::genuine(weights,request,a,ls),wire::genuine(weights,request,b,rs),
    ensures ({
        let left=if bit {Some(a)} else {None};let right=if bit {Some(b)} else {None};
        let l=real(driver,addr);let v=ideal(driver,addr);
        let x=(m,body::buffer(left),reader(recipient(left,addr,dest,grant)));
        let y=(m,body::counter(bit),(false,recipient(right,addr,dest,grant)));
        let d=demand(l,x,e,f,h,coins);
        (j::run(l,e,f,x,h,coins)!=j::run(v,e,f,y,h,coins))==
            (bit && grant && addr==dest && d>0 && ls!=rs && qwen::render(Some(if ls {b} else {a})).is_some())
    }),
{
    let left=if bit {Some(a)} else {None};let right=if bit {Some(b)} else {None};
    application(left,right,driver,addr,dest,grant,m,e,f,h,coins);
    qwen::independent_cancellation(weights,user,request,a,b,ls,rs);
    if ls {assert(qwen::render(Some(a)).is_none());}
    if rs {assert(qwen::render(Some(b)).is_none());}
}

pub fn genuine<P:Primitives,I:Io,D:Hash,M,A,C,O>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],
    Ghost(at):Ghost<Option<nat>>,Ghost(cut):Ghost<nat>,Ghost(gate):Ghost<nat>,Ghost(q):Ghost<Queue>,
    Ghost(p):Ghost<dispatch::Phase>,Ghost(op):Ghost<Option<dispatch::Opportunity>>,
    Ghost(authorized):Ghost<Option<Seq<u8>>>,Ghost(driver):Ghost<Driver<M,A,C,O>>,Ghost(m):Ghost<M>,
    Ghost(addr):Ghost<j::Address>,Ghost(target):Ghost<j::Address>,Ghost(grant):Ghost<bool>,
    Ghost(e):Ghost<j::Env<body::Row<O>,st::Request>>,Ghost(f):Ghost<j::Host<body::Row<O>,A>>,
    Ghost(h):Ghost<j::History<body::Row<O>>>,Ghost(coins):Ghost<Seq<C>>)->(out:ReadResult)
    requires awaiting.valid(),
    ensures ({
        let raw=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),final(wire)@.skip(4)).unwrap();
        let delivered=out is Delivered;
        let ready=delivered && 256*(raw[2] as int)+raw[3] as int==26 && raw[13]==0 && qualifying(raw.subrange(14,30));
        let phase=dispatch::Phase{receipt:if delivered {at} else {None},record:if ready {at} else {None},..p};
        let pulse=dispatch::view(q,phase,cut,gate,op).0;
        let record=body::released(out,final(dest)@,at,cut,p.reached);
        let left=recipient(record,addr,target,grant);
        let right=recipient(if pulse==Some(true) {authorized} else {None},addr,target,grant);
        let l=real(driver,addr);let x=(m,body::buffer(record),reader(left));
        let v=ideal(driver,addr);let y=(m,body::counter(pulse==Some(true)),(false,right));
        let d=demand(l,x,e,f,h,coins);
        &&& !transport::response_slot_available(awaiting) ==>
            !delivered && final(io).observed()==old(io).observed()
        &&& delivered ==> final(io).observed().len()==old(io).observed().len()+36
        &&& I::complete_by_count() ==> (delivered==(final(io).observed().len()==old(io).observed().len()+36))
        &&& pulse==(if p.reached {Some(record.is_some())} else {None})
        &&& (j::run(l,e,f,x,h,coins)==j::run(v,e,f,y,h,coins))==(seen(left,d)==seen(right,d))
    }),
{
    let out=transport::genuine_response_cut::<P,I,D>(awaiting,io,wire,scratch,dest,
        Ghost(at),Ghost(cut),Ghost(gate),Ghost(q),Ghost(p),Ghost(op));
    proof {
        let record=body::released(out,dest@,at,cut,p.reached);
        assert(record.is_some()==(p.reached && transport::genuine_slot(out,dest@,at,cut)));
        application(record,if record.is_some() {authorized} else {None},driver,addr,target,grant,m,e,f,h,coins);
    }
    out
}

// Evaluate separate drivers on the real history until a public difference or
// stop. Private rows are generated by the two cursors, never given as inputs.
pub open spec fn public_match<S,R,C,T,P,U,A>(l:j::World<S,C,P,U,A>,v:j::World<R,T,P,U,A>,x:S,y:R,
    e:j::Env<P,U>,f:j::Host<P,A>,h:j::History<P>,lc:Seq<C>,rc:Seq<T>)->bool decreases lc.len(),
{
    if e(h).is_none() {true} else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
        let cmd=e(h).unwrap();let (z,row)=j::advance(l,f,x,h,cmd,lc[0]);
        let (t,other)=j::advance(v,f,y,h,cmd,rc[0]);
        row.public==other.public && public_match(l,v,z,t,e,f,h.push(row),lc.skip(1),rc.skip(1))
    }
}
proof fn delivered_equal(addr:j::Address,p:Option<Seq<u8>>,q:Option<Seq<u8>>)
    ensures (app::delivered(addr,p)==app::delivered(addr,q))==(p==q),
{
    let a=app::delivered(addr,p);let b=app::delivered(addr,q);
    if p.is_some() {assert(a.len()==1 && a[0]==j::PrivateReply{address:addr,reply:j::Reply::Record(p.unwrap())});}
    else {assert(a.len()==0);}
    if q.is_some() {assert(b.len()==1 && b[0]==j::PrivateReply{address:addr,reply:j::Reply::Record(q.unwrap())});}
    else {assert(b.len()==0);}
    assert(st::handoff(a,addr)==p && st::handoff(b,addr)==q);
}
proof fn longer<S,C,P,U,A>(w:j::World<S,C,P,U,A>,s:S,e:j::Env<P,U>,f:j::Host<P,A>,
    h:j::History<P>,coins:Seq<C>)
    requires coins.len()>0,e(h).is_some(),
    ensures ({
        let (z,row)=j::advance(w,f,s,h,e(h).unwrap(),coins[0]);
        let end=j::run(w,e,f,s,h,coins);
        &&& end.len()>h.len()
        &&& end[h.len() as int]==row
    }),
{
    let (z,row)=j::advance(w,f,s,h,e(h).unwrap(),coins[0]);
    j::retains(w,e,f,z,h.push(row),coins.skip(1));
    let end=j::run(w,e,f,s,h,coins);
    assert(h.push(row).is_prefix_of(end));
    assert(h.push(row)[h.len() as int]==row);
}
pub proof fn separate<M,N,A,C,T,O>(left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,addr:j::Address,
    x:(M,count::State<Seq<u8>>,st::Reader),y:(N,count::State<nat>,st::Mailbox),
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,h:j::History<body::Row<O>>,lc:Seq<C>,rc:Seq<T>)
    requires x.2.1 matches Some(c) ==> c.offset<=c.record.len(),x.2.0 ==> x.2.1.is_none(),y.2.0 ==> y.2.1.is_none(),
    ensures ({
        let l=real(left,addr);let v=ideal(right,addr);let d=demand(l,x,e,f,h,lc);
        (j::run(l,e,f,x,h,lc)==j::run(v,e,f,y,h,rc))==
            (public_match(l,v,x,y,e,f,h,lc,rc) && seen(st::pending(x.2).1,d)==seen(y.2.1,d))
    }),decreases lc.len(),
{
    let l=real(left,addr);let v=ideal(right,addr);
    if e(h).is_some() {
        if lc.len()>0 {longer(l,x,e,f,h,lc);}
        if rc.len()>0 {longer(v,y,e,f,h,rc);}
        if lc.len()>0 && rc.len()>0 {
            let cmd=e(h).unwrap();let (z,row)=j::advance(l,f,x,h,cmd,lc[0]);let (t,other)=j::advance(v,f,y,h,cmd,rc[0]);
            let more=h.push(row);let tail=lc.skip(1);let d=demand(l,z,e,f,more,tail);
            st::read_step(x.2,None,cmd.0.1);
            if let st::Read::UpTo(n)=cmd.0.1 {fragments(st::pending(x.2),y.2,n,d);}
            let p=st::cursor_read(x.2,None,cmd.0.1).1;let q=st::mailbox_read(y.2,None,cmd.0.1).1;
            assert(row.private==app::delivered(addr,p));
            assert(other.private==app::delivered(addr,q));delivered_equal(addr,p,q);
            if row==other {
                separate(left,right,addr,z,t,e,f,more,tail,rc.skip(1));
            } else {
                assert(j::run(l,e,f,x,h,lc)[h.len() as int]==row);
                assert(j::run(v,e,f,y,h,rc)[h.len() as int]==other);
            }
        }
    }
}
// A recipient can receive the canonical text or no text. Each producer may
// choose its own encoding of the admitted input and its own cancellation.
pub proof fn availability<M,N,A,C,T,O>(weights:Seq<f32>,user:Seq<u8>,lr:Seq<u8>,rr:Seq<u8>,
    a:Seq<u8>,b:Seq<u8>,left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,addr:j::Address,
    ld:j::Address,rd:j::Address,lg:bool,rg:bool,bit:bool,m:M,n:N,
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,h:j::History<body::Row<O>>,lc:Seq<C>,rc:Seq<T>)
    requires qwen::request_for(user,lr),qwen::request_for(user,rr),
        exists|s:bool| wire::genuine(weights,lr,a,s),exists|s:bool| wire::genuine(weights,rr,b,s),
    ensures ({
        let record=if bit {Some(a)} else {None};
        let p=recipient(record,addr,ld,lg);
        let q=recipient(if bit {Some(b)} else {None},addr,rd,rg);
        let l=real(left,addr);let v=ideal(right,addr);
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(bit),(false,q));
        let d=demand(l,x,e,f,h,lc);
        (j::run(l,e,f,x,h,lc)==j::run(v,e,f,y,h,rc))==
            (public_match(l,v,x,y,e,f,h,lc,rc) && (d==0 || p.is_some()==q.is_some()))
    }),
{
    let ls=choose|s:bool|wire::genuine(weights,lr,a,s);
    let rs=choose|s:bool|wire::genuine(weights,rr,b,s);
    let record=if bit {Some(a)} else {None};
    let p=recipient(record,addr,ld,lg);
    let q=recipient(if bit {Some(b)} else {None},addr,rd,rg);
    if p.is_some() && q.is_some() {
        assert(!ls && !rs);
        qwen::implements(weights,user,lr,a,ls);
        qwen::implements(weights,user,rr,b,rs);
        assert(p==q);
    }
    let r=reader(p);
    if let Some(bytes)=p {assert(bytes.skip(0) =~= bytes);}
    assert(st::pending(r).1==p);
    separate(left,right,addr,(m,body::buffer(record),r),(n,body::counter(bit),(false,q)),e,f,h,lc,rc);
}

// None is a failed deadline wait. A returning poll supplies its signed
// result and the revents field from the single initialized pollfd.
pub open spec fn permits_text(sample:Option<(i32,u16)>)->bool {
    match sample {None=>false,Some((ret,events))=>ret>=0 && (events & 0x2038u16)==0}
}

// Infer the guest decision retrospectively from genuine private delivery.
pub proof fn delivered_sample(weights:Seq<f32>,request:Seq<u8>,record:Seq<u8>,
    sample:Option<(i32,u16)>,addr:j::Address,dest:j::Address,grant:bool)
    requires wire::genuine(weights,request,record,!permits_text(sample)),
        recipient(Some(record),addr,dest,grant).is_some(),
    ensures permits_text(sample),addr==dest,grant,
{}
pub proof fn service_poll<M,N,A,C,T,O>(weights:Seq<f32>,user:Seq<u8>,lr:Seq<u8>,rr:Seq<u8>,
    a:Seq<u8>,b:Seq<u8>,sample:Option<(i32,u16)>,left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,
    addr:j::Address,ld:j::Address,rd:j::Address,lg:bool,rg:bool,bit:bool,m:M,n:N,
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,h:j::History<body::Row<O>>,lc:Seq<C>,rc:Seq<T>)
    requires qwen::request_for(user,lr),qwen::request_for(user,rr),
        wire::genuine(weights,lr,a,!permits_text(sample)),wire::genuine(weights,rr,b,false),
    ensures ({
        let record=if bit {Some(a)} else {None};
        let p=recipient(record,addr,ld,lg);
        let q=recipient(if bit {Some(b)} else {None},addr,rd,rg);
        let l=real(left,addr);let v=ideal(right,addr);
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(bit),(false,q));
        let d=demand(l,x,e,f,h,lc);
        let mismatch=bit && d>0 && qwen::render(Some(b)).is_some()
            && ((lg && addr==ld && permits_text(sample))!=(rg && addr==rd));
        (j::run(l,e,f,x,h,lc)==j::run(v,e,f,y,h,rc))==
            (public_match(l,v,x,y,e,f,h,lc,rc) && !mismatch)
    }),
{
    availability(weights,user,lr,rr,a,b,left,right,addr,ld,rd,lg,rg,bit,m,n,e,f,h,lc,rc);
    if permits_text(sample) {
        qwen::implements(weights,user,lr,a,false);
        qwen::implements(weights,user,rr,b,false);
    } else {
        assert(qwen::render(Some(a)).is_none());
    }
}

// Compare the disclosed cutoff event and the read continuations it selects.
// The environment can adapt to an absent, negative, or positive event.
pub proof fn cutoff_reads<M,N,A,C,T,O>(out:ReadResult,dest:Seq<u8>,at:Option<nat>,cut:nat,
    reached:bool,shadow:Option<bool>,authorized:Option<Seq<u8>>,addr:j::Address,
    ld:j::Address,rd:j::Address,lg:bool,rg:bool,left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,m:M,n:N,
    start:spec_fn(Option<bool>)->j::History<body::Row<O>>,e:j::Env<body::Row<O>,st::Request>,
    f:j::Host<body::Row<O>,A>,lc:Seq<C>,rc:Seq<T>)
    ensures ({
        let pulse=if reached {Some(transport::genuine_slot(out,dest,at,cut))} else {None};
        let record=body::released(out,dest,at,cut,reached);
        let p=recipient(record,addr,ld,lg);let q=recipient(if shadow==Some(true) {authorized} else {None},addr,rd,rg);
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(shadow==Some(true)),(false,q));
        let l=real(left,addr);let v=ideal(right,addr);let h=start(pulse);
        let d=demand(l,x,e,f,h,lc);
        ((pulse,j::run(l,e,f,x,h,lc))==(shadow,j::run(v,e,f,y,start(shadow),rc)))==
            (pulse==shadow && public_match(l,v,x,y,e,f,h,lc,rc) && seen(p,d)==seen(q,d))
    }),
{
    let pulse=if reached {Some(transport::genuine_slot(out,dest,at,cut))} else {None};
    if pulse==shadow {
        let record=body::released(out,dest,at,cut,reached);
        let p=recipient(record,addr,ld,lg);
        let q=recipient(if shadow==Some(true) {authorized} else {None},addr,rd,rg);
        if let Some(bytes)=p {assert(bytes.skip(0) =~= bytes);}
        assert(st::pending(reader(p)).1==p);
        separate(left,right,addr,(m,body::buffer(record),reader(p)),(n,body::counter(shadow==Some(true)),(false,q)),
            e,f,start(pulse),lc,rc);
    }
}

// Keep the cutoff, wake, send argument, syscall times and result. The queue
// projection selects any additional observation made at this opportunity.
pub type DispatchRow<Q>=(Option<bool>,Option<nat>,Option<(bool,dispatch::Attempt)>,Q);
pub open spec fn dispatch_row<Q>(v:dispatch::View,observe:spec_fn(Queue)->Q)->DispatchRow<Q> {
    (v.0,v.1,v.2,observe(v.3))
}
proof fn after_observation<B,M,N,A,C,T,O>(prior:B,other:B,record:Option<Seq<u8>>,present:bool,
    p:Option<Seq<u8>>,q:Option<Seq<u8>>,addr:j::Address,m:M,n:N,left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,
    start:spec_fn(B)->j::History<body::Row<O>>,e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,
    lc:Seq<C>,rc:Seq<T>)
    ensures ({
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(present),(false,q));
        let l=real(left,addr);let v=ideal(right,addr);let h=start(prior);let d=demand(l,x,e,f,h,lc);
        ((prior,j::run(l,e,f,x,h,lc))==(other,j::run(v,e,f,y,start(other),rc)))==
            (prior==other && public_match(l,v,x,y,e,f,h,lc,rc) && seen(p,d)==seen(q,d))
    }),
{
    if prior==other {
        if let Some(bytes)=p {assert(bytes.skip(0) =~= bytes);}
        assert(st::pending(reader(p)).1==p);
        separate(left,right,addr,(m,body::buffer(record),reader(p)),(n,body::counter(present),(false,q)),
            e,f,start(prior),lc,rc);
    }
}
pub proof fn dispatch_reads<M,N,A,C,T,O,Q>(out:ReadResult,dest:Seq<u8>,at:Option<nat>,cut:nat,gate:nat,
    lp:dispatch::Phase,rp:dispatch::Phase,lq:Queue,rq:Queue,lo:Option<dispatch::Opportunity>,ro:Option<dispatch::Opportunity>,
    observe:spec_fn(Queue)->Q,authorized:Option<Seq<u8>>,addr:j::Address,ld:j::Address,rd:j::Address,lg:bool,rg:bool,
    left:Driver<(M,Queue),A,C,O>,right:Driver<(N,Queue),A,T,O>,m:M,n:N,
    start:spec_fn(DispatchRow<Q>)->j::History<body::Row<O>>,e:j::Env<body::Row<O>,st::Request>,
    f:j::Host<body::Row<O>,A>,lc:Seq<C>,rc:Seq<T>)
    ensures ({
        let phase=dispatch::Phase{receipt:if out is Delivered {at} else {None},
            record:if body::candidate(out,dest).is_some() {at} else {None},..lp};
        let a=dispatch::view(lq,phase,cut,gate,lo);let b=dispatch::view(rq,rp,cut,gate,ro);
        let before=dispatch_row(a,observe);let other=dispatch_row(b,observe);let h=start(before);
        let record=body::released(out,dest,at,cut,lp.reached);
        let p=recipient(record,addr,ld,lg);let q=recipient(if b.0==Some(true) {authorized} else {None},addr,rd,rg);
        let x=((m,a.3),body::buffer(record),reader(p));let y=((n,b.3),body::counter(b.0==Some(true)),(false,q));
        let l=real(left,addr);let v=ideal(right,addr);let d=demand(l,x,e,f,h,lc);
        &&& (a.0==Some(true))==record.is_some()
        &&& ((before,j::run(l,e,f,x,h,lc))==(other,j::run(v,e,f,y,start(other),rc)))==
            (before==other && public_match(l,v,x,y,e,f,h,lc,rc) && seen(p,d)==seen(q,d))
    }),
{
    let phase=dispatch::Phase{receipt:if out is Delivered {at} else {None},
        record:if body::candidate(out,dest).is_some() {at} else {None},..lp};
    let a=dispatch::view(lq,phase,cut,gate,lo);let b=dispatch::view(rq,rp,cut,gate,ro);
    let record=body::released(out,dest,at,cut,lp.reached);
    let p=recipient(record,addr,ld,lg);let q=recipient(if b.0==Some(true) {authorized} else {None},addr,rd,rg);
    after_observation(dispatch_row(a,observe),dispatch_row(b,observe),record,b.0==Some(true),p,q,addr,
        (m,a.3),(n,b.3),left,right,start,e,f,lc,rc);
}

// The mailbox owner takes its latched record after waiting for the child.
// H retains the public observations in each arm, including receiver progress.
pub proof fn owner_reads<H,M,N,A,C,T,O>(steps:Seq<owner::EpochStep>,out:ReadResult,dest:Seq<u8>,at:Option<nat>,
    cut:nat,reached:bool,lh:H,rh:H,addr:j::Address,ld:j::Address,rd:j::Address,lg:bool,handed:bool,
    m:M,n:N,left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,start:spec_fn((Option<bool>,H))->j::History<body::Row<O>>,
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,lc:Seq<C>,rc:Seq<T>)
    ensures ({
        let s=owner::epoch(steps);let slot=owner::run(s.work);
        let pulse=if reached {Some(transport::genuine_slot(out,dest,at,cut))} else {None};
        let real_cut=(pulse,lh);let other=(slot.bit,rh);let h=start(real_cut);
        let record=body::released(out,dest,at,cut,reached);
        let p=recipient(record,addr,ld,lg);let q=recipient(s.selected,addr,rd,handed);
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(slot.bit==Some(true)),(false,q));
        let l=real(left,addr);let v=ideal(right,addr);let d=demand(l,x,e,f,h,lc);
        let eligible=owner::replay_selection(s.observations).1 && s.taken;
        let expected=if eligible {Some(slot.registered.unwrap().1)} else {None};
        &&& s.selected==expected
        &&& ((real_cut,j::run(l,e,f,x,h,lc))==(other,j::run(v,e,f,y,start(other),rc)))==
            (real_cut==other && public_match(l,v,x,y,e,f,h,lc,rc)
                && seen(p,d)==seen(recipient(expected,addr,rd,handed),d))
    }),
{
    owner::selection_at_stop(steps);
    let s=owner::epoch(steps);let slot=owner::run(s.work);
    let pulse=if reached {Some(transport::genuine_slot(out,dest,at,cut))} else {None};
    let record=body::released(out,dest,at,cut,reached);
    after_observation((pulse,lh),(slot.bit,rh),record,slot.bit==Some(true),
        recipient(record,addr,ld,lg),recipient(s.selected,addr,rd,handed),addr,m,n,left,right,start,e,f,lc,rc);
}
}

use confined_boundary::stdout::{ReleaseError,Sink};

verus! {
pub proof fn rendered_length(selected:Option<Seq<u8>>)
    requires crate::answer_length::table_bound(),
    ensures qwen::render(selected).unwrap_or(Seq::empty()).len()<=256,
{
    if let Some(record)=selected {
        if let Some(bytes)=qwen::render(selected) {
            let ids=crate::queue_publication::tokens(record);
            assert(wire::decodable_reply(record));
            assert(ids.len()<=2);
            crate::answer_length::decoded(ids,1024,bytes);
        }
    }
}
pub open spec fn accepted_bytes(selected:Option<Seq<u8>>,k:nat)->Seq<u8> {
    qwen::render(selected).unwrap_or(Seq::empty()).take(k as int)
}

// The executable argument is the record actually taken by the addressed
// owner. Measure progress from this invocation's initial sink position.
pub fn write_selected<S:Sink>(record:Option<&[u8;wire::RESPONSE_BYTES]>,Ghost(steps):Ghost<Seq<owner::EpochStep>>,
    buffer:&mut [u8;1024],sink:&mut S)->(out:Option<Result<(),ReleaseError<S::Error>>>)
    requires (match record {Some(r)=>Some(r@),None=>None})==owner::epoch(steps).selected,
    ensures ({
        let selected=owner::epoch(steps).selected;
        let decoded=qwen::render(selected);
        let size=decoded.unwrap_or(Seq::empty()).len();
        let k=(final(sink).written().len()-old(sink).written().len()) as nat;
        &&& k<=size
        &&& crate::answer_length::table_bound() ==> k<=256
        &&& final(sink).written()==old(sink).written()+accepted_bytes(selected,k)
        &&& out.is_some()==decoded.is_some()
        &&& match out {
            Some(Ok(())) | Some(Err(ReleaseError::Flush(_)))=>
                k==size && final(sink).flushes()==old(sink).flushes()+1,
            Some(Err(_))=>k<size && final(sink).flushes()==old(sink).flushes(),
            None=>k==0 && final(sink).flushes()==old(sink).flushes(),
        }
    }),
{
    proof {if crate::answer_length::table_bound() {rendered_length(owner::epoch(steps).selected);}}
    match record {
        None=>None,
        Some(r)=>{
            let out=crate::dispatcher_stream::write_record(true,r,buffer,sink);
            proof {
                let decoded=qwen::render(Some(r@));
                match out {
                    Some(Ok(())) | Some(Err(ReleaseError::Flush(_)))=>{
                        assert(decoded.unwrap().take(decoded.unwrap().len() as int) =~= decoded.unwrap());
                    },
                    Some(Err(_))=>{
                        let k=choose|k:int| 0<=k<decoded.unwrap().len() &&
                            sink.written()==old(sink).written()+decoded.unwrap().take(k);
                    },
                    None=>{},
                }
            }
            out
        },
    }
}

// At a byte-stream endpoint zero accepted bytes create no private payload.
// Visible decoder status, EOF and writer return times belong in prior or
// the driver observations whenever the deployment exposes them.
pub open spec fn byte_payload(selected:Option<Seq<u8>>,k:nat)->Option<Seq<u8>> {
    if k==0 {None} else {Some(accepted_bytes(selected,k))}
}

pub proof fn returned_writer_reads<B,M,N,A,C,T,O>(prior:B,other:B,record:Option<Seq<u8>>,present:bool,
    ls:Seq<owner::EpochStep>,rs:Seq<owner::EpochStep>,lk:nat,rk:nat,addr:j::Address,m:M,n:N,
    left:Driver<M,A,C,O>,right:Driver<N,A,T,O>,start:spec_fn(B)->j::History<body::Row<O>>,
    e:j::Env<body::Row<O>,st::Request>,f:j::Host<body::Row<O>,A>,lc:Seq<C>,rc:Seq<T>)
    requires lk<=qwen::render(owner::epoch(ls).selected).unwrap_or(Seq::empty()).len(),
             rk<=qwen::render(owner::epoch(rs).selected).unwrap_or(Seq::empty()).len(),
    ensures ({
        let p=byte_payload(owner::epoch(ls).selected,lk);let q=byte_payload(owner::epoch(rs).selected,rk);
        let x=(m,body::buffer(record),reader(p));let y=(n,body::counter(present),(false,q));
        let l=real(left,addr);let v=ideal(right,addr);let h=start(prior);let d=demand(l,x,e,f,h,lc);
        ((prior,j::run(l,e,f,x,h,lc))==(other,j::run(v,e,f,y,start(other),rc)))==
            (prior==other && public_match(l,v,x,y,e,f,h,lc,rc)
                && head(accepted_bytes(owner::epoch(ls).selected,lk),d)==head(accepted_bytes(owner::epoch(rs).selected,rk),d))
    }),
{
    let a=owner::epoch(ls).selected;let b=owner::epoch(rs).selected;
    let p=byte_payload(a,lk);let q=byte_payload(b,rk);
    let x=(m,body::buffer(record),reader(p));let d=demand(real(left,addr),x,e,f,start(prior),lc);
    if lk==0 || d==0 {assert(head(accepted_bytes(a,lk),d) =~= Seq::<u8>::empty());}
    if rk==0 || d==0 {assert(head(accepted_bytes(b,rk),d) =~= Seq::<u8>::empty());}
    after_observation(prior,other,record,present,p,q,addr,m,n,left,right,start,e,f,lc,rc);
}
}

use crate::mailbox_pipe as fifo;

verus! {
// Each arm has its own first probe opportunity at or after the one atomic
// enqueue. None permits a run in which no probe sees the enqueue.
pub open spec fn published(at:Option<nat>,index:nat)->bool {
    match at {Some(i)=>i<=index,None=>false}
}

pub open spec fn evidence(reply:Option<fifo::Reply>)->bool {
    match reply {
        Some(fifo::Reply::Bytes(s))=>s.len()>0,
        Some(fifo::Reply::Count(n))=>n>0,
        Some(fifo::Reply::Poll(readable,_))=>readable,
        _=>false,
    }
}

pub open spec fn witnessed<H>(h:fifo::History<H>)->bool {
    exists|i:int| 0<=i<h.len() && evidence(#[trigger] h[i].1)
}

pub open spec fn scheduled_pipe<H>(base:fifo::Driver<H>,at:Option<nat>)->fifo::Driver<H> {
    |h:fifo::History<H>| {
        let s=base(h);
        fifo::Step{pipe:fifo::Snapshot{appended:published(at,h.len()),..s.pipe},..s}
    }
}

// fallback only supplies publication on histories without affirmative
// evidence. Its value after that point can be arbitrarily wrong.
pub open spec fn replay_pipe<H>(base:fifo::Driver<H>,fallback:spec_fn(fifo::History<H>)->bool)
    ->fifo::Driver<H> {
    |h:fifo::History<H>| {
        let s=base(h);
        fifo::Step{pipe:fifo::Snapshot{appended:witnessed(h) || fallback(h),..s.pipe},..s}
    }
}

// An ordinary probe can see the first publication only when unread bytes
// remain and the probe asks for data or metadata about those bytes.
pub open spec fn sensitive(result:fifo::Return,q:fifo::Probe,pos:nat,body:Seq<u8>)->bool {
    pos<body.len() && match result {
        fifo::Return::Ordinary(n)=>match q {fifo::Probe::Read(k)=>n>0 && k>0,_=>true},
        _=>false,
    }
}

pub open spec fn missed_publication<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,fallback:spec_fn(fifo::History<H>)->bool)
    ->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {false} else {
        let q=reader(h).unwrap();let a=scheduled_pipe(base,at);
        let r=fifo::row(a(h),pos,body,q);
        (!witnessed(h) && sensitive(base(h).result,q,pos,body) && fallback(h)!=published(at,h.len()))
            || missed_publication(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,fallback)
    }
}

pub proof fn publication_replay<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,fallback:spec_fn(fifo::History<H>)->bool)
    requires witnessed(h) ==> published(at,h.len()),pos<=body.len(),
    ensures (fifo::transcript(h,pos,body,fuel,reader,scheduled_pipe(base,at))!=
        fifo::transcript(h,pos,body,fuel,reader,replay_pipe(base,fallback)))==
            missed_publication(h,pos,body,fuel,reader,base,at,fallback),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let a=scheduled_pipe(base,at);let b=replay_pipe(base,fallback);
        let q=reader(h).unwrap();
        let r=fifo::row(a(h),pos,body,q);let other=fifo::row(b(h),pos,body,q);let next=h.push(r);
        let x=fifo::transcript(h,pos,body,fuel,reader,a);let y=fifo::transcript(h,pos,body,fuel,reader,b);
        assert(x[0]==r && y[0]==other);
        if let (fifo::Return::Ordinary(n),fifo::Probe::Read(k))=(base(h).result,q) {
            if n==0 || k==0 {
                if let Some(fifo::Reply::Bytes(v))=r.1 {assert(v =~= Seq::<u8>::empty());}
                if let Some(fifo::Reply::Bytes(v))=other.1 {assert(v =~= Seq::<u8>::empty());}
            }
        }
        assert((r!=other)==(!witnessed(h) && sensitive(base(h).result,q,pos,body) && fallback(h)!=published(at,h.len())));
        if r==other {
            if evidence(r.1) {assert(a(h).pipe.appended);}
            if witnessed(next) {
                let i=choose|i:int| 0<=i<next.len() && evidence(#[trigger] next[i].1);
                if i<h.len() {assert(h[i]==next[i]);assert(witnessed(h));}
                else {assert(next[i]==r);}
            }
            let nextpos=pos+fifo::consumed(r.1);let rest=(fuel-1) as nat;
            publication_replay(next,nextpos,body,rest,reader,base,at,fallback);
            assert(x.drop_first() =~= fifo::transcript(next,nextpos,body,rest,reader,a));
            assert(y.drop_first() =~= fifo::transcript(next,nextpos,body,rest,reader,b));
        }
    }
}
}

verus! {
// For each original arm one may substitute any recipient-history predictor.
// Keep the distance between the two replayed application views as a
// separate term, allowing different bodies, base drivers and clocks.
pub proof fn pipe_pair<H>(lb:Seq<u8>,rb:Seq<u8>,reader:fifo::Reader<H>,fuel:nat,
    left:fifo::Driver<H>,right:fifo::Driver<H>,la:Option<nat>,ra:Option<nat>,
    guess:spec_fn(fifo::History<H>)->bool,test:spec_fn(fifo::History<H>)->bool)
    ensures ({
        let h=Seq::empty();
        let l=fifo::transcript(h,0,lb,fuel,reader,scheduled_pipe(left,la));
        let r=fifo::transcript(h,0,rb,fuel,reader,scheduled_pipe(right,ra));
        let x=fifo::transcript(h,0,lb,fuel,reader,replay_pipe(left,guess));
        let y=fifo::transcript(h,0,rb,fuel,reader,replay_pipe(right,guess));
        test(l)!=test(r) ==> test(x)!=test(y) ||
            missed_publication(h,0,lb,fuel,reader,left,la,guess) ||
            missed_publication(h,0,rb,fuel,reader,right,ra,guess)
    }),
{
    let h=Seq::empty();
    publication_replay(h,0,lb,fuel,reader,left,la,guess);
    publication_replay(h,0,rb,fuel,reader,right,ra,guess);
}
}

verus! {
// The projection may return None for every metadata row. A reported event
// must belong to this addressed epoch. No timely or complete log is needed.
pub open spec fn final_miss(event:Option<owner::ReleaseObservation>)->bool {
    event==Some(owner::ReleaseObservation::Latch(false)) || event==Some(owner::ReleaseObservation::Join(false))
}

pub open spec fn excludes_write<H>(h:fifo::History<H>,event:spec_fn(H)->Option<owner::ReleaseObservation>)->bool {
    exists|i:int| 0<=i<h.len() &&
        final_miss(event(#[trigger] h[i].0))
}

pub open spec fn checked_guess<H>(event:spec_fn(H)->Option<owner::ReleaseObservation>,
    guess:spec_fn(fifo::History<H>)->bool)->spec_fn(fifo::History<H>)->bool {
    |h:fifo::History<H>| !excludes_write(h,event) && guess(h)
}

// Only check provenance where a reached probe can expose a positive
// publication. This allows missing reports and arbitrary stopped tails.
pub open spec fn owner_provenance<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,event:spec_fn(H)->Option<owner::ReleaseObservation>)
    ->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {true} else {
        let q=reader(h).unwrap();let s=scheduled_pipe(base,at)(h);
        let r=fifo::row(s,pos,body,q);
        ((!witnessed(h) && sensitive(s.result,q,pos,body) && s.pipe.appended) ==> (
            owner::epoch(s.pipe.owner).selected.is_some() &&
            forall|i:int| 0<=i<h.len() && final_miss(event(#[trigger] h[i].0)) ==>
                owner::epoch(s.pipe.owner).observations.contains(event(h[i].0).unwrap()))) &&
            owner_provenance(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,event)
    }
}

pub proof fn owner_forecast<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,event:spec_fn(H)->Option<owner::ReleaseObservation>,
    guess:spec_fn(fifo::History<H>)->bool)
    requires owner_provenance(h,pos,body,fuel,reader,base,at,event),
    ensures missed_publication(h,pos,body,fuel,reader,base,at,checked_guess(event,guess)) ==>
        missed_publication(h,pos,body,fuel,reader,base,at,guess),
        excludes_write(h,event) ==> !missed_publication(h,pos,body,fuel,reader,base,at,checked_guess(event,guess)),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let s=scheduled_pipe(base,at)(h);
        let r=fifo::row(s,pos,body,q);let next=h.push(r);
        if excludes_write(h,event) {
            let i=choose|i:int| 0<=i<h.len() &&
                final_miss(event(#[trigger] h[i].0));
            assert(next[i]==h[i]);
            assert(excludes_write(next,event));
            if !witnessed(h) && sensitive(s.result,q,pos,body) && s.pipe.appended {
                owner::negative_observations(s.pipe.owner);
                assert(owner::epoch(s.pipe.owner).observations.contains(event(h[i].0).unwrap()));
                assert(false);
            }
        }
        owner_forecast(next,pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,event,guess);
    }
}
}

verus! {
pub proof fn owner_pipe_views<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,event:spec_fn(H)->Option<owner::ReleaseObservation>,
    guess:spec_fn(fifo::History<H>)->bool)
    requires witnessed(h) ==> published(at,h.len()),pos<=body.len(),
        owner_provenance(h,pos,body,fuel,reader,base,at,event),
    ensures ({
        let actual=fifo::transcript(h,pos,body,fuel,reader,scheduled_pipe(base,at));
        let checked=fifo::transcript(h,pos,body,fuel,reader,replay_pipe(base,checked_guess(event,guess)));
        let plain=fifo::transcript(h,pos,body,fuel,reader,replay_pipe(base,guess));
        &&& checked!=actual ==> plain!=actual
        &&& excludes_write(h,event) ==> checked==actual
    }),
{
    owner_forecast(h,pos,body,fuel,reader,base,at,event,guess);
    publication_replay(h,pos,body,fuel,reader,base,at,guess);
    publication_replay(h,pos,body,fuel,reader,base,at,checked_guess(event,guess));
}
}

verus! {
// Read only metadata supplied by the current driver before constructing
// the reply. The relative upper bound includes any clock uncertainty.
pub open spec fn early_probe(upper:Option<int>)->bool {
    match upper {Some(t)=>t<0,None=>false}
}

pub open spec fn timed_guess<H>(base:fifo::Driver<H>,upper:spec_fn(H)->Option<int>,
    guess:spec_fn(fifo::History<H>)->bool)->spec_fn(fifo::History<H>)->bool {
    |h:fifo::History<H>| !early_probe(upper(base(h).metadata)) && guess(h)
}

// A reported upper bound on the probe must cover the already accepted
// owner's latch sample if its selected record was published at this probe.
pub open spec fn probe_order<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,upper:spec_fn(H)->Option<int>)
    ->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {true} else {
        let q=reader(h).unwrap();let s=scheduled_pipe(base,at)(h);
        let r=fifo::row(s,pos,body,q);
        ((!witnessed(h) && sensitive(s.result,q,pos,body) && s.pipe.appended && upper(s.metadata).is_some()) ==> ({
            let epoch=owner::epoch(s.pipe.owner);
            epoch.selected.is_some() && owner::latch_sample(epoch.work).unwrap()<=upper(s.metadata).unwrap()
        })) && probe_order(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,upper)
    }
}

// Count only reached sensitive probes without a strictly pre-cutoff bound.
pub open spec fn unruled_miss<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,upper:spec_fn(H)->Option<int>,
    guess:spec_fn(fifo::History<H>)->bool)->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {false} else {
        let q=reader(h).unwrap();let s=scheduled_pipe(base,at)(h);
        let r=fifo::row(s,pos,body,q);
        (!early_probe(upper(s.metadata)) && !witnessed(h) && sensitive(s.result,q,pos,body)
            && guess(h)!=s.pipe.appended) ||
            unruled_miss(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,upper,guess)
    }
}

pub proof fn timed_residual<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,upper:spec_fn(H)->Option<int>,
    guess:spec_fn(fifo::History<H>)->bool)
    requires probe_order(h,pos,body,fuel,reader,base,at,upper),
    ensures missed_publication(h,pos,body,fuel,reader,base,at,timed_guess(base,upper,guess))==
        unruled_miss(h,pos,body,fuel,reader,base,at,upper,guess),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let s=scheduled_pipe(base,at)(h);
        let r=fifo::row(s,pos,body,q);
        if !witnessed(h) && sensitive(s.result,q,pos,body) && s.pipe.appended && early_probe(upper(s.metadata)) {
            owner::selected_after_cutoff(s.pipe.owner);
            assert(false);
        }
        timed_residual(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,at,upper,guess);
    }
}

pub proof fn cutoff_pipe_views<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,upper:spec_fn(H)->Option<int>,
    guess:spec_fn(fifo::History<H>)->bool)
    requires witnessed(h) ==> published(at,h.len()),pos<=body.len(),
        probe_order(h,pos,body,fuel,reader,base,at,upper),
    ensures (fifo::transcript(h,pos,body,fuel,reader,scheduled_pipe(base,at))!=
        fifo::transcript(h,pos,body,fuel,reader,replay_pipe(base,timed_guess(base,upper,guess))))==
            unruled_miss(h,pos,body,fuel,reader,base,at,upper,guess),
{
    timed_residual(h,pos,body,fuel,reader,base,at,upper,guess);
    publication_replay(h,pos,body,fuel,reader,base,at,timed_guess(base,upper,guess));
}
}

verus! {
// Some(false) is terminal and empty; Some(true) is a hangup with data.
// A zero-capacity read returns Bytes(empty), never Eof in this interface.
pub open spec fn end_state(r:Option<fifo::Reply>)->Option<bool> {
    match r {
        Some(fifo::Reply::Eof)=>Some(false),
        Some(fifo::Reply::Poll(readable,true))=>Some(readable),
        _=>None,
    }
}
pub open spec fn seen_end<H>(h:fifo::History<H>,data:bool)->bool {
    exists|i:int| 0<=i<h.len() && end_state(#[trigger] h[i].1)==Some(data)
}

pub type PipeFlags<H> = spec_fn(fifo::History<H>)->(bool,bool);

// Both indices refer to the same sequence of probe opportunities. The
// write and last descriptor close can first be visible at the same probe.
pub open spec fn physical_flags<H>(at:Option<nat>,close:Option<nat>)->PipeFlags<H> {
    |h:fifo::History<H>| (published(at,h.len()),published(close,h.len()))
}
pub open spec fn end_flags<H>(guess:PipeFlags<H>)->PipeFlags<H> {
    |h:fifo::History<H>| {
        if seen_end(h,false) {(false,true)}
        else if seen_end(h,true) {(true,true)}
        else {guess(h)}
    }
}
pub open spec fn flag_driver<H>(base:fifo::Driver<H>,flags:PipeFlags<H>)->fifo::Driver<H> {
    |h:fifo::History<H>| {
        let s=base(h);let (appended,closed)=flags(h);
        fifo::Step{pipe:fifo::Snapshot{appended,closed,..s.pipe},..s}
    }
}

// Only rows before the first observed EOF or hangup can distinguish the
// two flag histories. Keep the full history through that observation.
pub open spec fn before_end_error<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,actual:PipeFlags<H>,guess:PipeFlags<H>)
    ->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() || seen_end(h,false) || seen_end(h,true) {false} else {
        let q=reader(h).unwrap();let r=fifo::row(flag_driver(base,actual)(h),pos,body,q);
        r!=fifo::row(flag_driver(base,guess)(h),pos,body,q) ||
            before_end_error(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,base,actual,guess)
    }
}

pub proof fn closed_pipe_views<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,base:fifo::Driver<H>,at:Option<nat>,close:Option<nat>,guess:PipeFlags<H>)
    requires pos<=body.len(),
        (at.is_some() && close.is_some()) ==> at.unwrap()<=close.unwrap(),
        seen_end(h,true) ==> published(close,h.len()) && published(at,h.len()),
        seen_end(h,false) ==> published(close,h.len()) && (at.is_none() || pos==body.len()),
    ensures ({
        let actual=physical_flags(at,close);
        (fifo::transcript(h,pos,body,fuel,reader,flag_driver(base,actual))!=
            fifo::transcript(h,pos,body,fuel,reader,flag_driver(base,end_flags(guess))))==
                before_end_error(h,pos,body,fuel,reader,base,actual,guess)
    }),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let actual=physical_flags(at,close);
        let a=flag_driver(base,actual);let b=flag_driver(base,end_flags(guess));
        let q=reader(h).unwrap();let r=fifo::row(a(h),pos,body,q);let t=fifo::row(b(h),pos,body,q);
        let x=fifo::transcript(h,pos,body,fuel,reader,a);let y=fifo::transcript(h,pos,body,fuel,reader,b);
        let next=h.push(r);let p=pos+fifo::consumed(r.1);let n=(fuel-1) as nat;
        assert(x[0]==r && y[0]==t);
        if seen_end(h,false) && pos==body.len() {
            if let Some(fifo::Reply::Bytes(v))=r.1 {assert(v =~= Seq::<u8>::empty());}
            if let Some(fifo::Reply::Bytes(v))=t.1 {assert(v =~= Seq::<u8>::empty());}
        }
        if seen_end(h,true) || seen_end(h,false) {assert(r==t);}
        if r==t {
            assert forall|data:bool| #[trigger] seen_end(next,data)==
                (seen_end(h,data) || end_state(r.1)==Some(data)) by {
                if seen_end(next,data) {
                    let i=choose|i:int| 0<=i<next.len() && end_state(#[trigger] next[i].1)==Some(data);
                    if i<h.len() {assert(h[i]==next[i]);} else {assert(next[i]==r);}
                }
                if seen_end(h,data) {
                    let i=choose|i:int| 0<=i<h.len() && end_state(#[trigger] h[i].1)==Some(data);
                    assert(next[i]==h[i]);
                }
                assert(next[h.len() as int]==r);
            }
            if end_state(r.1).is_some() {assert(a(h).pipe.closed);}
            closed_pipe_views(next,p,body,n,reader,base,at,close,guess);
            assert(x.drop_first() =~= fifo::transcript(next,p,body,n,reader,a));
            assert(y.drop_first() =~= fifo::transcript(next,p,body,n,reader,b));
        }
    }
}
}

verus! {
// A byte reader receives the same empty byte string for EOF and read(0).
// Recover the evidence from that wire observation and the caller's demand.
pub open spec fn raw_pipe_reply(r:Option<fifo::Reply>)->Option<fifo::Reply> {
    match r {Some(fifo::Reply::Eof)=>Some(fifo::Reply::Bytes(Seq::empty())),_=>r}
}
pub open spec fn raw_end(q:fifo::Probe,r:Option<fifo::Reply>)->Option<bool> {
    match (q,r) {
        (fifo::Probe::Read(k),Some(fifo::Reply::Bytes(data))) if k>0 && data.len()==0=>Some(false),
        (fifo::Probe::Poll,Some(fifo::Reply::Poll(data,true)))=>Some(data),
        _=>None,
    }
}
pub proof fn raw_end_evidence<H>(s:fifo::Step<H>,q:fifo::Probe,pos:nat,body:Seq<u8>)
    requires fifo::valid_step(s,pos,body,q),
    ensures ({
        let r=fifo::row(s,pos,body,q).1;
        end_state(r)==raw_end(q,raw_pipe_reply(r))
    }),
{}
}

verus! {
// Compute the metadata, reply kind, byte count, and poll bits using only
// the length. The reader still chooses actions from its actual byte history.
pub open spec fn width_row<H>(s:fifo::Step<H>,pos:nat,width:nat,q:fifo::Probe)->fifo::Row<H> {
    fifo::row(s,pos,Seq::new(width,|_:int| 0u8),q)
}

pub proof fn pipe_row_bytes<H>(s:fifo::Step<H>,pos:nat,body:Seq<u8>,q:fifo::Probe)
    requires pos<=body.len(),
    ensures ({
        let r=fifo::row(s,pos,body,q);let w=width_row(s,pos,body.len(),q);
        let k=fifo::consumed(r.1);
        &&& pos+k<=body.len()
        &&& fifo::consumed(w.1)==k
        &&& w==(r.0,match r.1 {
            Some(fifo::Reply::Bytes(data))=>Some(fifo::Reply::Bytes(Seq::new(data.len(),|_:int| 0u8))),
            _=>r.1,
        })
        &&& r.1 matches Some(fifo::Reply::Bytes(data)) ==> data==body.subrange(pos as int,(pos+k) as int)
    }),
{
    let r=fifo::row(s,pos,body,q);
    if let Some(fifo::Reply::Bytes(data))=r.1 {
        let k=data.len();
        assert(data =~= body.subrange(pos as int,(pos+k) as int));
        let w=width_row(s,pos,body.len(),q);
        assert(Seq::new(k,|_:int| 0u8).len()==k);
        assert(w.1==Some(fifo::Reply::Bytes(Seq::new(k,|_:int| 0u8)))) by {
            if let Some(fifo::Reply::Bytes(v))=w.1 {assert(v =~= Seq::new(k,|_:int| 0u8));}
        }
    }
}

pub open spec fn pipe_cursor<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,arm:fifo::Driver<H>)->nat decreases fuel
{
    if fuel==0 || reader(h).is_none() {pos} else {
        let r=fifo::row(arm(h),pos,body,reader(h).unwrap());
        pipe_cursor(h.push(r),pos+fifo::consumed(r.1),body,(fuel-1) as nat,reader,arm)
    }
}

pub open spec fn matching_width_rows<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,right_width:nat,fuel:nat,
    reader:fifo::Reader<H>,left:fifo::Driver<H>,right:fifo::Driver<H>)->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {true} else {
        let q=reader(h).unwrap();let r=fifo::row(left(h),pos,body,q);
        width_row(left(h),pos,body.len(),q)==width_row(right(h),pos,right_width,q) &&
            matching_width_rows(h.push(r),pos+fifo::consumed(r.1),body,right_width,(fuel-1) as nat,reader,left,right)
    }
}

pub open spec fn same_answer_prefix(lb:Seq<u8>,rb:Seq<u8>,end:nat)->bool {
    end<=lb.len() && end<=rb.len() && lb.take(end as int)==rb.take(end as int)
}

pub proof fn distinct_pipe_answers<H>(h:fifo::History<H>,pos:nat,lb:Seq<u8>,rb:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,left:fifo::Driver<H>,right:fifo::Driver<H>)
    requires pos<=lb.len(),pos<=rb.len(),lb.take(pos as int)==rb.take(pos as int),
    ensures ({
        let end=pipe_cursor(h,pos,lb,fuel,reader,left);
        &&& pos<=end<=lb.len()
        &&& (fifo::transcript(h,pos,lb,fuel,reader,left)==fifo::transcript(h,pos,rb,fuel,reader,right))==
            (matching_width_rows(h,pos,lb,rb.len(),fuel,reader,left,right) &&
                same_answer_prefix(lb,rb,end))
    }),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let n=(fuel-1) as nat;
        let a=fifo::row(left(h),pos,lb,q);let b=fifo::row(right(h),pos,rb,q);
        let p=pos+fifo::consumed(a.1);let next=h.push(a);
        let x=fifo::transcript(h,pos,lb,fuel,reader,left);let y=fifo::transcript(h,pos,rb,fuel,reader,right);
        assert(x[0]==a && y[0]==b);
        pipe_row_bytes(left(h),pos,lb,q);pipe_row_bytes(right(h),pos,rb,q);
        let end=pipe_cursor(next,p,lb,n,reader,left);
        if a==b {
            if let Some(fifo::Reply::Bytes(data))=a.1 {
                assert(lb.take(p as int) =~= lb.take(pos as int)+data);
                assert(rb.take(p as int) =~= rb.take(pos as int)+data);
            }
            assert(lb.take(p as int)==rb.take(p as int));
            distinct_pipe_answers(next,p,lb,rb,n,reader,left,right);
            assert(x.drop_first() =~= fifo::transcript(next,p,lb,n,reader,left));
            assert(y.drop_first() =~= fifo::transcript(next,p,rb,n,reader,right));
        } else {
            // The left reader can continue after a mismatch. Its final
            // cursor still covers the entire distinguishing read.
            distinct_pipe_answers(next,p,lb,lb,n,reader,left,left);
            if width_row(left(h),pos,lb.len(),q)==width_row(right(h),pos,rb.len(),q) &&
                same_answer_prefix(lb,rb,end) {
                if let (Some(fifo::Reply::Bytes(u)),Some(fifo::Reply::Bytes(v)))=(a.1,b.1) {
                    assert(u.len()==v.len());
                    assert(v==rb.subrange(pos as int,p as int));
                    assert(u =~= v) by {
                        assert(lb.take(end as int).subrange(pos as int,p as int) =~= u);
                        assert(rb.take(end as int).subrange(pos as int,p as int) =~= v);
                    }
                }
                assert(false);
            }
        }
    }
}
}

verus! {
pub proof fn distinct_answer_bound<H>(count:nat,lb:spec_fn(nat)->Seq<u8>,rb:spec_fn(nat)->Seq<u8>,
    fuel:spec_fn(nat)->nat,reader:spec_fn(nat)->fifo::Reader<H>,left:spec_fn(nat)->fifo::Driver<H>,
    right:spec_fn(nat)->fifo::Driver<H>,test:spec_fn(nat,fifo::History<H>)->bool)
    ensures ({
        let h=Seq::empty();
        let a=|i:nat| test(i,fifo::transcript(h,0,lb(i),fuel(i),reader(i),left(i)));
        let b=|i:nat| test(i,fifo::transcript(h,0,rb(i),fuel(i),reader(i),right(i)));
        let residual=|i:nat| {
            let end=pipe_cursor(h,0,lb(i),fuel(i),reader(i),left(i));
            !matching_width_rows(h,0,lb(i),rb(i).len(),fuel(i),reader(i),left(i),right(i)) ||
                !same_answer_prefix(lb(i),rb(i),end)
        };
        let mass=crate::release_jitter::line(0,count,residual);
        let x=crate::release_jitter::line(0,count,a);let y=crate::release_jitter::line(0,count,b);
        x<=y+mass && y<=x+mass
    }),
{
    let h=Seq::empty();
    let a=|i:nat| test(i,fifo::transcript(h,0,lb(i),fuel(i),reader(i),left(i)));
    let b=|i:nat| test(i,fifo::transcript(h,0,rb(i),fuel(i),reader(i),right(i)));
    let residual=|i:nat| {
        let end=pipe_cursor(h,0,lb(i),fuel(i),reader(i),left(i));
        !matching_width_rows(h,0,lb(i),rb(i).len(),fuel(i),reader(i),left(i),right(i)) ||
            !same_answer_prefix(lb(i),rb(i),end)
    };
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies residual(i) by {
        assert(lb(i).take(0) =~= rb(i).take(0));
        distinct_pipe_answers(h,0,lb(i),rb(i),fuel(i),reader(i),left(i),right(i));
    }
    crate::release_jitter::line_residual(0,count,a,b,residual);
}
}

use crate::{read_history_law as histories,read_ticket_mass as votes};

verus! {
#[verifier::reject_recursive_types(H)]
pub struct PipeTrial<K,H> {pub known:K,pub answer:Seq<u8>,pub arm:fifo::Driver<H>}
pub type PipeView<K,H>=(K,fifo::History<H>);
pub type Policy<K,H>=spec_fn(K)->fifo::Reader<H>;

pub open spec fn pipe_view<K,H>(trial:PipeTrial<K,H>,policy:Policy<K,H>,fuel:nat)->PipeView<K,H> {
    (trial.known,fifo::transcript(seq![],0,trial.answer,fuel,policy(trial.known),trial.arm))
}

// Drive both width comparisons from the named run. A candidate needs
// only the answer prefix consumed by this reader on that run.
pub open spec fn matches_trial<K,H>(reference:PipeTrial<K,H>,candidate:PipeTrial<K,H>,policy:Policy<K,H>,fuel:nat)->bool {
    let reader=policy(reference.known);let h=Seq::empty();
    reference.known==candidate.known &&
        matching_width_rows(h,0,reference.answer,candidate.answer.len(),fuel,reader,reference.arm,candidate.arm) &&
        same_answer_prefix(reference.answer,candidate.answer,pipe_cursor(h,0,reference.answer,fuel,reader,reference.arm))
}

pub open spec fn view_batches<K,H>(xs:Seq<histories::Batch<PipeTrial<K,H>>>,policy:Policy<K,H>,fuel:nat)
    ->Seq<histories::Batch<PipeView<K,H>>> {
    xs.map(|_,x:histories::Batch<PipeTrial<K,H>>| histories::Batch{weight:x.weight,
        run:|i:nat|pipe_view((x.run)(i),policy,fuel)})
}

pub proof fn pipe_atom<K,H>(xs:Seq<histories::Batch<PipeTrial<K,H>>>,n:nat,reference:PipeTrial<K,H>,
    policy:Policy<K,H>,fuel:nat)
    ensures histories::law(xs,n,|x:PipeTrial<K,H>|matches_trial(reference,x,policy,fuel))==
        histories::law(view_batches(xs,policy,fuel),n,|v:PipeView<K,H>|v==pipe_view(reference,policy,fuel)),
    decreases xs.len()
{
    if xs.len()>0 {
        let x=xs.last();let bs=view_batches(xs,policy,fuel);
        assert(bs.last()==bs[xs.len()-1]);assert(x==xs[xs.len()-1]);
        assert(bs.drop_last() =~= view_batches(xs.drop_last(),policy,fuel));
        let want=pipe_view(reference,policy,fuel);
        let a=histories::select(x,|c:PipeTrial<K,H>|matches_trial(reference,c,policy,fuel));
        let b=histories::select(bs.last(),|v:PipeView<K,H>|v==want);
        assert forall|i:nat| i<n implies #[trigger] a(i)==b(i) by {
            let c=(x.run)(i);
            if reference.known==c.known {
                assert(reference.answer.take(0) =~= c.answer.take(0));
                distinct_pipe_answers(seq![],0,reference.answer,c.answer,fuel,policy(reference.known),reference.arm,c.arm);
            }
        }
        votes::equal_votes(a,b,n);
        pipe_atom(xs.drop_last(),n,reference,policy,fuel);
    }
}

proof fn named_pipe_bound<V>(labels:Seq<V>,left:Seq<histories::Batch<V>>,nl:nat,
    right:Seq<histories::Batch<V>>,nr:nat,credit:spec_fn(V)->nat,test:spec_fn(V)->bool)
    requires labels.no_duplicates(),forall|i:int| 0<=i<labels.len() ==> ({
        let v=#[trigger] labels[i];
        &&& credit(v)<=histories::law(left,nl,crate::read_horizon::eq_to(v))*histories::law(right,nr,histories::all())
        &&& credit(v)<=histories::law(right,nr,crate::read_horizon::eq_to(v))*histories::law(left,nl,histories::all())
    }),
    ensures ({
        let ml=histories::law(left,nl,histories::all());let mr=histories::law(right,nr,histories::all());
        let common=histories::named(labels,credit,histories::all());
        &&& histories::law(left,nl,test)*mr+common<=ml*mr+histories::law(right,nr,test)*ml
        &&& histories::law(right,nr,test)*ml+common<=ml*mr+histories::law(left,nl,test)*mr
    }),
{histories::partial_bound(labels,left,nl,right,nr,credit,test);}

pub proof fn pipe_marginal_bound<K,H>(labels:Seq<PipeView<K,H>>,reference:spec_fn(PipeView<K,H>)->PipeTrial<K,H>,
    left:Seq<histories::Batch<PipeTrial<K,H>>>,nl:nat,right:Seq<histories::Batch<PipeTrial<K,H>>>,nr:nat,
    policy:Policy<K,H>,fuel:nat,test:spec_fn(PipeView<K,H>)->bool)
    requires labels.no_duplicates(),forall|i:int| 0<=i<labels.len() ==>
        pipe_view(reference(#[trigger] labels[i]),policy,fuel)==labels[i],
    ensures ({
        let l=view_batches(left,policy,fuel);let r=view_batches(right,policy,fuel);
        let ml=histories::law(l,nl,histories::all());let mr=histories::law(r,nr,histories::all());
        let a=|v:PipeView<K,H>| histories::law(left,nl,|x:PipeTrial<K,H>|matches_trial(reference(v),x,policy,fuel));
        let b=|v:PipeView<K,H>| histories::law(right,nr,|x:PipeTrial<K,H>|matches_trial(reference(v),x,policy,fuel));
        let common=histories::common_units(labels,a,b,ml,mr);
        &&& histories::law(l,nl,test)*mr+common<=ml*mr+histories::law(r,nr,test)*ml
        &&& histories::law(r,nr,test)*ml+common<=ml*mr+histories::law(l,nl,test)*mr
    }),
{
    let l=view_batches(left,policy,fuel);let r=view_batches(right,policy,fuel);
    let ml=histories::law(l,nl,histories::all());let mr=histories::law(r,nr,histories::all());
    let a=|v:PipeView<K,H>| histories::law(left,nl,|x:PipeTrial<K,H>|matches_trial(reference(v),x,policy,fuel));
    let b=|v:PipeView<K,H>| histories::law(right,nr,|x:PipeTrial<K,H>|matches_trial(reference(v),x,policy,fuel));
    let credit=histories::intersection(a,b,ml,mr);
    assert forall|i:int| 0<=i<labels.len() implies ({
        let v=#[trigger] labels[i];
        &&& credit(v)<=histories::law(l,nl,crate::read_horizon::eq_to(v))*mr
        &&& credit(v)<=histories::law(r,nr,crate::read_horizon::eq_to(v))*ml
    }) by {
        let v=labels[i];pipe_atom(left,nl,reference(v),policy,fuel);pipe_atom(right,nr,reference(v),policy,fuel);
        assert(crate::read_horizon::eq_to(v) =~= (|w:PipeView<K,H>|w==pipe_view(reference(v),policy,fuel)));
    }
    named_pipe_bound(labels,l,nl,r,nr,credit,test);
}
}

use crate::read_tape_law as tapes;

verus! {
// Replay on the proposed observations. Widths determine metadata and
// transfer counts. Consult private answer bytes only for the returned slice.
pub open spec fn fits_pipe_view<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,arm:fifo::Driver<H>,tail:fifo::History<H>)->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {tail.len()==0}
    else if tail.len()==0 {false}
    else {
        let r=tail.first();let k=fifo::consumed(r.1);
        let erased=match r.1 {
            Some(fifo::Reply::Bytes(v))=>Some(fifo::Reply::Bytes(Seq::new(v.len(),|_:int|0u8))),
            _=>r.1,
        };
        width_row(arm(h),pos,body.len(),reader(h).unwrap())==(r.0,erased) &&
            (r.1 matches Some(fifo::Reply::Bytes(v)) ==> pos+k<=body.len() && v==body.subrange(pos as int,(pos+k) as int)) &&
            fits_pipe_view(h.push(r),pos+k,body,(fuel-1) as nat,reader,arm,tail.drop_first())
    }
}

pub proof fn named_pipe_replay<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
    reader:fifo::Reader<H>,arm:fifo::Driver<H>,tail:fifo::History<H>)
    requires pos<=body.len(),
    ensures fits_pipe_view(h,pos,body,fuel,reader,arm,tail)==(fifo::transcript(h,pos,body,fuel,reader,arm)==tail),
    decreases fuel
{
    if fuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let s=arm(h);let r=fifo::row(s,pos,body,q);let full=fifo::transcript(h,pos,body,fuel,reader,arm);
        assert(full.len()>0 && full[0]==r);
        if tail.len()>0 {
            let want=tail.first();pipe_row_bytes(s,pos,body,q);
            if let Some(fifo::Reply::Bytes(v))=want.1 {
                let w=width_row(s,pos,body.len(),q);
                let zeros=Seq::new(v.len(),|_:int|0u8);
                assert(zeros.len()==v.len());
                if w==(want.0,Some(fifo::Reply::Bytes(zeros))) {
                    assert(fifo::consumed(r.1)==v.len());
                    if let Some(fifo::Reply::Bytes(data))=r.1 {
                        assert(data==body.subrange(pos as int,(pos+v.len()) as int));
                    }
                }
            }
            let k=fifo::consumed(want.1);
            let erased=match want.1 {
                Some(fifo::Reply::Bytes(v))=>Some(fifo::Reply::Bytes(Seq::new(v.len(),|_:int|0u8))),_=>want.1,
            };
            assert((r==want)==(width_row(s,pos,body.len(),q)==(want.0,erased) &&
                (want.1 matches Some(fifo::Reply::Bytes(v)) ==> pos+k<=body.len() && v==body.subrange(pos as int,(pos+k) as int))));
            if r==want {
                let next=h.push(r);let p=pos+fifo::consumed(r.1);let n=(fuel-1) as nat;
                named_pipe_replay(next,p,body,n,reader,arm,tail.drop_first());
                assert(full.drop_first() =~= fifo::transcript(next,p,body,n,reader,arm));
                assert(tail =~= seq![want]+tail.drop_first());
                assert((full==tail)==(full.drop_first()==tail.drop_first()));
                assert(fits_pipe_view(h,pos,body,fuel,reader,arm,tail)==fits_pipe_view(next,p,body,n,reader,arm,tail.drop_first()));
            } else {assert(full!=tail);assert(!fits_pipe_view(h,pos,body,fuel,reader,arm,tail));}
        }
    } else if tail.len()==0 {assert(tail =~= Seq::empty());}
}

pub open spec fn pipe_column<K,H>(xs:Seq<histories::Batch<PipeTrial<K,H>>>,n:nat,policy:Policy<K,H>,fuel:nat)
    ->spec_fn(PipeView<K,H>)->nat {
    |v:PipeView<K,H>|histories::law(xs,n,|c:PipeTrial<K,H>| c.known==v.0 &&
        fits_pipe_view(seq![],0,c.answer,fuel,policy(v.0),c.arm,v.1))
}

proof fn pipe_column_law<K,H>(xs:Seq<histories::Batch<PipeTrial<K,H>>>,n:nat,policy:Policy<K,H>,fuel:nat,v:PipeView<K,H>)
    ensures pipe_column(xs,n,policy,fuel)(v)==histories::law(view_batches(xs,policy,fuel),n,crate::read_horizon::eq_to(v)),
    decreases xs.len()
{
    if xs.len()>0 {
        let x=xs.last();let bs=view_batches(xs,policy,fuel);
        assert(bs.last()==bs[xs.len()-1]);assert(x==xs[xs.len()-1]);
        assert(bs.drop_last() =~= view_batches(xs.drop_last(),policy,fuel));
        let a=histories::select(x,|c:PipeTrial<K,H>|c.known==v.0 &&
            fits_pipe_view(seq![],0,c.answer,fuel,policy(v.0),c.arm,v.1));
        let b=histories::select(bs.last(),crate::read_horizon::eq_to(v));
        assert forall|i:nat| i<n implies #[trigger] a(i)==b(i) by {
            let c=(x.run)(i);
            if c.known==v.0 {named_pipe_replay(seq![],0,c.answer,fuel,policy(v.0),c.arm,v.1);}
        }
        votes::equal_votes(a,b,n);pipe_column_law(xs.drop_last(),n,policy,fuel,v);
    }
}

// xs is the real law on recorded full views, or the image of real trials
// under pipe_view. Equal views may occur repeatedly with unequal weights.
pub proof fn exact_pipe_law<K,H>(xs:tapes::Samples<PipeView<K,H>>,right:Seq<histories::Batch<PipeTrial<K,H>>>,
    n:nat,policy:Policy<K,H>,fuel:nat,test:spec_fn(PipeView<K,H>)->bool)
    ensures ({
        let labels=tapes::labels(xs);let p=tapes::column(xs);let q=pipe_column(right,n,policy,fuel);
        let bs=view_batches(right,policy,fuel);let l=tapes::event(xs,histories::all());let r=histories::law(bs,n,histories::all());
        let credit=histories::common_units(labels,p,q,l,r);let best=histories::optimal_event(labels,p,q,l,r);
        &&& tapes::event(xs,test)*r+credit<=l*r+histories::law(bs,n,test)*l
        &&& histories::law(bs,n,test)*l+credit<=l*r+tapes::event(xs,test)*r
        &&& tapes::event(xs,best)*r+credit==l*r+histories::law(bs,n,best)*l
    }),
{
    let labels=tapes::labels(xs);let p=tapes::column(xs);let q=pipe_column(right,n,policy,fuel);
    let bs=view_batches(right,policy,fuel);let l=tapes::event(xs,histories::all());let r=histories::law(bs,n,histories::all());
    assert(q =~= (|v:PipeView<K,H>|histories::law(bs,n,|w:PipeView<K,H>|w==v))) by {
        assert forall|v:PipeView<K,H>| #[trigger] q(v)==histories::law(bs,n,|w:PipeView<K,H>|w==v) by {
            pipe_column_law(right,n,policy,fuel,v);
            assert((|w:PipeView<K,H>|w==v) =~= crate::read_horizon::eq_to(v));
        }
    }
    tapes::pushforward(xs,histories::all());tapes::pushforward(xs,test);
    tapes::pushforward(xs,histories::optimal_event(labels,p,q,l,r));
    histories::exact_gap(labels,p,bs,n,test);
}
}

verus! {
pub open spec fn logged_reader<H>(actions:Seq<fifo::Probe>)->fifo::Reader<H> {
    |h:fifo::History<H>| if h.len()<actions.len() {Some(actions[h.len() as int])} else {None}
}

// Compare actions on the candidate path, including an early stop. At the
// horizon there is no next action to inspect.
pub open spec fn follows_log<H>(h:fifo::History<H>,tail:fifo::History<H>,fuel:nat,
    reader:fifo::Reader<H>,actions:Seq<fifo::Probe>)->bool decreases fuel
{
    if fuel==0 {tail.len()==0} else {
        reader(h)==logged_reader(actions)(h) && (if tail.len()==0 {reader(h).is_none()} else {
            reader(h).is_some() && follows_log(h.push(tail.first()),tail.drop_first(),(fuel-1) as nat,reader,actions)
        })
    }
}
proof fn replay_log<H>(h:fifo::History<H>,tail:fifo::History<H>,pos:nat,answer:Seq<u8>,fuel:nat,
    arm:fifo::Driver<H>,reader:fifo::Reader<H>,actions:Seq<fifo::Probe>)
    requires follows_log(h,tail,fuel,reader,actions),
    ensures fits_pipe_view(h,pos,answer,fuel,reader,arm,tail)==
        fits_pipe_view(h,pos,answer,fuel,logged_reader(actions),arm,tail),
    decreases fuel
{
    if fuel>0 && tail.len()>0 {
        let r=tail.first();
        replay_log(h.push(r),tail.drop_first(),pos+fifo::consumed(r.1),answer,(fuel-1) as nat,arm,reader,actions);
    }
}

pub open spec fn logged_column<K,H>(right:Seq<histories::Batch<PipeTrial<K,H>>>,n:nat,
    log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,fuel:nat)->spec_fn(PipeView<K,H>)->nat {
    |v:PipeView<K,H>|histories::law(right,n,|c:PipeTrial<K,H>|c.known==v.0 &&
        fits_pipe_view(seq![],0,c.answer,fuel,logged_reader(log(v)),c.arm,v.1))
}

proof fn view_total<K,H>(right:Seq<histories::Batch<PipeTrial<K,H>>>,n:nat,policy:Policy<K,H>,fuel:nat)
    ensures histories::law(view_batches(right,policy,fuel),n,histories::all())==
        histories::law(right,n,histories::all()),
    decreases right.len()
{
    if right.len()>0 {
        let bs=view_batches(right,policy,fuel);
        assert(bs.last()==bs[right.len()-1]);assert(right.last()==right[right.len()-1]);
        assert(bs.drop_last() =~= view_batches(right.drop_last(),policy,fuel));
        assert(histories::select(bs.last(),histories::all()) =~= histories::select(right.last(),histories::all()));
        view_total(right.drop_last(),n,policy,fuel);
    }
}

proof fn supported_overlap<V>(labels:Seq<V>,p:spec_fn(V)->nat,q:spec_fn(V)->nat,s:spec_fn(V)->nat,l:nat,r:nat)
    requires forall|v:V| #[trigger] labels.contains(v) ==> q(v)==s(v),
    ensures histories::common_units(labels,p,q,l,r)==histories::common_units(labels,p,s,l,r),
        histories::optimal_event(labels,p,q,l,r)==histories::optimal_event(labels,p,s,l,r),
    decreases labels.len()
{
    assert(histories::optimal_event(labels,p,q,l,r) =~= histories::optimal_event(labels,p,s,l,r));
    if labels.len()>0 {
        let pre=labels.drop_last();assert(labels.contains(labels[labels.len()-1]));assert(labels.last()==labels[labels.len()-1]);
        assert forall|v:V| #[trigger] pre.contains(v) implies labels.contains(v) by {
            let i=choose|i:int| 0<=i<pre.len() && pre[i]==v;assert(labels[i]==v);
        }
        supported_overlap(pre,p,q,s,l,r);
    }
}

pub proof fn logged_pipe_law<K,H>(xs:tapes::Samples<PipeView<K,H>>,right:Seq<histories::Batch<PipeTrial<K,H>>>,
    n:nat,log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,policy:Policy<K,H>,fuel:nat,test:spec_fn(PipeView<K,H>)->bool)
    requires forall|v:PipeView<K,H>| #[trigger] tapes::labels(xs).contains(v) ==>
        follows_log(seq![],v.1,fuel,policy(v.0),log(v)),
    ensures ({
        let labels=tapes::labels(xs);let p=tapes::column(xs);let q=logged_column(right,n,log,fuel);
        let bs=view_batches(right,policy,fuel);let l=tapes::event(xs,histories::all());let r=histories::law(right,n,histories::all());
        let credit=histories::common_units(labels,p,q,l,r);let best=histories::optimal_event(labels,p,q,l,r);
        &&& tapes::event(xs,test)*r+credit<=l*r+histories::law(bs,n,test)*l
        &&& histories::law(bs,n,test)*l+credit<=l*r+tapes::event(xs,test)*r
        &&& tapes::event(xs,best)*r+credit==l*r+histories::law(bs,n,best)*l
    }),
{
    let labels=tapes::labels(xs);let p=tapes::column(xs);let q=pipe_column(right,n,policy,fuel);
    let s=logged_column(right,n,log,fuel);
    assert forall|v:PipeView<K,H>| #[trigger] labels.contains(v) implies q(v)==s(v) by {
        let actual=|c:PipeTrial<K,H>| c.known==v.0 && fits_pipe_view(seq![],0,c.answer,fuel,policy(v.0),c.arm,v.1);
        let logged=|c:PipeTrial<K,H>| c.known==v.0 && fits_pipe_view(seq![],0,c.answer,fuel,logged_reader(log(v)),c.arm,v.1);
        assert(actual =~= logged) by {
            assert forall|c:PipeTrial<K,H>| #[trigger] actual(c)==logged(c) by {
                replay_log(seq![],v.1,0,c.answer,fuel,c.arm,policy(v.0),log(v));
            }
        }
    }
    view_total(right,n,policy,fuel);
    supported_overlap(labels,p,q,s,tapes::event(xs,histories::all()),histories::law(right,n,histories::all()));
    exact_pipe_law(xs,right,n,policy,fuel,test);
}
}

verus! {
// A visible initial context and prior rows determine the reader's choice.
// Uncovered histories can stop. The choice of representative is immaterial
// once all logs covering the same decision agree.
pub open spec fn covers<K,H>(labels:Seq<PipeView<K,H>>,known:K,h:fifo::History<H>,v:PipeView<K,H>)->bool {
    labels.contains(v) && v.0==known && h.is_prefix_of(v.1)
}
pub open spec fn completed_reader<K,H>(labels:Seq<PipeView<K,H>>,log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,
    budget:nat)->Policy<K,H> {
    |k:K| |h:fifo::History<H>| {
        if h.len()<budget && (exists|v:PipeView<K,H>| covers(labels,k,h,v)) {
            let v=choose|v:PipeView<K,H>| covers(labels,k,h,v);
            logged_reader(log(v))(h)
        } else {None}
    }
}

pub open spec fn consistent_logs<K,H>(labels:Seq<PipeView<K,H>>,log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,
    budget:nat)->bool {
    &&& forall|v:PipeView<K,H>| #[trigger] labels.contains(v) ==> log(v).len()==v.1.len() && v.1.len()<=budget
    &&& forall|v:PipeView<K,H>,w:PipeView<K,H>,h:fifo::History<H>| h.len()<budget &&
        #[trigger] covers(labels,v.0,h,v) && #[trigger] covers(labels,v.0,h,w) ==>
            logged_reader(log(v))(h)==logged_reader(log(w))(h)
}

proof fn completed_path<K,H>(labels:Seq<PipeView<K,H>>,log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,
    v:PipeView<K,H>,h:fifo::History<H>,tail:fifo::History<H>,fuel:nat,budget:nat)
    requires consistent_logs(labels,log,budget),labels.contains(v),h+tail==v.1,h.len()+fuel==budget,
    ensures follows_log(h,tail,fuel,completed_reader(labels,log,budget)(v.0),log(v)),
    decreases fuel
{
    if fuel>0 {
        assert(h.is_prefix_of(v.1));
        assert(covers(labels,v.0,h,v));
        let w=choose|w:PipeView<K,H>| covers(labels,v.0,h,w);
        assert(covers(labels,v.0,h,w));
        assert(logged_reader(log(v))(h)==logged_reader(log(w))(h));
        if tail.len()>0 {
            assert(h.push(tail.first())+tail.drop_first() =~= v.1);
            completed_path(labels,log,v,h.push(tail.first()),tail.drop_first(),(fuel-1) as nat,budget);
        }
    }
}

pub proof fn complete_pipe_logs<K,H>(labels:Seq<PipeView<K,H>>,log:spec_fn(PipeView<K,H>)->Seq<fifo::Probe>,budget:nat)
    requires consistent_logs(labels,log,budget),
    ensures forall|v:PipeView<K,H>| #[trigger] labels.contains(v) ==>
        follows_log(seq![],v.1,budget,completed_reader(labels,log,budget)(v.0),log(v)),
{
    assert forall|v:PipeView<K,H>| #[trigger] labels.contains(v) implies
        follows_log(seq![],v.1,budget,completed_reader(labels,log,budget)(v.0),log(v)) by {
        assert(Seq::empty()+v.1 =~= v.1);
        completed_path(labels,log,v,seq![],v.1,budget,budget);
    }
}
}

verus! {
// A read-ready descriptor may signal data or final closure. A later
// nonempty read rules out an empty final closure at the select cut.
pub proof fn publication_by_select(at:Option<nat>,close:Option<nat>,sample:nat,read:nat,
    select_return:nat,body:Seq<u8>,pos:nat,cap:nat,s:fifo::Snapshot,r:fifo::Snapshot)
    requires sample<=select_return<=read,
        s.appended==published(at,sample),s.closed==published(close,sample),
        r.appended==published(at,read),pos<=body.len(),
        (at.is_some() && close.is_some()) ==> at.unwrap()<=close.unwrap(),
        match fifo::probe(s,pos,body,fifo::Probe::Poll) {
            fifo::Reply::Poll(data,hup)=>data || hup,_=>false
        },
        fifo::consumed(Some(fifo::probe(r,pos,body,fifo::Probe::Read(cap))))>0,
    ensures published(at,select_return),published(at,sample),pos<body.len(),
{}
}

verus! {
// Select has returned, the sole reader has not advanced its cursor, and
// the later read has ordinary completion with the indicated effective cap.
pub proof fn selected_read_stable(at:Option<nat>,close:Option<nat>,sample:nat,read:nat,
    body:Seq<u8>,pos:nat,cap:nat,s:fifo::Snapshot,r:fifo::Snapshot)
    requires sample<=read,pos<=body.len(),
        s.appended==published(at,sample),s.closed==published(close,sample),
        r.appended==published(at,read),r.closed==published(close,read),
        (at.is_some() && close.is_some()) ==> at.unwrap()<=close.unwrap(),
        match fifo::probe(s,pos,body,fifo::Probe::Poll) {
            fifo::Reply::Poll(bytes,closed)=>bytes || closed,_=>false
        },
    ensures fifo::probe(s,pos,body,fifo::Probe::Read(cap))==fifo::probe(r,pos,body,fifo::Probe::Read(cap)),
        fifo::probe(r,pos,body,fifo::Probe::Read(cap))!=fifo::Reply::Again,
{
    if cap==0 {
        if let fifo::Reply::Bytes(x)=fifo::probe(s,pos,body,fifo::Probe::Read(cap)) {
            assert(x =~= Seq::<u8>::empty());
        }
        if let fifo::Reply::Bytes(x)=fifo::probe(r,pos,body,fifo::Probe::Read(cap)) {
            assert(x =~= Seq::<u8>::empty());
        }
    }
}
}

verus! {
// The supplied sequence is the cumulative stream written so far, which
// includes the consumed prefix. Each cut can have a different prefix.
pub open spec fn growing_reply(written:Seq<u8>,pos:nat,cap:nat,closed:bool)->fifo::Reply {
    fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed},pos,written,fifo::Probe::Read(cap))
}

pub proof fn selected_growing_read(before:Seq<u8>,after:Seq<u8>,pos:nat,cap:nat,
    was_closed:bool,is_closed:bool)
    requires pos<=before.len()<=after.len(),
        before==after.take(before.len() as int),
        was_closed ==> (is_closed && before==after),
        pos<before.len() || was_closed,
    ensures ({
        let sampled=growing_reply(before,pos,cap,was_closed);
        let returned=growing_reply(after,pos,cap,is_closed);
        &&& returned!=fifo::Reply::Again
        &&& (sampled==returned)==(before.len()==after.len() || pos+cap<=before.len())
        &&& cap<=1 ==> sampled==returned
        &&& fifo::consumed(Some(returned))>0 ==> pos<before.len()
        &&& returned==fifo::Reply::Eof ==> was_closed && pos==before.len()
    })
{
    if before.len()==after.len() {assert(before =~= after);}
    if cap==0 || pos<before.len() {
        let a=if pos+cap<before.len() {pos+cap} else {before.len()};
        let b=if pos+cap<after.len() {pos+cap} else {after.len()};
        let x=before.subrange(pos as int,a as int);
        let y=after.subrange(pos as int,b as int);
        assert(growing_reply(before,pos,cap,was_closed)==fifo::Reply::Bytes(x));
        assert(growing_reply(after,pos,cap,is_closed)==fifo::Reply::Bytes(y));
        assert(x.len()==a-pos && y.len()==b-pos);
        if a==b {assert(x =~= y);}
        assert((x==y)==(a==b));
        assert((a==b)==(before.len()==after.len() || pos+cap<=before.len()));
    } else {
        assert(was_closed && is_closed && pos==after.len());
        assert(growing_reply(after,pos,cap,is_closed)==fifo::Reply::Eof);
    }
}
}

verus! {
// A hangup in the readiness mask fixes the complete written prefix even
// if unread bytes remain. Ordinary reads can still have a transfer limit.
pub proof fn selected_final_prefix(sample:Seq<u8>,later:Seq<u8>,final_bytes:Seq<u8>,
    pos:nat,cap:nat,s:fifo::Snapshot,closed_later:bool)
    requires s.appended,pos<=sample.len(),
        s.closed ==> sample==final_bytes && closed_later,
        sample.len()<=later.len()<=final_bytes.len(),
        later==final_bytes.take(later.len() as int),
        match fifo::probe(s,pos,sample,fifo::Probe::Poll) {
            fifo::Reply::Poll(_,hung_up)=>hung_up,_=>false
        },
    ensures sample==later, later==final_bytes,closed_later,
        growing_reply(later,pos,cap,closed_later)==growing_reply(final_bytes,pos,cap,true),
        (fifo::probe(s,pos,sample,fifo::Probe::Poll)==fifo::Reply::Poll(true,true))
            ==(pos<final_bytes.len()),
{
    assert(later =~= final_bytes);
}
}

verus! {
pub struct WriterCut {pub written:Seq<u8>,pub closed:bool}
pub open spec fn writer_successor(a:WriterCut,b:WriterCut)->bool {
    &&& a.written.len()<=b.written.len()
    &&& a.written==b.written.take(a.written.len() as int)
    &&& a.closed ==> b.closed && a.written==b.written
}

pub proof fn hung_up_suffix(cuts:Seq<WriterCut>,sample:int,k:int)
    requires 0<=sample<=k<cuts.len(),cuts[sample].closed,
        forall|i:int| sample<=i<k ==> writer_successor(#[trigger] cuts[i],cuts[i+1]),
    ensures cuts[k].closed,cuts[k].written==cuts[sample].written,
    decreases k-sample
{
    if sample<k {
        hung_up_suffix(cuts,sample,k-1);
        assert(writer_successor(cuts[k-1],cuts[k]));
    }
}

pub proof fn hung_up_read(cuts:Seq<WriterCut>,sample:int,k:int,pos:nat,cap:nat)
    requires 0<=sample<=k<cuts.len(),pos<=cuts[sample].written.len(),
        forall|i:int| sample<=i<cuts.len()-1 ==> writer_successor(#[trigger] cuts[i],cuts[i+1]),
        match fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[sample].closed},
            pos,cuts[sample].written,fifo::Probe::Poll) {
            fifo::Reply::Poll(_,hup)=>hup,_=>false
        },
    ensures cuts[sample].written==cuts.last().written,
        growing_reply(cuts[k].written,pos,cap,cuts[k].closed)==growing_reply(cuts.last().written,pos,cap,true)
{
    hung_up_suffix(cuts,sample,k);
    hung_up_suffix(cuts,sample,cuts.len() as int-1);
}
}

verus! {
// Each cut below corresponds to a successful readiness return, in the
// order sampled on this run. The terminal writer cut can be unsampled.
pub open spec fn ready_mask(closed:bool,pos:nat,final_length:nat)->fifo::Reply {
    fifo::Reply::Poll(!closed || pos<final_length,closed)
}

pub open spec fn first_closed_cut(cuts:Seq<WriterCut>)->nat decreases cuts.len() {
    if cuts.len()==0 || cuts[0].closed {0}
    else {1+first_closed_cut(cuts.drop_first())}
}

pub proof fn closed_cut_index(cuts:Seq<WriterCut>,i:int)
    requires 0<=i<cuts.len(),
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
    ensures cuts[i].closed==(first_closed_cut(cuts)<=i),
    decreases cuts.len()
{
    if cuts[0].closed {hung_up_suffix(cuts,0,i);}
    else if i>0 {
        let tail=cuts.drop_first();
        assert forall|j:int| 0<=j<tail.len()-1 implies writer_successor(#[trigger] tail[j],tail[j+1]) by {
            assert(cuts[j+1]==tail[j] && cuts[j+2]==tail[j+1]);
        }
        closed_cut_index(tail,i-1);
        assert(tail[i-1]==cuts[i]);
    }
}

pub proof fn reconstruct_ready_mask(cuts:Seq<WriterCut>,i:int,pos:nat)
    requires 0<=i<cuts.len(),pos<=cuts[i].written.len(),
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
        cuts[i].closed || pos<cuts[i].written.len(),
    ensures fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
                pos,cuts[i].written,fifo::Probe::Poll)
            ==ready_mask(first_closed_cut(cuts)<=i,pos,cuts.last().written.len()),
{
    closed_cut_index(cuts,i);
    if cuts[i].closed {hung_up_suffix(cuts,i,cuts.len() as int-1);}
}
}

verus! {
// A successful wait on an open pipe has at least one unread byte.
// Between successive successful waits of this collector an ordinary
// positive read advances the cursor; a stop may occur before the last read.
pub proof fn ready_cursor_witness(cuts:Seq<WriterCut>,pos:Seq<nat>,n:nat) -> (threshold:nat)
    requires n<=cuts.len(),n==pos.len(),cuts.len()>0,
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
        forall|i:int| 0<=i<n ==> #[trigger] pos[i]<=cuts[i].written.len()<=cuts.last().written.len()
            && (cuts[i].closed || pos[i]<cuts[i].written.len()),
        forall|i:int,j:int| 0<=i<j<n ==> #[trigger] pos[i]<#[trigger] pos[j],
    ensures threshold<=cuts.last().written.len(),
        forall|i:int| 0<=i<n ==> fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
            pos[i],cuts[i].written,fifo::Probe::Poll)
            ==ready_mask(threshold<=#[trigger] pos[i],pos[i],cuts.last().written.len())
{
    let first=first_closed_cut(cuts);
    let threshold=if first<n {pos[first as int]} else {cuts.last().written.len()};
    assert forall|i:int| 0<=i<n implies fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
        pos[i],cuts[i].written,fifo::Probe::Poll)
        ==ready_mask(threshold<=#[trigger] pos[i],pos[i],cuts.last().written.len()) by {
        closed_cut_index(cuts,i);
        reconstruct_ready_mask(cuts,i,pos[i]);
        if first>=n {assert(!cuts[i].closed && pos[i]<cuts[i].written.len());}
        else if i<first {assert(pos[i]<pos[first as int]);}
        else if first<i {assert(pos[first as int]<pos[i]);}
    }
    threshold
}
}

verus! {
// There are length+1 possible hangup thresholds at a given final length.
pub open spec fn mask_offset(length:nat)->nat decreases length {
    if length==0 {0} else {mask_offset((length-1) as nat)+length}
}
pub open spec fn mask_draw(bound:nat,ticket:nat)->(nat,nat) decreases bound {
    if bound==0 || ticket>=mask_offset(bound) {(bound,(ticket-mask_offset(bound)) as nat)}
    else {mask_draw((bound-1) as nat,ticket)}
}
pub proof fn mask_rank(bound:nat,length:nat,threshold:nat)
    requires threshold<=length<=bound,
    ensures mask_offset(length)+threshold<mask_offset(bound+1),
        mask_draw(bound,mask_offset(length)+threshold)==(length,threshold),
    decreases bound
{
    if length<bound {mask_rank((bound-1) as nat,length,threshold);}
}
pub proof fn blind_ready_ticket(cuts:Seq<WriterCut>,pos:Seq<nat>,n:nat,bound:nat)->(ticket:nat)
    requires n<=cuts.len(),n==pos.len(),cuts.len()>0,cuts.last().written.len()<=bound,
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
        forall|i:int| 0<=i<n ==> #[trigger] pos[i]<=cuts[i].written.len()<=cuts.last().written.len()
            && (cuts[i].closed || pos[i]<cuts[i].written.len()),
        forall|i:int,j:int| 0<=i<j<n ==> #[trigger] pos[i]<#[trigger] pos[j],
    ensures ticket<mask_offset(bound+1),
        forall|i:int| 0<=i<n ==> fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
            pos[i],cuts[i].written,fifo::Probe::Poll)
            ==ready_mask(mask_draw(bound,ticket).1<=#[trigger] pos[i],pos[i],mask_draw(bound,ticket).0),
{
    let threshold=ready_cursor_witness(cuts,pos,n);
    let length=cuts.last().written.len();
    mask_rank(bound,length,threshold);
    mask_offset(length)+threshold
}
}

verus! {
// A stopped writer may have delivered any prefix of its rendered answer.
pub proof fn qwen_ready_ticket(selected:Option<Seq<u8>>,cuts:Seq<WriterCut>,pos:Seq<nat>,n:nat)->(ticket:nat)
    requires crate::answer_length::table_bound(),cuts.len()>0,
        cuts.last().written.len()<=qwen::render(selected).unwrap_or(Seq::empty()).len(),
        n<=cuts.len(),n==pos.len(),
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
        forall|i:int| 0<=i<n ==> #[trigger] pos[i]<=cuts[i].written.len()<=cuts.last().written.len()
            && (cuts[i].closed || pos[i]<cuts[i].written.len()),
        forall|i:int,j:int| 0<=i<j<n ==> #[trigger] pos[i]<#[trigger] pos[j],
    ensures ticket<33153,
        forall|i:int| 0<=i<n ==> fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
            pos[i],cuts[i].written,fifo::Probe::Poll)
            ==ready_mask(mask_draw(256,ticket).1<=#[trigger] pos[i],pos[i],mask_draw(256,ticket).0),
{
    rendered_length(selected);
    assert(mask_offset(257)==33153) by(compute_only);
    blind_ready_ticket(cuts,pos,n,256)
}
}

verus! {
// If failure can suppress the write entirely, reserve one additional
// ticket for no data. A flush failure after a full write uses a data ticket.
pub open spec fn whole_draw(size:nat,ticket:nat)->(nat,nat) {
    if ticket==0 {(0,0)} else {(size,(ticket-1) as nat)}
}
pub proof fn whole_ready_ticket(size:nat,cuts:Seq<WriterCut>,pos:Seq<nat>,n:nat)->(ticket:nat)
    requires n<=cuts.len(),n==pos.len(),cuts.len()>0,
        cuts.last().written.len()==0 || cuts.last().written.len()==size,
        forall|j:int| 0<=j<cuts.len()-1 ==> writer_successor(#[trigger] cuts[j],cuts[j+1]),
        forall|i:int| 0<=i<n ==> #[trigger] pos[i]<=cuts[i].written.len()<=cuts.last().written.len()
            && (cuts[i].closed || pos[i]<cuts[i].written.len()),
        forall|i:int,j:int| 0<=i<j<n ==> #[trigger] pos[i]<#[trigger] pos[j],
    ensures ticket<size+2,
        forall|i:int| 0<=i<n ==> fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[i].closed},
            pos[i],cuts[i].written,fifo::Probe::Poll)
            ==ready_mask(whole_draw(size,ticket).1<=#[trigger] pos[i],pos[i],whole_draw(size,ticket).0),
{
    let t=ready_cursor_witness(cuts,pos,n);
    if cuts.last().written.len()==0 {0} else {1+t}
}
}

verus! {
// The unread count locates the exact length of the stream written at
// that observation. A later read cursor below this length still has data.
pub proof fn counted_ready(cuts:Seq<WriterCut>,sample:int,k:int,at_count:nat,cursor:nat,queued:nat)
    requires 0<=sample<=k<cuts.len(),at_count<=cuts[sample].written.len(),
        cursor<=cuts[k].written.len(),
        fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[sample].closed},
            at_count,cuts[sample].written,fifo::Probe::Count)==fifo::Reply::Count(queued),
        forall|i:int| sample<=i<k ==> writer_successor(#[trigger] cuts[i],cuts[i+1]),
    ensures at_count+queued==cuts[sample].written.len(),
        at_count+queued<=cuts[k].written.len(),
        (cursor<at_count+queued || cuts[sample].closed) ==>
            match fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[k].closed},
                cursor,cuts[k].written,fifo::Probe::Poll) {
                fifo::Reply::Poll(data,hup)=>data || hup,_=>false
            },
    decreases k-sample
{
    if sample<k {
        counted_ready(cuts,sample,k-1,at_count,0,queued);
        assert(writer_successor(cuts[k-1],cuts[k]));
    }
    if cuts[sample].closed {hung_up_suffix(cuts,sample,k);}
}
}

verus! {
pub open spec fn writer_ready(cut:WriterCut,pos:nat)->bool {
    cut.closed || pos<cut.written.len()
}
// Number of initial cuts during a wait at which the kernel predicate is
// false; the length of the sequence if readiness is never reached.
pub open spec fn unready_cuts(cuts:Seq<WriterCut>,pos:nat)->nat decreases cuts.len() {
    if cuts.len()==0 || writer_ready(cuts[0],pos) {0}
    else {1+unready_cuts(cuts.drop_first(),pos)}
}
pub proof fn wait_after_count(cuts:Seq<WriterCut>,entry:int,at_count:nat,pos:nat,queued:nat)
    requires 0<=entry<cuts.len(),at_count<=cuts[0].written.len(),pos<=cuts[entry].written.len(),
        fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:cuts[0].closed},
            at_count,cuts[0].written,fifo::Probe::Count)==fifo::Reply::Count(queued),
        forall|i:int| 0<=i<cuts.len()-1 ==> writer_successor(#[trigger] cuts[i],cuts[i+1]),
        pos<at_count+queued || cuts[0].closed,
    ensures unready_cuts(cuts.skip(entry),pos)==0,
        forall|i:int| entry<=i<cuts.len() ==> writer_ready(#[trigger] cuts[i],pos),
{
    assert forall|i:int| entry<=i<cuts.len() implies writer_ready(#[trigger] cuts[i],pos) by {
        counted_ready(cuts,0,i,at_count,0,queued);
        if cuts[0].closed {hung_up_suffix(cuts,0,i);}
    }
    assert(cuts.skip(entry)[0]==cuts[entry]);
}
}

verus! {
// Compare the cumulative bytes ever written, even if the sole reader
// has already consumed some of them. Each arm has its own cut sequence.
pub proof fn publication_gap(left:Seq<WriterCut>,right:Seq<WriterCut>,l:int,r:int,
    left_pos:nat,left_count:nat,right_pos:nat,right_count:nat,byte:nat)
    requires 0<=l<left.len(),0<=r<right.len(),left_pos<=left[0].written.len(),
        right_pos<=right.last().written.len(),
        fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:left[0].closed},
            left_pos,left[0].written,fifo::Probe::Count)==fifo::Reply::Count(left_count),
        fifo::probe(fifo::Snapshot{owner:seq![],appended:true,closed:right.last().closed},
            right_pos,right.last().written,fifo::Probe::Count)==fifo::Reply::Count(right_count),
        right_pos+right_count<=byte<left_pos+left_count,
        forall|i:int| 0<=i<left.len()-1 ==> writer_successor(#[trigger] left[i],left[i+1]),
        forall|i:int| 0<=i<right.len()-1 ==> writer_successor(#[trigger] right[i],right[i+1]),
    ensures right[r].written.len()<=byte<left[l].written.len(),
{
    counted_ready(left,0,l,left_pos,0,left_count);
    counted_ready(right,r,right.len() as int-1,0,0,right[r].written.len());
}
}

verus! {
// The sample is taken before entering poll, with or without a count. All four ticks
// are local to one execution; the arms need no shared clock origin.
pub struct WaitStartHistory {
    pub cutoff:int,pub notification:Option<int>,pub record:Option<int>,pub pre_wait:Option<int>,
}
pub open spec fn early_wait(h:WaitStartHistory)->bool {
    match h.pre_wait {Some(t)=>t<h.cutoff,None=>false}
}
pub open spec fn after_record(h:WaitStartHistory)->bool {
    &&& h.notification.is_some() ==> h.cutoff<=h.notification.unwrap()
    &&& h.record.is_some() ==> h.notification.is_some() && h.notification.unwrap()<=h.record.unwrap()
    &&& h.pre_wait.is_some() ==> h.record.is_some() && h.record.unwrap()<=h.pre_wait.unwrap()
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn wait_start_handoff_gap(n:nat,m:nat,left:spec_fn(nat)->WaitStartHistory,right:spec_fn(nat)->WaitStartHistory,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires forall|i:nat| i<m && q(i)!=0real ==> after_record(#[trigger] right(i)),
    ensures ({
        let observed=crate::read_risk::event_mass(n,p,|i:nat|early_wait(left(i)));
        observed-crate::read_risk::event_mass(m,q,|i:nat|early_wait(right(i)))==observed
    })
{
    let f=|i:nat|if early_wait(right(i)) {q(i)} else {0real};
    assert forall|i:nat| i<m implies #[trigger] f(i)==0real by {
        if q(i)!=0real {assert(after_record(right(i)));}
    }
    crate::read_risk::zero_sum(m,f);
    let g=|i:nat|early_wait(right(i));
    assert(f =~= (|i:nat|if g(i) {q(i)} else {0real}));
    assert(crate::read_risk::event_mass(m,q,g)==crate::read_risk::sum(m,f));
}
}

verus! {
// Sample(t) means the collector actually ran its pre-wait clock operation.
// Private record delivery and decoder completion may occur anywhere.
pub enum ReaderAction { Forwarded,Sample(int),Private }
pub struct ReaderStart {pub forwarded:bool,pub sample:Option<int>}
pub open spec fn reader_step(s:ReaderStart,a:ReaderAction)->ReaderStart {
    match a {
        ReaderAction::Forwarded=>ReaderStart{forwarded:true,..s},
        ReaderAction::Sample(t) if s.forwarded && s.sample.is_none()=>ReaderStart{sample:Some(t),..s},
        _=>s,
    }
}
pub open spec fn reader_start(actions:Seq<ReaderAction>)->ReaderStart decreases actions.len() {
    if actions.len()==0 {ReaderStart{forwarded:false,sample:None}}
    else {reader_step(reader_start(actions.drop_last()),actions.last())}
}
pub open spec fn reader_schedule(actions:Seq<ReaderAction>)->Seq<ReaderAction> decreases actions.len() {
    if actions.len()==0 {seq![]} else {
        let public=reader_schedule(actions.drop_last());
        match actions.last() {ReaderAction::Private=>public,a=>public.push(a)}
    }
}
pub proof fn forwarded_reader_start(actions:Seq<ReaderAction>)
    ensures reader_start(actions)==reader_start(reader_schedule(actions)),
    decreases actions.len()
{
    if actions.len()>0 {
        let prefix=actions.drop_last();forwarded_reader_start(prefix);
        let public=reader_schedule(prefix);
        match actions.last() {
            ReaderAction::Private=>{},
            a=>{assert(public.push(a).drop_last() =~= public);assert(public.push(a).last()==a);}
        }
    }
}
pub proof fn forwarded_reader_pair(left:Seq<ReaderAction>,right:Seq<ReaderAction>,cut:int)
    requires reader_schedule(left)==reader_schedule(right),
    ensures reader_start(left).sample==reader_start(right).sample,
        (reader_start(left).sample matches Some(t) && t<cut)==
            (reader_start(right).sample matches Some(t) && t<cut),
{
    forwarded_reader_start(left);forwarded_reader_start(right);
}
}

verus! {
// A freshly allocated stdout pipe has a parent writer. During successful
// spawn the child inherits it before the parent closes its copy. No record
// is fed in this prefix. Abort, child exit and delivery end the prefix.
pub enum PipeSetup { ChildInherited, ParentReleased, Other }
pub open spec fn holders(prefix:Seq<PipeSetup>)->(bool,bool) decreases prefix.len() {
    if prefix.len()==0 {(true,false)} else {
        let (parent,child)=holders(prefix.drop_last());
        match prefix.last() {
            PipeSetup::ChildInherited=>(parent,child || parent),
            PipeSetup::ParentReleased=>(false,child),
            PipeSetup::Other=>(parent,child),
        }
    }
}
pub open spec fn setup_order(prefix:Seq<PipeSetup>)->bool decreases prefix.len() {
    prefix.len()==0 || {
        let prev=prefix.drop_last();
        setup_order(prev) && (prefix.last() is ParentReleased ==> holders(prev).1)
    }
}
pub proof fn unfilled_forward_pipe(prefix:Seq<PipeSetup>)
    requires setup_order(prefix),
    ensures ({
        let (parent,child)=holders(prefix);
        let pipe=fifo::Snapshot{owner:seq![],appended:false,closed:!parent && !child};
        &&& parent || child
        &&& fifo::probe(pipe,0,seq![],fifo::Probe::Count)==fifo::Reply::Count(0)
        &&& fifo::probe(pipe,0,seq![],fifo::Probe::Poll)==fifo::Reply::Poll(false,false)
    }),
    decreases prefix.len()
{
    if prefix.len()>0 {unfilled_forward_pipe(prefix.drop_last());}
}
}

verus! {
// The custodian holds a write-only duplicate and never writes. At an actual
// probe the pipe is closed exactly when both custodian and producer are gone.
pub open spec fn guarded_pipe(s:fifo::Snapshot, released:bool)->fifo::Snapshot {
    fifo::Snapshot{closed:s.closed && released,..s}
}
pub proof fn guarded_writer_probe(left:fifo::Snapshot,right:fifo::Snapshot,
        pos:nat,body:Seq<u8>,q:fifo::Probe,released:bool)
    requires fifo::legal(left,pos,body), fifo::legal(right,pos,body),
        left.appended==right.appended,
    ensures ({
        let a=guarded_pipe(left,released);
        let b=guarded_pipe(right,released);
        let empty=pos==body.len() || !left.appended;
        let sensitive=match q {
            fifo::Probe::Count=>false, fifo::Probe::Poll=>true,
            fifo::Probe::Read(n)=>n>0 && empty,
        };
        (fifo::probe(a,pos,body,q)!=fifo::probe(b,pos,body,q))
            == (sensitive && released && left.closed!=right.closed)
    }),
{
    fifo::exact_probe(guarded_pipe(left,released),guarded_pipe(right,released),pos,body,q);
}
}

verus! {
// Times are actual final releases, including any late producer or delayed
// custodian. None includes a writer that stays open through the stop.
pub open spec fn released_by(t:Option<int>,stop:int)->bool {
    t matches Some(x) && x<=stop
}
pub open spec fn last_release(producer:Option<int>,guard:Option<int>)->Option<int> {
    match (producer,guard) {
        (Some(p),Some(g))=>Some(if p>g {p} else {g}),
        _=>None,
    }
}
pub proof fn writer_at_stop(p:Option<int>,g:Option<int>,stop:int)
    ensures released_by(last_release(p,g),stop)==(released_by(p,stop)&&released_by(g,stop)),
{}
// After both writer closes, their independent syscall intervals and the
// reader's open/closed samples give a sharp arithmetic interval on the last
// release. Equal clock readings allow distinct instruction order at a tick.
pub proof fn staged_last_close_support(pl:int,pu:int,gl:int,gu:int,reader_lo:int,reader_hi:int,t:int)
    requires pl<=pu,gl<=gu,
    ensures ({
        let lo=if pl>=gl {pl} else {gl};
        let hi=if pu>=gu {pu} else {gu};
        (lo<=t<=hi && reader_lo<=t<=reader_hi) <==> (exists|p:int,g:int|
            pl<=p<=pu && gl<=g<=gu && reader_lo<=t<=reader_hi &&
            #[trigger] last_release(Some(p),Some(g))==Some(t))
    }),
{
    let lo=if pl>=gl {pl} else {gl};
    let hi=if pu>=gu {pu} else {gu};
    if lo<=t<=hi && reader_lo<=t<=reader_hi {
        let p=if pu<t {pu} else {t};
        let g=if gu<t {gu} else {t};
        assert(pl<=p<=pu && gl<=g<=gu && last_release(Some(p),Some(g))==Some(t));
    }
}

pub proof fn guarded_poll_window(a:fifo::Snapshot,b:fifo::Snapshot,pos:nat,body:Seq<u8>,
        lp:Option<int>,lg:Option<int>,rp:Option<int>,rg:Option<int>,stop:int)
    requires fifo::legal(a,pos,body),fifo::legal(b,pos,body),
        a.closed==released_by(lp,stop),b.closed==released_by(rp,stop),
    ensures ({
        let l=guarded_pipe(a,released_by(lg,stop));
        let r=guarded_pipe(b,released_by(rg,stop));
        let publication=pos<body.len() && a.appended!=b.appended;
        let hangup=released_by(last_release(lp,lg),stop)!=released_by(last_release(rp,rg),stop);
        (fifo::probe(l,pos,body,fifo::Probe::Poll)!=fifo::probe(r,pos,body,fifo::Probe::Poll))
            == (publication || hangup)
    }),
{
    writer_at_stop(lp,lg,stop);writer_at_stop(rp,rg,stop);
    fifo::exact_probe(guarded_pipe(a,released_by(lg,stop)),guarded_pipe(b,released_by(rg,stop)),
                      pos,body,fifo::Probe::Poll);
}
}

verus! {
// Segmented writers may have different byte prefixes and the kernel may
// sample the two pipes at different times. Count and poll need no atomic
// publication hypothesis or matching writer progress.
pub proof fn guarded_segment_observations(left:Seq<u8>,right:Seq<u8>,pos:nat,
    lp:Option<int>,lg:Option<int>,rp:Option<int>,rg:Option<int>,lt:int,rt:int)
    requires pos<=left.len(),pos<=right.len(),
    ensures ({
        let a=guarded_pipe(fifo::Snapshot{owner:seq![],appended:true,closed:released_by(lp,lt)},
            released_by(lg,lt));
        let b=guarded_pipe(fifo::Snapshot{owner:seq![],appended:true,closed:released_by(rp,rt)},
            released_by(rg,rt));
        let unequal_hangup=released_by(last_release(lp,lg),lt)!=released_by(last_release(rp,rg),rt);
        &&& (fifo::probe(a,pos,left,fifo::Probe::Count)!=fifo::probe(b,pos,right,fifo::Probe::Count))
            ==(left.len()!=right.len())
        &&& (fifo::probe(a,pos,left,fifo::Probe::Poll)!=fifo::probe(b,pos,right,fifo::Probe::Poll))
            ==((pos<left.len())!=(pos<right.len()) || unequal_hangup)
    }),
{
    writer_at_stop(lp,lg,lt);writer_at_stop(rp,rg,rt);
}
}

verus! {
// Observations bracket each effective close, even when we lack a separate
// witness of producer exit. Endpoints below are aligned to the public target.
pub proof fn bracketed_guard_hangup(l:int,r:int,lb:int,le:int,rb:int,re:int,t:int)
    requires lb<=l<=le,rb<=r<=re,
    ensures
        ((l<=t)!=(r<=t)) ==> (lb<=t || rb<=t) && (t<le || t<re),
        (le<=t && t<rb) || (re<=t && t<lb) ==> ((l<=t)!=(r<=t)),
{}
}

verus! {
// At each reached observation the stop can be correlated with both the
// execution and its close interval. No pairing of the two laws is needed.
pub struct CloseObservation {
    pub lower:Option<int>,pub actual:Option<int>,pub upper:Option<int>,pub stop:int
}
pub open spec fn release_order(a:Option<int>,b:Option<int>)->bool {
    match b {None=>true,Some(y)=>a matches Some(x) && x<=y}
}
pub open spec fn hangup_mass(n:nat,w:spec_fn(nat)->real,obs:spec_fn(nat)->CloseObservation,
    endpoint:spec_fn(CloseObservation)->Option<int>)->real {
    crate::read_risk::event_mass(n,w,|i:nat|released_by(endpoint(obs(i)),obs(i).stop))
}
pub open spec fn bracket_law(n:nat,w:spec_fn(nat)->real,obs:spec_fn(nat)->CloseObservation)->bool {
    forall|i:nat|i<n ==> 0real<=#[trigger] w(i) && release_order(obs(i).lower,obs(i).actual) && release_order(obs(i).actual,obs(i).upper)
}
pub proof fn hangup_mass_brackets(n:nat,w:spec_fn(nat)->real,obs:spec_fn(nat)->CloseObservation)
    requires bracket_law(n,w,obs),
    ensures hangup_mass(n,w,obs,|v:CloseObservation|v.upper)<=hangup_mass(n,w,obs,|v:CloseObservation|v.actual)
        <=hangup_mass(n,w,obs,|v:CloseObservation|v.lower),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        assert(bracket_law(i,w,obs));
        hangup_mass_brackets(i,w,obs);
        assert(w(i)>=0real && release_order(obs(i).lower,obs(i).actual) && release_order(obs(i).actual,obs(i).upper));
    }
}
pub proof fn marginal_hangup_test(n:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    left:spec_fn(nat)->CloseObservation,right:spec_fn(nat)->CloseObservation)
    requires bracket_law(n,p,left),bracket_law(m,q,right),
    ensures ({
        let lo=|v:CloseObservation|v.lower;let hi=|v:CloseObservation|v.upper;
        let actual=|v:CloseObservation|v.actual;
        let d=hangup_mass(n,p,left,actual)-hangup_mass(m,q,right,actual);
        hangup_mass(n,p,left,hi)-hangup_mass(m,q,right,lo)<=d
            && d<=hangup_mass(n,p,left,lo)-hangup_mass(m,q,right,hi)
    }),
{
    hangup_mass_brackets(n,p,left);hangup_mass_brackets(m,q,right);
}
}

verus! {
// Publication is the bounded recipient write, separate from private stdout.
// None includes a late producer or a stop before the syscall takes effect.
pub open spec fn stage_at(t:Option<int>,stop:int,closed:bool)->fifo::Snapshot {
    fifo::Snapshot{owner:seq![],appended:released_by(t,stop),closed}
}
pub proof fn staged_before_gate(g:int,t:Option<int>,stop:int,body:Seq<u8>,q:fifo::Probe)
    requires stop<g, t matches Some(w) ==> g<=w,
    ensures fifo::probe(stage_at(t,stop,false),0,body,q)==match q {
        fifo::Probe::Read(n) if n==0=>fifo::Reply::Bytes(seq![]),
        fifo::Probe::Read(_)=>fifo::Reply::Again,
        fifo::Probe::Count=>fifo::Reply::Count(0),
        fifo::Probe::Poll=>fifo::Reply::Poll(false,false),
    },
{}
pub proof fn staged_pair_at_stop(l:Option<int>,r:Option<int>,lt:int,rt:int,lc:bool,rc:bool,
        body:Seq<u8>,pos:nat,q:fifo::Probe)
    requires pos<=body.len(),
    ensures ({
        let a=stage_at(l,lt,lc);let b=stage_at(r,rt,rc);
        let data=pos<body.len() && released_by(l,lt)!=released_by(r,rt);
        let empty=pos==body.len() || (!released_by(l,lt) && !released_by(r,rt));
        (fifo::probe(a,pos,body,q)!=fifo::probe(b,pos,body,q))==match q {
            fifo::Probe::Count=>data,
            fifo::Probe::Poll=>data || lc!=rc,
            fifo::Probe::Read(cap)=>cap>0 && (data || (empty && lc!=rc)),
        }
    }),
{
    fifo::same_body_probe_difference(stage_at(l,lt,lc),stage_at(r,rt,rc),pos,body,q);
}
}

verus! {
// Source reads may be arbitrarily short. Only a final empty read can
// authorize a publication. Cancellation and overflow abandon that prefix.
pub enum StageInput { Bytes(Seq<u8>), Eof, Abort }
pub enum StageState { Pending(Seq<u8>), Complete(Seq<u8>), Failed }
pub open spec fn stage_input(s:StageState,a:StageInput)->StageState {
    match s {
        StageState::Pending(buf)=>match a {
            StageInput::Bytes(chunk)=>if chunk.len()>0 && buf.len()+chunk.len()<=1024 {
                StageState::Pending(buf+chunk)
            } else {StageState::Failed},
            StageInput::Eof=>StageState::Complete(buf),
            StageInput::Abort=>StageState::Failed,
        },
        other=>other,
    }
}
pub open spec fn fold_stage(s:StageState,h:Seq<StageInput>)->StageState decreases h.len() {
    if h.len()==0 {s} else {stage_input(fold_stage(s,h.drop_last()),h.last())}
}
pub open spec fn split_input(chunks:Seq<Seq<u8>>)->Seq<StageInput> {
    Seq::new(chunks.len(),|i:int|StageInput::Bytes(chunks[i]))
}
pub open spec fn joined_chunks(chunks:Seq<Seq<u8>>)->Seq<u8> decreases chunks.len() {
    if chunks.len()==0 {seq![]} else {joined_chunks(chunks.drop_last())+chunks.last()}
}
// The selected collector requests 1, then 3, then 1024 bytes. On its
// single-buffer ordinary Linux branch a positive return consumes the whole
// requested prefix or the available suffix. k counts only completed data
// reads; intervening errors, pending calls, polls and counts do not advance it.
pub open spec fn staged_cursor(length:nat,k:nat)->nat {
    if k==0 {0} else if k==1 && length>1 {1} else if k==2 && length>4 {4} else {length}
}
pub proof fn staged_read_width<H>(body:Seq<u8>,k:nat,step:fifo::Step<H>)
    requires body.len()<=1024, step.pipe.appended,
        step.result==fifo::Return::Ordinary(if k==0 {1} else if k==1 {3} else {1024}),
    ensures ({
        let cap=if k==0 {1nat} else if k==1 {3nat} else {1024nat};
        let pos=staged_cursor(body.len(),k);
        let r=fifo::row(step,pos,body,fifo::Probe::Read(cap));
        &&& r.0==step.metadata
        &&& pos<body.len() ==> k<3 && r.1==Some(fifo::Reply::Bytes(
            body.subrange(pos as int,staged_cursor(body.len(),k+1) as int)))
        &&& pos==body.len() ==> r.1==Some(if step.pipe.closed {fifo::Reply::Eof} else {fifo::Reply::Again})
    })
{}
// The collector retains each supplied buffer and slices only after EOF.
// Only bytes reported as transferred constrain a buffer's contents.
pub proof fn staged_readinto_body(body:Seq<u8>,slots:Seq<Seq<u8>>)
    requires body.len()<=1024,slots.len()==4,
        slots[0].len()==1,slots[1].len()==3,slots[2].len()==1024,slots[3].len()==1024,
        forall|k:int| 0<=k<3 ==> {
            let start=staged_cursor(body.len(),k as nat) as int;
            let end=staged_cursor(body.len(),(k+1) as nat) as int;
            (#[trigger] slots[k]).take(end-start)==body.subrange(start,end)
        },
    ensures ({
        let a=staged_cursor(body.len(),1) as int;
        let b=staged_cursor(body.len(),2) as int;
        let c=body.len() as int;
        &&& 0<=a<=1 && 0<=b-a<=3 && 0<=c-b<=1024
        &&& slots[0].take(a)+slots[1].take(b-a)+slots[2].take(c-b)+slots[3].take(0)==body
        &&& body.len()==0 ==> a==0 && b==0 && c==0
    })
{
    let a=staged_cursor(body.len(),1) as int;
    let b=staged_cursor(body.len(),2) as int;
    assert(slots[0].take(a)==body.subrange(0,a));
    assert(slots[1].take(b-a)==body.subrange(a,b));
    assert(slots[2].take(body.len() as int-b)==body.subrange(b,body.len() as int));
    assert(slots[0].take(a)+slots[1].take(b-a)+slots[2].take(body.len() as int-b)+slots[3].take(0) =~= body);
}
pub proof fn staged_complete_input(chunks:Seq<Seq<u8>>)
    requires forall|i:int|0<=i<chunks.len() ==> (#[trigger] chunks[i]).len()>0,
    ensures ({
        let bytes=joined_chunks(chunks);let h=split_input(chunks);
        let start=StageState::Pending(seq![]);
        &&& fold_stage(start,h)==if bytes.len()<=1024 {StageState::Pending(bytes)} else {StageState::Failed}
        &&& fold_stage(start,h.push(StageInput::Eof))==
            if bytes.len()<=1024 {StageState::Complete(bytes)} else {StageState::Failed}
        &&& fold_stage(start,h.push(StageInput::Abort))==StageState::Failed
    }),
    decreases chunks.len(),
{
    let start=StageState::Pending(seq![]);
    let h=split_input(chunks);
    if chunks.len()>0 {
        let tail=chunks.drop_last();
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i]).len()>0 by {assert(tail[i]==chunks[i]);}
        staged_complete_input(tail);
        assert(h.drop_last() =~= split_input(tail));
        assert(h.last()==StageInput::Bytes(chunks.last()));
    }
    assert(h.push(StageInput::Eof).drop_last() =~= h);
    assert(h.push(StageInput::Abort).drop_last() =~= h);
}
}

verus! {
// State of one recipient at an actual stopped probe: (published, closed).
// The stop can be chosen from observation history and can differ per branch.
pub type StageFlags=(bool,bool);
pub open spec fn stage_mass(n:nat,w:spec_fn(nat)->real,s:spec_fn(nat)->StageFlags,
        test:spec_fn(StageFlags)->bool)->real {
    crate::read_risk::event_mass(n,w,|i:nat|test(s(i)))
}
pub open spec fn stage_bins(total:real,published:real,closed:real,closed_empty:real,
        test:spec_fn(StageFlags)->bool)->real {
    (if test((false,false)) {total-published-closed_empty} else {0real})
    +(if test((true,false)) {published-closed+closed_empty} else {0real})
    +(if test((true,true)) {closed-closed_empty} else {0real})
    +(if test((false,true)) {closed_empty} else {0real})
}
pub proof fn stage_marginal_law(n:nat,w:spec_fn(nat)->real,s:spec_fn(nat)->StageFlags,
        test:spec_fn(StageFlags)->bool)
    ensures stage_mass(n,w,s,test)==stage_bins(crate::read_risk::sum(n,w),
        stage_mass(n,w,s,|x:StageFlags|x.0),stage_mass(n,w,s,|x:StageFlags|x.1),
        stage_mass(n,w,s,|x:StageFlags|!x.0 && x.1),test),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        stage_marginal_law(i,w,s,test);
        let x=s(i);
        if x.0 {
            if x.1 {assert(x==(true,true));} else {assert(x==(true,false));}
        } else {
            if x.1 {assert(x==(false,true));} else {assert(x==(false,false));}
        }
    }
}
pub open spec fn positive_mass(x:real)->real {if x>0real {x} else {0real}}
// For normalized arms, a,b,c are the signed differences in the
// publication, closure, and closed-without-publication probabilities.
pub open spec fn stage_distance(a:real,b:real,c:real)->real {
    positive_mass(-a-c)+positive_mass(a-b+c)+positive_mass(b-c)+positive_mass(c)
}
pub open spec fn maximizing_stage(a:real,b:real,c:real)->spec_fn(StageFlags)->bool {
    |x:StageFlags|match x {
        (false,false)=>-a-c>0real,(true,false)=>a-b+c>0real,
        (true,true)=>b-c>0real,(false,true)=>c>0real,
    }
}
pub proof fn stage_advantage(n:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
        left:spec_fn(nat)->StageFlags,right:spec_fn(nat)->StageFlags,test:spec_fn(StageFlags)->bool)
    requires crate::read_risk::sum(n,p)==1real,crate::read_risk::sum(m,q)==1real,
        forall|i:nat| i<n ==> #[trigger] p(i)>=0real,
        forall|j:nat| j<m ==> #[trigger] q(j)>=0real,
    ensures ({
        let pub_test=|x:StageFlags|x.0;let close_test=|x:StageFlags|x.1;
        let empty_test=|x:StageFlags|!x.0 && x.1;
        let a=stage_mass(n,p,left,pub_test)-stage_mass(m,q,right,pub_test);
        let b=stage_mass(n,p,left,close_test)-stage_mass(m,q,right,close_test);
        let c=stage_mass(n,p,left,empty_test)-stage_mass(m,q,right,empty_test);
        let best=maximizing_stage(a,b,c);
        let d=stage_mass(n,p,left,test)-stage_mass(m,q,right,test);
        &&& -stage_distance(a,b,c)<=d<=stage_distance(a,b,c)
        &&& stage_mass(n,p,left,best)-stage_mass(m,q,right,best)==stage_distance(a,b,c)
    }),
{
    let a=stage_mass(n,p,left,|x:StageFlags|x.0)-stage_mass(m,q,right,|x:StageFlags|x.0);
    let b=stage_mass(n,p,left,|x:StageFlags|x.1)-stage_mass(m,q,right,|x:StageFlags|x.1);
    let c=stage_mass(n,p,left,|x:StageFlags|!x.0 && x.1)-stage_mass(m,q,right,|x:StageFlags|!x.0 && x.1);
    let best=maximizing_stage(a,b,c);
    stage_marginal_law(n,p,left,test);stage_marginal_law(m,q,right,test);
    stage_marginal_law(n,p,left,best);stage_marginal_law(m,q,right,best);
}
}

verus! {
pub proof fn stage_poll_flags(s:StageFlags,pos:nat,body:Seq<u8>)
    requires pos<body.len(),
    ensures fifo::probe(fifo::Snapshot{owner:seq![],appended:s.0,closed:s.1},pos,body,fifo::Probe::Poll)
        ==fifo::Reply::Poll(s.0,s.1),
{}
pub open spec fn magnitude(x:real)->real {if x<0real {-x} else {x}}
pub open spec fn largest(x:real,y:real)->real {if x<y {y} else {x}}
pub proof fn nested_stage_distance(a:real,b:real)
    ensures stage_distance(a,b,0real)==largest(magnitude(a-b),largest(magnitude(a),magnitude(b))),
{}
}

verus! {
// Timing correlation alone can separate whole histories. Both laws use one
// uniform bit. Publication is at tick 0 or 1; closure is at tick 2 or 3.
pub open spec fn example_stage(late:bool,opposite:bool,t:int)->StageFlags {
    (t >= (if late {1int} else {0int}), t >= (if late!=opposite {3int} else {2int}))
}
pub proof fn identical_snapshot_distinct_history(t:int,test:spec_fn(StageFlags)->bool,late:bool)
    ensures ({
        let hits=|opposite:bool|
            (if test(example_stage(false,opposite,t)) {1int} else {0int})
            +(if test(example_stage(true,opposite,t)) {1int} else {0int});
        &&& hits(false)==hits(true)
        &&& example_stage(late,false,0).0==example_stage(late,false,2).1
        &&& example_stage(late,true,0).0!=example_stage(late,true,2).1
    }),
{
    if t<2 {} else {
        assert(example_stage(false,false,t)==example_stage(true,true,t));
        assert(example_stage(true,false,t)==example_stage(false,true,t));
    }
}
}

verus! {
// Each kernel/host continuation samples an actual clock, return mode
// (including pending, errors and short reads), and all external metadata.
// It can use the complete preceding history. Only ordinary probes see flags.
pub type StageCuts=(Option<int>,Option<int>);
pub type StageKernel<H>=spec_fn(fifo::History<H>)->(int,fifo::Return,H);
pub open spec fn stage_driver<H>(cuts:StageCuts,step:StageKernel<H>)->fifo::Driver<H> {
    |h:fifo::History<H>|{
        let (t,result,metadata)=step(h);
        fifo::Step{metadata,result,pipe:stage_at(cuts.0,t,released_by(cuts.1,t))}
    }
}
pub open spec fn stage_windows_avoided<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
        reader:fifo::Reader<H>,kl:StageKernel<H>,kr:StageKernel<H>,left:StageCuts,right:StageCuts)->bool
    decreases fuel,
{
    if fuel==0 || reader(h).is_none() {true} else {
        let q=reader(h).unwrap();let l=stage_driver(left,kl)(h);let r=stage_driver(right,kr)(h);
        let row=fifo::row(l,pos,body,q);
        &&& !fifo::observed_difference(l,r,pos,body,q)
        &&& stage_windows_avoided(h.push(row),pos+fifo::consumed(row.1),body,(fuel-1) as nat,
                                 reader,kl,kr,left,right)
    }
}
pub proof fn staged_stopped_history<H>(h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
        reader:fifo::Reader<H>,kl:StageKernel<H>,kr:StageKernel<H>,left:StageCuts,right:StageCuts)
    requires pos<=body.len(),
    ensures (fifo::transcript(h,pos,body,fuel,reader,stage_driver(left,kl))==
            fifo::transcript(h,pos,body,fuel,reader,stage_driver(right,kr)))
            ==stage_windows_avoided(h,pos,body,fuel,reader,kl,kr,left,right),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let l=stage_driver(left,kl);let r=stage_driver(right,kr);
        let row=fifo::row(l(h),pos,body,q);
        fifo::observed_at_cursor(l(h),r(h),pos,body,q);
        if row==fifo::row(r(h),pos,body,q) {
            assert(pos+fifo::consumed(row.1)<=body.len());
            staged_stopped_history(h.push(row),pos+fifo::consumed(row.1),body,(fuel-1) as nat,reader,kl,kr,left,right);
            let a=fifo::transcript(h,pos,body,fuel,reader,l);let b=fifo::transcript(h,pos,body,fuel,reader,r);
            assert(a.drop_first() =~= fifo::transcript(h.push(row),pos+fifo::consumed(row.1),body,(fuel-1) as nat,reader,l));
            assert(b.drop_first() =~= fifo::transcript(h.push(row),pos+fifo::consumed(row.1),body,(fuel-1) as nat,reader,r));
        } else {
            assert(fifo::transcript(h,pos,body,fuel,reader,l)[0]==row);
            assert(fifo::transcript(h,pos,body,fuel,reader,r)[0]==fifo::row(r(h),pos,body,q));
        }
    }
}
}

verus! {
// Each pair can have different internal sampling and completion times. Its
// weight must come from a coupling of the actual arms for a deployment bound.
#[verifier::reject_recursive_types(H)]
pub struct StagedPair<H> {
    pub left:StageCuts,pub right:StageCuts,pub kl:StageKernel<H>,pub kr:StageKernel<H>,
}
pub proof fn staged_history_advantage<H>(n:nat,w:spec_fn(nat)->real,pairs:spec_fn(nat)->StagedPair<H>,
        h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,
        reader:fifo::Reader<H>,test:spec_fn(fifo::History<H>)->bool)
    requires pos<=body.len(),forall|i:nat| i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let safe=|i:nat|{let s=pairs(i);stage_windows_avoided(h,pos,body,fuel,reader,s.kl,s.kr,s.left,s.right)};
        let l=|i:nat|{let s=pairs(i);test(fifo::transcript(h,pos,body,fuel,reader,stage_driver(s.left,s.kl)))};
        let r=|i:nat|{let s=pairs(i);test(fifo::transcript(h,pos,body,fuel,reader,stage_driver(s.right,s.kr)))};
        let d=crate::read_risk::event_mass(n,w,l)-crate::read_risk::event_mass(n,w,r);
        let risk=crate::read_risk::event_mass(n,w,|i:nat|!safe(i));
        -risk<=d<=risk
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;let s=pairs(i);
        staged_history_advantage(i,w,pairs,h,pos,body,fuel,reader,test);
        assert(w(i)>=0real);
        if stage_windows_avoided(h,pos,body,fuel,reader,s.kl,s.kr,s.left,s.right) {
            staged_stopped_history(h,pos,body,fuel,reader,s.kl,s.kr,s.left,s.right);
        }
    }
}
}

verus! {
// Each byte may have its own commit time within the completed write.
// A discrepancy in any byte's having been published is confined to this
// envelope even without a common linearization point for poll/count/read.
pub proof fn staged_byte_envelope(left:Seq<int>,right:Seq<int>,lb:int,le:int,rb:int,re:int,t:int)
    requires left.len()==right.len(),forall|i:int|0<=i<left.len() ==>
        lb<=#[trigger] left[i]<=le && rb<=#[trigger] right[i]<=re,
    ensures
        (exists|i:int|0<=i<left.len() && ((#[trigger] left[i]<=t)!=(#[trigger] right[i]<=t)))
            ==> (lb<=t || rb<=t) && (t<le || t<re),
        (le<=t && t<rb) || (re<=t && t<lb) ==>
            forall|i:int|0<=i<left.len() ==> ((#[trigger] left[i]<=t)!=(#[trigger] right[i]<=t)),
{}
}
