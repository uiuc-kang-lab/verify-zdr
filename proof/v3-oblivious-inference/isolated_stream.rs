//! A private recipient can read the one authorized answer over multiple game rows.
use crate::{isolated_application as app,joint as j};
use confined_boundary::finite_oracle as prob;
use vstd::prelude::*;

verus! {
pub enum Read { UpTo(nat), Close }
pub type Request=(Seq<u8>,Read);
pub struct Cursor { pub record:Seq<u8>, pub offset:nat }
pub type Reader=(bool,Option<Cursor>);
pub type Mailbox=(bool,Option<Seq<u8>>);

pub open spec fn pending(r:Reader)->Mailbox {
    (r.0,match r.1 {
        Some(c)=>Some(c.record.skip(c.offset as int)),
        None=>None,
    })
}
pub open spec fn handoff(rows:Seq<j::PrivateReply>,addr:j::Address)->Option<Seq<u8>> {
    if rows.len()==1 && rows[0].address==addr {
        match rows[0].reply {j::Reply::Record(bytes)=>Some(bytes),_=>None}
    } else {None}
}
pub open spec fn cursor_read(r:Reader,new:Option<Seq<u8>>,read:Read)->(Reader,Option<Seq<u8>>) {
    if r.0 || read==Read::Close {((true,None),None)} else {
        let cursor=match r.1 {Some(c)=>Some(c), None=>match new {Some(v)=>Some(Cursor{record:v,offset:0}),None=>None}};
        match (cursor,read) {
            (Some(c),Read::UpTo(n)) if n>0=>{
                let end=if c.offset+n>=c.record.len() {c.record.len()} else {c.offset+n};
                let rest=if end==c.record.len() {None} else {Some(Cursor{offset:end,..c})};
                ((false,rest),Some(c.record.subrange(c.offset as int,end as int)))
            },
            _=>((false,cursor),None),
        }
    }
}
pub open spec fn mailbox_read(r:Mailbox,new:Option<Seq<u8>>,read:Read)->(Mailbox,Option<Seq<u8>>) {
    if r.0 || read==Read::Close {((true,None),None)} else {
        let bytes=if r.1.is_some() {r.1} else {new};
        match (bytes,read) {
            (Some(v),Read::UpTo(n)) if n>0=>{
                let count=if n<v.len() {n} else {v.len()};
                ((false,if count==v.len() {None} else {Some(v.skip(count as int))}),Some(v.take(count as int)))
            },
            _=>((false,bytes),None),
        }
    }
}

pub proof fn read_step(r:Reader,new:Option<Seq<u8>>,read:Read)
    requires r.1 matches Some(c) ==> c.offset<=c.record.len(),
    ensures ({
        let x=cursor_read(r,new,read); let y=mailbox_read(pending(r),new,read);
        &&& pending(x.0)==y.0 && x.1==y.1
        &&& x.0.1 matches Some(c) ==> c.offset<=c.record.len()
    }),
{
    if !r.0 && read!=Read::Close {
        let c=match r.1 {Some(c)=>Some(c),None=>match new {Some(v)=>Some(Cursor{record:v,offset:0}),None=>None}};
        if let Some(c)=c {
            let v=c.record.skip(c.offset as int);
            if r.1.is_none() {assert(v =~= c.record);}
            if let Read::UpTo(n)=read {
                if n>0 {
                    let count=if n<v.len() {n} else {v.len()};
                    let end=c.offset+count;
                    assert(c.record.subrange(c.offset as int,end as int) =~= v.take(count as int));
                    assert(c.record.skip(end as int) =~= v.skip(count as int));
                }
            }
        }
    }
}

// A handoff may precede the first read. Two successful reads reconstruct
// exactly the original addressed answer, and closing between them drops the tail.
pub proof fn split_record(addr:j::Address,bytes:Seq<u8>,n:nat)
    requires 0<n<bytes.len(),
    ensures ({
        let new=handoff(app::delivered(addr,Some(bytes)),addr);
        let wait=cursor_read((false,None),new,Read::UpTo(0));
        let a=cursor_read(wait.0,None,Read::UpTo(n));
        let b=cursor_read(a.0,None,Read::UpTo(bytes.len()));
        let closed=cursor_read(a.0,None,Read::Close);
        &&& wait.1.is_none() && a.1==Some(bytes.take(n as int))
        &&& b.1==Some(bytes.skip(n as int)) && a.1.unwrap()+b.1.unwrap()==bytes
        &&& cursor_read(b.0,None,Read::UpTo(1)).1.is_none()
        &&& closed.1.is_none() && cursor_read(closed.0,None,Read::UpTo(bytes.len())).1.is_none()
    }),
{
    assert(bytes.subrange(0,n as int) =~= bytes.take(n as int));
    assert(bytes.subrange(n as int,bytes.len() as int) =~= bytes.skip(n as int));
    assert(bytes.take(n as int)+bytes.skip(n as int) =~= bytes);
}

pub open spec fn stream<S,R,C,P,A>(world:j::World<S,C,P,Seq<u8>,A>,addr:j::Address,
    read:spec_fn(R,Option<Seq<u8>>,Read)->(R,Option<Seq<u8>>))->j::World<(S,R),C,P,Request,A> {
    |s:(S,R),req:Request,a:A,c:C| {
        let x=world(s.0,req.0,a,c);
        let (r,fragment)=read(s.1,handoff(x.2,addr),req.1);
        ((x.0,r),x.1,app::delivered(addr,fragment))
    }
}

pub proof fn application<M,A,T,K,O>(drive:app::Driver<M,A,T,O>,eval:app::Eval<K>,done:app::Finish<K>,
    addr:j::Address,s:app::Real<M>,r:Reader,env:j::Env<app::View<O>,Request>,
    host:j::Host<app::View<O>,A>,h:j::History<app::View<O>>,tape:Seq<(K,T)>)
    requires s.latch==Some(true) && !s.consumed ==> s.worker.record.is_some(),
        s.consumed ==> s.worker==app::empty(),
        r.1 matches Some(c) ==> c.offset<=c.record.len(),
    ensures j::run(stream(app::real(drive,eval,done,addr),addr,|r,n,a|cursor_read(r,n,a)),env,host,(s,r),h,tape)
        ==j::run(stream(app::simulator(drive,eval,done,addr),addr,|r,n,a|mailbox_read(r,n,a)),
            env,host,(app::corresponding(s),pending(r)),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let a=host(j::host_history(h),cmd.1);
        let x=app::real(drive,eval,done,addr)(s,cmd.0.0,a,tape[0]);
        app::corresponding_step(drive,eval,done,addr,s,cmd.0.0,a,tape[0]);
        let new=handoff(x.2,addr);
        read_step(r,new,cmd.0.1);
        let next=cursor_read(r,new,cmd.0.1).0;
        let w=stream(app::real(drive,eval,done,addr),addr,|r,n,a|cursor_read(r,n,a));
        application(drive,eval,done,addr,x.0,next,env,host,h.push(j::advance(w,host,(s,r),h,cmd,tape[0]).1),tape.skip(1));
    }
}
// Each weighted trial fixes the adaptive parties' coins, initial public
// machine, and finite platform tape. The simulator is fixed outside the law.
pub type Epoch<M,A,T,K,O> = j::Trial<M,(K,T),app::View<O>,Request,A>;

pub open spec fn accepts<M,A,T,K,O>(drive:app::Driver<M,A,T,O>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address,e:Epoch<M,A,T,K,O>,ideal:bool)->nat {
    let s=app::Real{machine:e.state,worker:app::empty(),latch:None,consumed:false};
    let trace=if ideal {
        j::run(stream(app::simulator(drive,eval,done,addr),addr,|r,n,a|mailbox_read(r,n,a)),
            e.env,e.host,(app::corresponding(s),(false,None)),seq![],e.tape)
    } else {
        j::run(stream(app::real(drive,eval,done,addr),addr,|r,n,a|cursor_read(r,n,a)),
            e.env,e.host,(s,(false,None)),seq![],e.tape)
    };
    if (e.test)(trace) {1} else {0}
}

pub proof fn zero_advantage<M,A,T,K,O>(drive:app::Driver<M,A,T,O>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address,law:prob::Law<Epoch<M,A,T,K,O>>)
    requires prob::weight(law)>0,
    ensures ({
        let genuine=prob::expectation(law,|e| accepts(drive,eval,done,addr,e,false));
        let ideal=prob::expectation(law,|e| accepts(drive,eval,done,addr,e,true));
        let mass=prob::weight(law) as real;
        &&& genuine==ideal
        &&& (genuine as real)/mass - (ideal as real)/mass == 0real
    }),
{
    let left=|e:Epoch<M,A,T,K,O>| accepts(drive,eval,done,addr,e,false);
    let right=|e:Epoch<M,A,T,K,O>| accepts(drive,eval,done,addr,e,true);
    assert forall|e:Epoch<M,A,T,K,O>| #[trigger] left(e)==right(e) by {
        let s=app::Real{machine:e.state,worker:app::empty(),latch:None,consumed:false};
        application(drive,eval,done,addr,s,(false,None),e.env,e.host,seq![],e.tape);
    }
    prob::agree(law,left,right);
}

}
