//! Fixed public policy for the before-handler request transfer.
use super::{Route,stop_trace};
use crate::adaptive_read as read;
use confined_boundary::effects::{Call,Io};
use vstd::prelude::*;

verus! {
pub type Bytes=Seq<u8>;
#[verifier::reject_recursive_types(T)]
pub struct Policy<T> {
    pub begin:spec_fn(T)->bool,
    pub write:spec_fn(T)->read::Rule,
    pub write_return:spec_fn(T,Bytes)->bool,
    pub flush_return:spec_fn(T,Bytes)->bool,
    pub supply:spec_fn(T,Bytes)->Bytes,
    pub read:spec_fn(T,Bytes)->read::Rule,
}
pub struct Socket {pub sent:Bytes,pub received:Bytes}
pub struct Api {pub socket:Socket,pub write:Option<bool>,pub flush:Option<bool>,pub read:Option<(nat,bool)>}
pub open spec fn count(rule:read::Rule,s:Bytes,max:nat)->nat {
    read::cut(rule,s,if s.len()<max{s.len()}else{max})
}
pub open spec fn projected<T>(p:Policy<T>,h:T,f:Bytes)->Api {
    let none=Seq::empty();
    if !(p.begin)(h) {Api{socket:Socket{sent:none,received:none},write:None,flush:None,read:None}}
    else {
        let n=count((p.write)(h),f,f.len());let sent=f.take(n as int);
        let ok=n==f.len() && (p.write_return)(h,sent);
        if !ok {Api{socket:Socket{sent,received:none},write:Some(false),flush:None,read:None}}
        else if !(p.flush_return)(h,sent){Api{socket:Socket{sent,received:none},write:Some(true),flush:Some(false),read:None}}
        else {
            let available=(p.supply)(h,sent);
            let k=count((p.read)(h,sent),available,f.len());
            Api{socket:Socket{sent,received:available.take(k as int)},write:Some(true),flush:Some(true),read:Some((f.len(),k==f.len()))}
        }
    }
}
pub open spec fn write_log<I:Io,J:Io>(s:Route<I,J>,t:Route<I,J>)->Seq<Call>{
    t.sockets().0.log().skip(s.sockets().0.log().len() as int)
}
pub open spec fn read_log<I:Io,J:Io>(s:Route<I,J>,t:Route<I,J>)->Seq<Call>{
    t.sockets().1.log().skip(s.sockets().1.log().len() as int)
}
pub open spec fn actual<I:Io,J:Io>(s:Route<I,J>,t:Route<I,J>)->Api {
    let w=write_log(s,t);let r=read_log(s,t);
    Api{socket:Socket{sent:t.sockets().0.observed().skip(s.sockets().0.observed().len() as int),
        received:t.sockets().1.received().skip(s.sockets().1.received().len() as int)},
        write:if w.len()==0{None}else{match w[0]{Call::Write(_,_,ok)=>Some(ok),_=>None}},
        flush:if w.len()<2{None}else{match w[1]{Call::Flush(ok)=>Some(ok),_=>None}},
        read:if r.len()==0{None}else{match r[0]{Call::Read(n,_,ok)=>Some((n,ok)),_=>None}}}
}
// Reinsert the original Write argument for observers that see the full API call.
pub open spec fn full_labels(frame:Bytes,a:Api)->(Seq<Call>,Seq<Call>){
    let w=match a.write {None=>Seq::empty(),Some(ok)=>seq![Call::Write(frame,a.socket.sent,ok)]};
    let w=match a.flush {None=>w,Some(ok)=>w.push(Call::Flush(ok))};
    let r=match a.read {None=>Seq::empty(),Some((n,ok))=>seq![Call::Read(n,a.socket.received,ok)]};
    (w,r)
}
// Primitive scheduling assumptions. The source trace supplies ordering,
// requested width, short-read result, and the sender's actual byte prefix.
pub open spec fn follows<T,I:Io,J:Io>(p:Policy<T>,h:T,s:Route<I,J>,t:Route<I,J>)->bool{
    let w=write_log(s,t);let r=read_log(s,t);let a=actual(s,t);let f=s.wire();
    let sent=a.socket.sent;let received=a.socket.received;
    &&& (w.len()!=0)==(p.begin)(h)
    &&& w.len()>0 ==> sent.len()==count((p.write)(h),f,f.len())
    &&& (w.len()>0 && w[0] matches Call::Write(_,_,ok)) ==> a.write==Some(sent.len()==f.len() && (p.write_return)(h,sent))
    &&& w.len()>1 ==> a.flush==Some((p.flush_return)(h,sent))
    &&& r.len()>0 ==> {
        let source=(p.supply)(h,sent);let k=count((p.read)(h,sent),source,f.len());
        &&& received==source.take(k as int)
    }
}

proof fn suffix<A>(base:Seq<A>,added:Seq<A>)
    ensures (base+added).skip(base.len() as int)==added,
{assert((base+added).skip(base.len() as int) =~= added);}

pub proof fn reached<T,I:Io,J:Io>(p:Policy<T>,h:T,s:Route<I,J>,t:Route<I,J>)
    requires stop_trace::trace(s,t),follows(p,h,s,t),
    ensures actual(s,t)==projected(p,h,s.wire()),
        (write_log(s,t),read_log(s,t))==full_labels(s.wire(),projected(p,h,s.wire())),
{
    let f=s.wire();let a=actual(s,t);let sent=a.socket.sent;let seen=a.socket.received;
    let (c,j)=s.sockets();let(d,k)=t.sockets();
    assert(f.take(f.len() as int) =~= f);
    let src=(p.supply)(h,sent);let bound=if src.len()<f.len(){src.len()}else{f.len()};
    read::bounded((p.read)(h,sent),src,bound);
    let n=count((p.read)(h,sent),src,f.len());
    assert(src.take(n as int).len()==n);
    let yes=Call::Write(f,f,true);
    match stop_trace::cause(s,t) {
        stop_trace::Cause::BeforeIo=>{
            assert(write_log(s,t) =~= Seq::<Call>::empty());assert(read_log(s,t) =~= Seq::<Call>::empty());
            assert(sent =~= Seq::<u8>::empty());assert(seen =~= Seq::<u8>::empty());
        },
        stop_trace::Cause::WriteReturnedFalse=>{
            let op=Call::Write(f,sent,false);assert(d.log()==c.log()+seq![op]);suffix(c.log(),seq![op]);
            assert(read_log(s,t) =~= Seq::<Call>::empty());assert(seen =~= Seq::<u8>::empty());
        },
        stop_trace::Cause::FlushReturnedFalse=>{
            let ops=seq![yes,Call::Flush(false)];assert(d.log() =~= c.log()+ops);suffix(c.log(),ops);
            assert(read_log(s,t) =~= Seq::<Call>::empty());assert(seen =~= Seq::<u8>::empty());
        },
        _=>{
            let ops=seq![yes,Call::Flush(true)];assert(d.log() =~= c.log()+ops);suffix(c.log(),ops);
            let op=Call::Read(f.len(),seen,seen.len()==f.len());assert(k.log()==j.log()+seq![op]);suffix(j.log(),seq![op]);
        },
    }
}
pub open spec fn pull<T>(p:Policy<T>,vote:spec_fn(T,Api)->bool)->spec_fn(T,Bytes)->bool{
    |h:T,f:Bytes|vote(h,projected(p,h,f))
}
pub proof fn comparison<T,I:Io,J:Io,U:Io,V:Io>(p:Policy<T>,h:T,left:Route<I,J>,l:Route<I,J>,
    right:Route<U,V>,r:Route<U,V>,vote:spec_fn(T,Api)->bool)
    requires stop_trace::trace(left,l),follows(p,h,left,l),stop_trace::trace(right,r),follows(p,h,right,r),
    ensures (vote(h,actual(left,l)),vote(h,actual(right,r)))==
        (pull(p,vote)(h,left.wire()),pull(p,vote)(h,right.wire())),
{reached(p,h,left,l);reached(p,h,right,r);}

pub proof fn common_public_prefix<T>(p:Policy<T>,h:T,left:Bytes,right:Bytes)
    requires left.len()==right.len(),
        left.take(projected(p,h,left).socket.sent.len() as int)==right.take(projected(p,h,left).socket.sent.len() as int),
    ensures projected(p,h,left)==projected(p,h,right),
{
    if (p.begin)(h) {
        let k=count((p.write)(h),left,left.len());
        read::bounded((p.write)(h),left,left.len());
        assert(projected(p,h,left).socket.sent.len()==k);
        read::unchanged_suffix((p.write)(h),left,right,left.len());
    }
}
pub open spec fn full_write(flush:bool)->Policy<()> {
    Policy{begin:|_:()|true,write:|_:()|(|_:Bytes|false),write_return:|_:(),_:Bytes|flush,
        flush_return:|_:(),_:Bytes|false,supply:|_:(),s:Bytes|s,read:|_:(),_:Bytes|(|_:Bytes|false)}
}
proof fn no_cut(f:Bytes,n:nat)
    ensures read::cut(|_:Bytes|false,f,n)==n,
    decreases n,
{if n>0 {no_cut(f,(n-1) as nat);}}
pub proof fn visible_ambiguity(frame:Bytes)
    ensures ({
        let w=projected(full_write(false),(),frame);let f=projected(full_write(true),(),frame);
        &&& w.socket==f.socket && w.socket.sent==frame && w.socket.received.len()==0
        &&& w.write==Some(false) && w.flush.is_none() && f.write==Some(true) && f.flush==Some(false)
    }),
{no_cut(frame,frame.len());assert(frame.take(frame.len() as int) =~= frame);}

pub proof fn unexposed_operand()
    ensures ({
        let f=seq![1u8,2];let g=seq![1u8,3];
        let p=Policy{write:|_:()|(|s:Bytes|s.len()==1),..full_write(true)};
        let a=projected(p,(),f);let b=projected(p,(),g);
        &&& a==b && a.socket.sent==seq![1u8] && a.write==Some(false)
        &&& full_labels(f,a).0!=full_labels(g,b).0
    }),
{
    let f=seq![1u8,2];let g=seq![1u8,3];let rule=|s:Bytes|s.len()==1;
    reveal_with_fuel(read::cut,3);
    assert(read::cut(rule,f,2)==1 && read::cut(rule,g,2)==1);
    assert(f.take(1) =~= seq![1u8]);assert(g.take(1) =~= seq![1u8]);
    let p=Policy{write:|_:()|(|s:Bytes|s.len()==1),..full_write(true)};
    let a=projected(p,(),f);let b=projected(p,(),g);
    assert(count((p.write)(()),f,2)==1 && count((p.write)(()),g,2)==1);
    assert(a==b && a.write==Some(false) && a.socket.sent==seq![1u8]);
    assert(f!=g);
    assert(full_labels(f,a).0[0]==Call::Write(f,seq![1u8],false));
    assert(full_labels(g,b).0[0]==Call::Write(g,seq![1u8],false));
    assert(full_labels(f,a).0[0]!=full_labels(g,b).0[0]);
}

pub fn pooled<T,I:Io,J:Io,P:confined_boundary::noise_nk::Primitives,H:confined_boundary::composition::Handler,
    D:confined_boundary::effects::Hash>(pool:&mut super::completion::Pool<I,J,P>,a:crate::addressed::Address,h:&mut H,
    Ghost(p):Ghost<Policy<T>>,Ghost(history):Ghost<T>)->(out:Option<super::completion::Run<I,J>>)
    requires old(pool).valid(),old(h).ready(),
    ensures final(pool).valid(),out.is_some()==old(pool).selected(a).is_some(),
        out matches Some(v) ==> {
            let start=old(pool).selected(a).unwrap();let end=v.stopped_route();
            &&& (v.at()==super::completion::Stage::RequestStopped && follows(p,history,start,end) ==>
                actual(start,end)==projected(p,history,start.wire()) && *final(h)==*old(h)
                && (write_log(start,end),read_log(start,end))==full_labels(start.wire(),projected(p,history,start.wire())))
        },
{
    let r=pool.run::<H,D>(a,h);
    proof {
        if r.is_some() {let v=r.unwrap();
            let s=old(pool).selected(a).unwrap();let t=v.stopped_route();
            if v.at()==super::completion::Stage::RequestStopped && follows(p,history,s,t) {reached(p,history,s,t);}
        }
    }
    r
}
}
