//! Addressed private votes and three stopped frames in the two-key packet experiment.
use vstd::prelude::*;
use confined_boundary::effects::{self,Hash};
use crate::{addressed::{self,Address},duplex as d,experiment as e,joint,read,selected,traffic as t};
verus! {
pub struct Policy {
    pub request:read::Rule,
    pub response:spec_fn(Seq<u8>)->read::Rule,
    pub writer:spec_fn(Seq<u8>,Seq<u8>)->read::Rule,
    pub receiver:spec_fn(Seq<u8>,Seq<u8>)->read::Rule,
    pub writer_ok:spec_fn(Seq<u8>,Seq<u8>,Seq<u8>)->bool,
}
pub struct Public {
    pub request:d::Frame,pub response:d::Frame,pub written:Seq<u8>,pub received:Seq<u8>,pub confirmed:bool,
}
pub type Vote=spec_fn(Public,Seq<joint::PrivateReply>)->bool;
pub open spec fn bytes(f:d::Frame)->Seq<u8> {match f {Some(b)=>b,None=>Seq::empty()}}
pub open spec fn prefix(f:Seq<u8>,r:read::Rule)->Seq<u8> {f.take(read::cut(r,f,f.len()) as int)}
pub open spec fn project(f:d::Frame,r:read::Rule)->d::Frame {
    match f {Some(b)=>Some(prefix(b,r)),None=>None}
}
pub open spec fn next(p:Policy,m:Option<selected::Send>)->d::Next {
    |f:d::Frame| if f.is_some() && project(f,p.request)==f {m}else{None}
}
pub open spec fn observe<D:Hash>(p:Policy,q:d::Frame,r:d::Frame)->(Public,bool) {
    let seen=project(q,p.request);
    let prior=bytes(seen);
    let resp=project(r,(p.response)(prior));
    let full=r.is_some() && r==resp && bytes(r).len()>=4;
    let frame=bytes(r);
    let body=if frame.len()>=4{frame.skip(4)}else{Seq::empty()};
    let receipt=effects::frame(D::digest(body)@);
    let written=if full {prefix(receipt,(p.writer)(prior,frame))}else{Seq::empty()};
    let received=if full {prefix(written,(p.receiver)(prior,frame))}else{Seq::empty()};
    let done=full && written==receipt && (p.writer_ok)(prior,frame,written);
    (Public{request:seen,response:resp,written,received,confirmed:full && received==receipt},done)
}
pub open spec fn tester<D:Hash>(p:Policy,s:e::State<()>,a:Address,v:Vote)->d::Vote {
    |q:d::Frame,r:d::Frame|{let (o,done)=observe::<D>(p,q,r);v(o,addressed::poll(s,a,done).2)}
}
// The proof applies to an enrolled original record authorized in the protected queue.
// The public rule can only receive previously observed request, response or receipt bytes.
pub proof fn outcomes<D:Hash>(p:Policy,s:e::State<()>,a:Address,q:d::Frame,r:d::Frame)
    requires s.0.awaiting_receipt.contains_key(addressed::key(a)),
    ensures ({
        let (o,done)=observe::<D>(p,q,r);let result=addressed::poll(s,a,done);
        let m=s.0.awaiting_receipt[addressed::key(a)].record;
        &&& result.0.1==s.1 && result.2==if done{seq![addressed::reply(a,m)]}else{Seq::empty()}
        &&& !done ==> result.0==s
        &&& done ==> !result.0.0.awaiting_receipt.contains_key(addressed::key(a))
        &&& result.2.len()>0 ==> o.written.len()==36 && o.written==effects::frame(D::digest(bytes(r).skip(4))@)
        &&& o.received.len()<=o.written.len() && o.written.len()<=36
        &&& (r.is_none() || o.response!=r) ==> o.written.len()==0 && !done && !o.confirmed
        &&& o.confirmed && !(p.writer_ok)(bytes(o.request),bytes(r),o.written) ==> !done
    })
{
    let seen=bytes(project(q,p.request));
    let frame=bytes(r);
    let body=if frame.len()>=4{frame.skip(4)}else{Seq::empty()};
    let receipt=effects::frame(D::digest(body)@);
    read::bounded((p.writer)(seen,frame),receipt,receipt.len());
    let written=observe::<D>(p,q,r).0.written;
    read::bounded((p.receiver)(seen,frame),written,written.len());
}
pub proof fn comparison<D:Hash>(p:Policy,req:Option<selected::Send>,resp:Option<selected::Send>,
    s:e::State<()>,a:Address,v:Vote,ks:d::Keys,js:d::Keys)
    requires d::valid(req),d::valid(resp),
    ensures ({
        let n=next(p,resp);let w=tester::<D>(p,s,a,v);
        &&& t::dist(d::count(req,n,w,false,false,ks,js),d::count(req,n,w,true,true,ks,js))<=
          t::dist(d::real1(req,n,w,ks,js,false,false),d::ref1(req,n,w,ks,js,false,false))+
          t::dist(d::real1(req,n,w,ks,js,true,false),d::ref1(req,n,w,ks,js,true,false))+
          t::dist(d::real2(req,n,w,ks,js,true,false),d::ref2(req,n,w,ks,js,true,false))+
          t::dist(d::real2(req,n,w,ks,js,true,true),d::ref2(req,n,w,ks,js,true,true))
    })
{
    let n=next(p,resp);
    assert forall|f:d::Frame|d::valid(#[trigger] n(f)) by {}
    d::duplex(req,n,tester::<D>(p,s,a,v),ks,js);
}

pub proof fn stopped_request<D:Hash>(p:Policy,m:Option<selected::Send>,k:crate::blocks::Table,b:bool,q:d::Frame)
    requires q.is_none() || project(q,p.request)!=q,
    ensures ({
        let r=d::frame(next(p,m)(q),b,k); let (view,done)=observe::<D>(p,q,r);
        &&& r.is_none() && view.response.is_none() && view.written.len()==0 && !view.confirmed && !done
    }),
{}

pub open spec fn through()->read::Rule {|_:Seq<u8>|false}
pub open spec fn stop()->read::Rule {|_:Seq<u8>|true}
proof fn straight(frame:Seq<u8>,n:nat)
    requires n<=frame.len(),
    ensures read::cut(through(),frame,n)==n,read::cut(stop(),frame,n)==0,
    decreases n,
{if n>0 {straight(frame,(n-1) as nat);}}

pub proof fn complete_example<D:Hash>(q:Seq<u8>,r:Seq<u8>,flush_ok:bool,service_reads:bool)
    requires r.len()>=4,
    ensures ({
        let p=Policy{request:through(),response:|_|through(),writer:|_,_|through(),
            receiver:|_,_|if service_reads{through()}else{stop()},writer_ok:|_,_,_|flush_ok};
        let (o,done)=observe::<D>(p,Some(q),Some(r));
        &&& o.written==effects::frame(D::digest(r.skip(4))@) && o.confirmed==service_reads && done==flush_ok
    }),
{
    let receipt=effects::frame(D::digest(r.skip(4))@);
    straight(q,q.len());straight(r,r.len());straight(receipt,receipt.len());
    assert(q.take(q.len() as int) =~= q);
    assert(r.take(r.len() as int) =~= r);
    assert(receipt.take(receipt.len() as int) =~= receipt);
}
}
