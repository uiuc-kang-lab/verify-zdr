//! The service's receipt input can be chosen independently of the client's writes.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Hash},offer};
use crate::{addressed::{self,Address},duplex as d,experiment as e,joint_view as j,selected,traffic as t};
verus! {
pub type Input=spec_fn(d::Frame,d::Frame,Seq<u8>)->Option<Seq<u8>>;

// A returned bounded reader consumes up to one header and its admitted body.
pub open spec fn consume(source:Seq<u8>)->Seq<u8> {
    if source.len()<4 { source }else{
        let n=offer::word(source,0);
        if n<=0 || n>32 {source.take(4)}else if source.len()<4+n {source}else{source.take(4+n)}
    }
}
pub proof fn returned(source:Seq<u8>,result:Result<usize,effects::Error>,buffer:Seq<u8>)
    requires effects::frame_read(result,source,buffer,32usize),buffer.len()==32,
    ensures consume(source)==source,source.len()<=36,
{
    if let Ok(n)=result {
        let b=buffer.take(n as int);
        assert(source==effects::frame(b));
        assert(b.len()==n);
        let v=n as u32;
        assert(v>>8==0 && v>>16==0 && v>>24==0 && (v as u8) as u32==v) by(bit_vector) requires v<=32;
        assert(offer::word(offer::word_bytes(v),0)==n);
        assert(source.take(4) =~= offer::word_bytes(n as u32));
        assert(offer::word(source,0)==offer::word(source.take(4),0));
    }
    assert(source.take(source.len() as int) =~= source);
}
pub open spec fn observe<D:Hash>(p:j::Policy,input:Input,q:d::Frame,r:d::Frame)->(j::Public,bool) {
    let (o,done)=j::observe::<D>(p,q,r);
    let source=input(o.request,o.response,o.written);
    let receiving=source.is_some() && r.is_some() && j::bytes(r).len()>=4;
    let received=if receiving {consume(j::bytes(source))}else{Seq::empty()};
    let confirmed=receiving && received==effects::frame(D::digest(j::bytes(r).skip(4))@);
    (j::Public{received,confirmed,..o},done)
}
// A source-qualified read includes malformed headers, short bodies and wrong digests.
pub proof fn actual_read<D:Hash>(p:j::Policy,input:Input,q:d::Frame,r:Seq<u8>,before:Seq<u8>,after:Seq<u8>,ok:bool)
    requires r.len()>=4,
        crate::returned_receipt::observation(before,after,D::digest(r.skip(4))@,ok),
        ({ let o=j::observe::<D>(p,q,Some(r)).0; input(o.request,o.response,o.written)==Some(after.skip(before.len() as int)) }),
    ensures observe::<D>(p,input,q,Some(r)).0.received==after.skip(before.len() as int),
        observe::<D>(p,input,q,Some(r)).0.confirmed==ok,
{
    let delta=after.skip(before.len() as int);
    let (result,buffer)=choose|status:Result<usize,effects::Error>,b:Seq<u8>| b.len()==32 &&
        #[trigger] effects::frame_read(status,delta,b,32) && ok==(status==Ok(32usize) && b==D::digest(r.skip(4))@);
    returned(delta,result,buffer);
}
pub proof fn compare<D:Hash>(p:j::Policy,input:Input,req:Option<selected::Send>,resp:Option<selected::Send>,
    s:e::State<()>,a:Address,v:j::Vote,ks:d::Keys,js:d::Keys)
    requires d::valid(req),d::valid(resp),
    ensures ({
        let n=j::next(p,resp);let w=vote::<D>(p,input,s,a,v);
        &&& t::dist(d::count(req,n,w,false,false,ks,js),d::count(req,n,w,true,true,ks,js))<=
          t::dist(d::real1(req,n,w,ks,js,false,false),d::ref1(req,n,w,ks,js,false,false))+
          t::dist(d::real1(req,n,w,ks,js,true,false),d::ref1(req,n,w,ks,js,true,false))+
          t::dist(d::real2(req,n,w,ks,js,true,false),d::ref2(req,n,w,ks,js,true,false))+
          t::dist(d::real2(req,n,w,ks,js,true,true),d::ref2(req,n,w,ks,js,true,true))
    })
{
    let n=j::next(p,resp);
    assert forall|f:d::Frame|d::valid(#[trigger] n(f)) by {}
    d::duplex(req,n,vote::<D>(p,input,s,a,v),ks,js);
}
pub open spec fn vote<D:Hash>(p:j::Policy,input:Input,s:e::State<()>,a:Address,v:j::Vote)->d::Vote {
    |q:d::Frame,r:d::Frame|{let (o,done)=observe::<D>(p,input,q,r);v(o,addressed::poll(s,a,done).2)}
}
}
