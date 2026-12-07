//! Use the real issuer call and identify its newly reached public wire return.
use vstd::prelude::*;
use confined_boundary::{effects,offer};
use issued_inputs::Adapter;
use issued_outputs::{self as out,issued_public,AnswerView,RawPort,ProtectedSink,Replies};
use query_driver::{Call,Input};
use wire_origin::{Answer,Payload,Relay};
use crate::{offer_buffer as buf,preimage,provider::Held,server,read,stopped};
verus! {
pub type Port<G,S>=Relay<Adapter<Replies<G,S>>>;
pub open spec fn public_reply(socket:usize,k:[u8;32],a:Option<(usize,Answer)>)->buf::Reply {
    match a {Some((id,x))=>Some((socket,id,k,out::view(x))),None=>None}
}
// The only executable issuer operation is the original fresh issue on the supplied challenge.
pub fn issue<G:RawPort,S:ProtectedSink>(r:&mut Port<G,S>,socket:usize,k:[u8;32])->(result:Option<(usize,Answer)>)
    requires old(r).valid(),
    ensures final(r).valid(), match result {
        None=>final(r).log()==old(r).log(),Some((id,a))=>{
            let at=Call{channel:Input::Context,context:id,session:0};let prev=wire_origin::cursor(old(r).log());
            let (e,raw)=final(r).oracle().lower().raw().last();
            &&& final(r).log()==old(r).log().push((at,Payload::Issue(prev,k),a))
            &&& e.address==issued_inputs::replica(at) && e.port==Input::Context && e.value==issued_inputs::tuple(Payload::Issue(prev,k))
            &&& out::view(a)==out::interpret(e,raw).0
            &&& out::view(a) matches AnswerView::Ready(b) ==> match raw {
                Some(out::Reply::Context(issued_inputs::Cursor::NextResponder(j),out::Issued::Ready(echo,w)))=>
                    j==id+1 && out::wraps(echo@,k@) && w@==effects::frame(b) && offer::valid(b)
                        && b.subrange(176,b.len() as int).len()>0,
                _=>false,
            }
            &&& forall|rule:read::Rule|out::view(a) matches AnswerView::Ready(b) ==>
                #[trigger] buf::accepted(Some((socket,k)),Some(public_reply(socket,k,result)),rule)==
                    Some(stopped::cut(issued_public::returned_frame(raw).unwrap(),rule))
        }
    },
{
    let result=r.issue(k);
    proof {let ghost reached=result;if let Some((id,a))=reached {
        issued_public::history(r);
        let at=Call{channel:Input::Context,context:id,session:0};let j=r.log().len()-1;
        let (e,raw)=r.oracle().lower().raw()[j];
        assert(out::view(a)==out::interpret(e,raw).0);
        if let AnswerView::Ready(b)=out::view(a) {
            match raw {Some(out::Reply::Context(_,out::Issued::Ready(_,w)))=>{},_=>{}}
        }
    }}
    result
}
pub proof fn delivered<S:server::Primitives>(held:Held<S::Handshake>,nonce:[u8;32],deployment:[[u8;32];4],q:u32,r:u32,
    socket:usize,context:usize,raw:buf::Reply,rule:read::Rule)
    requires server::bound::<S>(held.kept(),&nonce,&deployment,q,r),held.kept().encoded(held.body()),offer::valid(held.body()),
        raw==Some((socket,context,nonce,AnswerView::Ready(held.body()))),
    ensures ({
        let b=held.body();let key=held.kept().session().key;
        &&& buf::accepted(Some((socket,nonce)),Some(raw),rule)==Some(stopped::cut(effects::frame(b),rule))
        &&& S::issued(b.skip(176),S::digest(preimage::binding_input(&nonce,&key,&S::digest(preimage::deployment_input(&deployment)))))
    }),
{
    let b=held.body();server::offered_binding::<S>(held.kept(),&nonce,&deployment,q,r,b);
    assert(b.skip(176) =~= b.subrange(176,b.len() as int));
}

// A provisioned local context can construct the public Ready reply from the exact
// advertised bytes while retaining its original responder for the next flight.
pub fn issue_fresh<S:server::Primitives>(primitives:&mut S,socket:usize,context:usize,nonce:[u8;32],
    deployment:&[[u8;32];4],q:u32,r:u32)
    ->(out:(Option<Held<S::Handshake>>,Option<(usize,Answer)>))
    ensures match out.0 {
        None=>out.1==Some((context,Answer::Refused)),
        Some(h)=>{
            let b=h.body();let raw=public_reply(socket,nonce,out.1);let key=h.kept().session().key;
            &&& raw==Some((socket,context,nonce,AnswerView::Ready(b)))
            &&& server::bound::<S>(h.kept(),&nonce,deployment,q,r) && h.kept().encoded(b)
            &&& S::issued(b.skip(176),S::digest(preimage::binding_input(&nonce,&key,&S::digest(preimage::deployment_input(deployment)))))
            &&& forall|rule:read::Rule|#[trigger] buf::accepted(Some((socket,nonce)),Some(raw),rule)==Some(stopped::cut(effects::frame(b),rule))
        }
    },
{
    let Some(held)=crate::provider::fresh(primitives,&nonce,deployment,q,r) else {
        return (None,Some((context,Answer::Refused)));
    };
    let bytes=held.advertised();let mut advertised=Vec::new();
    for i in 0..bytes.len()
        invariant advertised@==bytes@.take(i as int),
    {
        advertised.push(bytes[i]);
        assert(advertised@ =~= bytes@.take(i as int+1));
    }
    assert(advertised@ =~= bytes@);
    let result=Some((context,Answer::Ready(advertised)));
    proof {
        assert forall|rule:read::Rule|#[trigger] buf::accepted(Some((socket,nonce)),Some(public_reply(socket,nonce,result)),rule)
            ==Some(stopped::cut(effects::frame(held.body()),rule)) by {
            delivered::<S>(held,nonce,*deployment,q,r,socket,context,public_reply(socket,nonce,result),rule);
        }
    }
    (Some(held),result)
}
}
