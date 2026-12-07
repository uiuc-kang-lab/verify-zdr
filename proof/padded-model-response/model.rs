//! Specialization inside the production producer crate for its closed Handler::allowed relation.
use vstd::prelude::*;
use crate::Producer;
#[cfg(verus_keep_ghost)]
use crate::permitted_response;
use confined_boundary::{composition::{self,Handler},noise_nk::Primitives,Completion};
use padded_endpoint::{issued::{self,Ready,Pending},operations};
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;

verus! {
pub open spec fn sanctioned<'a,F:FnMut()->bool>(before:&Producer<'a,F>,after:&Producer<'a,F>,
    request:Seq<u8>,response:Seq<u8>,cap:u32)->bool {
    let event=after.calls().last();
    &&& after.calls()==before.calls().push(event)
    &&& event.0==request.skip(9) && event.1.len()==cap
    &&& permitted_response(before.weights(),before.shape(),request,event.1,event.2,response,cap as usize)
    &&& match event.2 {
        Completion::Rejected=>response[9]==1 && response.len()==10,
        Completion::Cancelled=>response[9]==2 && response.len()==10,
        Completion::Failed=>response[9]==3 && response.len()==10,
        Completion::Complete(n)=> if n<=event.1.len(){response[9]==0 && response.len()==10+n}
            else{response[9]==3 && response.len()==10},
    }
}
pub fn process<'a,P:Primitives,F:FnMut()->bool>(ready:Ready<P>,model:&mut Producer<'a,F>,
    input:&[u8],scratch:&mut[u8],request:&mut[u8],response:&mut[u8])->(out:Option<(Pending<P>,usize)>)
    requires old(model).ready(),ready.request_limit()<=61440,
    ensures final(model).ready(),operations::zero(final(scratch)@),operations::zero(final(request)@),
        out.is_none() ==> final(model).calls()==old(model).calls() && operations::zero(final(response)@),
        out matches Some((pending,n)) ==> {
            let r=pending.opened_record();let p=pending.transport().received().last();
            &&& pending.valid() && pending.response_limit()==ready.response_limit()
            &&& pending.transport().session()==ready.transport().session() && pending.transport().transcript()==ready.transport().transcript() && pending.transport().endpoint()==ready.transport().endpoint()
            &&& pending.transport().received()==ready.transport().received().push(p)
            &&& P::open_model(ready.transport().receive_key(),0,Seq::empty(),input@.skip(4))==Some(p)
            &&& p.subrange(4,4+r.len() as int)==r && pending.identifier()@==r.subrange(1,9)
            &&& 10<=n<=final(response).len() && operations::zero(final(response)@.skip(n as int))
            &&& sanctioned(old(model),final(model),r,final(response)@.take(n as int),pending.response_limit())
        },
{
    let out=ready.process(model,input,scratch,request,response);
    let ghost outcome=out;
    proof {
        if let Some((pending,n))=outcome {
            let r=pending.opened_record();
            let result=response@.take(n as int);
            let e=model.calls().last();
            assert(r.skip(9) =~= r.subrange(9,r.len() as int));
            assert(old(model).allowed(e.0,e.1,e.2));
            assert(permitted_response(old(model).weights(),old(model).shape(),r,e.1,e.2,result,pending.response_limit() as usize));
            assert(result.subrange(10,result.len() as int).len()==result.len()-10);
        }
    }
    out
}
pub open spec fn model_frame<'a,P:Primitives,F:FnMut()->bool>(ready:Ready<P>,pending:Pending<P>,
    before:&Producer<'a,F>,after:&Producer<'a,F>,input:Seq<u8>,wire:Seq<u8>,a:Seq<u8>,m:Seq<u8>)->bool {
    let r=pending.opened_record();let p=pending.transport().received().last();
    &&& pending.valid() && pending.response_limit()==ready.response_limit()
    &&& pending.transport().session()==ready.transport().session() && pending.transport().transcript()==ready.transport().transcript() && pending.transport().endpoint()==ready.transport().endpoint()
    &&& pending.transport().received()==ready.transport().received().push(p)
    &&& P::open_model(ready.transport().receive_key(),0,Seq::empty(),input.skip(4))==Some(p)
    &&& p.subrange(4,4+r.len() as int)==r && pending.identifier()@==r.subrange(1,9)
    &&& sanctioned(before,after,r,m,ready.response_limit())
    &&& a.subrange(4,4+m.len() as int)==m && a.len()==ready.response_limit()+14
    &&& wire.skip(4)==P::seal_model(pending.transport().send_key(),0,Seq::empty(),a)
}
pub enum Stage { BeforeModel, Unsent, Sealed }
/// No caller selects the response bytes between the model invocation and
/// the original issued single-use send. The response work buffer is erased.
pub fn answer<'a,P:Primitives,F:FnMut()->bool>(ready:Ready<P>,model:&mut Producer<'a,F>,
    input:&[u8],scratch:&mut[u8],request:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(s:Stage)
    requires old(model).ready(),ready.request_limit()<=61440,
    ensures operations::zero(final(scratch)@) && operations::zero(final(request)@) &&
        operations::zero(final(response)@) && operations::zero(final(tx)@),
        !(s is Sealed) ==> operations::zero(final(wire)@),
        s is BeforeModel ==> final(model).calls()==old(model).calls(),
        !(s is BeforeModel) ==> final(model).calls().len()==old(model).calls().len()+1,
        s is Sealed ==> ({
            let c=final(wire)@.skip(4);
            &&& final(wire).len()==ready.response_limit()+34
            &&& final(wire)@==confined_boundary::packet_game::packet_frame(c)
            &&& exists|pending:Pending<P>,a:Seq<u8>,m:Seq<u8>| #[trigger] model_frame(ready,pending,
                old(model),final(model),input@,final(wire)@,a,m)
        }),
{
    let Some((pending,n))=process(ready,model,input,scratch,request,response) else {
        composition::clear(tx);composition::clear(wire);return Stage::BeforeModel;
    };
    let ghost r=pending.opened_record();
    let ghost p=pending.transport().received().last();
    let ghost k=pending.transport().send_key();
    let ghost m=response@.take(n as int);
    let ok=issued::send_response(pending,&response[..n],tx,wire);
    composition::clear(response);
    if ok {
        proof {
            let c=wire@.skip(4);
            let a=choose|a:Seq<u8>| a.len()==operations::plain(operations::Kind::Response(pending.identifier()),pending.response_limit()) &&
                a.subrange(4,4+m.len() as int)==m && c==#[trigger] P::seal_model(k,0,Seq::empty(),a);
            assert(a.len()==ready.response_limit()+14);
            assert(model_frame(ready,pending,old(model),model,input@,wire@,a,m));
        }
        Stage::Sealed
    }else{Stage::Unsent}
}
}
