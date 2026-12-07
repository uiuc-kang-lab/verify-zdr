// Production Producer as the handler owned by an issued service port.
extern crate alloc;
use vstd::prelude::*;
use confined_boundary::{
    bridge::{Call, Local, Seed}, composition::{Handler, Transport},
    effects::{self, Io}, issuer::Issuer, nitro_client::{Authority, Initiator}, noise_nk::Primitives,
    records, transparent_driver::{self as port, End, Policy, Run, Stage}, Completion,
};
#[cfg(verus_keep_ghost)]
use confined_inference::{application_text as app, decoder::bf16_weights};
#[cfg(verus_keep_ghost)]
use crate::{application_record, permitted_response};
use crate::Producer;
use confined_boundary::issued_worlds as worlds;
use confined_boundary::issued_worlds::Path;
verus! {

/// Identify the invocation by the exact incoming ciphertext and the last entry of
/// the real producer's log. No chosen request, output, or completion is supplied.
pub open spec fn model_call<'a,P:Primitives,N:Initiator,F:FnMut()->bool>(
    c:Call<P,N,Producer<'a,F>>)->bool {
    let opened=c.live.channel().incoming(c.request);
    let request=opened.unwrap();
    let invocation=c.after.calls().last();
    &&& opened.is_some() && invocation.1.len()==c.live.limits().1
    &&& c.after.calls()==c.before.calls().push(invocation)
    &&& invocation.0==request.skip(9)
    &&& permitted_response(c.before.weights(),c.before.shape(),request,
            invocation.1,invocation.2,c.record,c.live.limits().1 as usize)
    &&& c.live.channel().outgoing(c.response,c.record)
}

pub proof fn specialize<'a,P:Primitives,N:Initiator,F:FnMut()->bool>(
    c:Call<P,N,Producer<'a,F>>)
    requires c.authentic(),c.live.limits().0<=61440,
    ensures model_call(c),
{
    let t=c.live.channel();
    let (a,b,k)=choose|a:Seq<u8>,b:Seq<u8>,k:Completion|
        #[trigger] t.incoming(c.request)==Some(a) && records::request_valid(a,c.live.limits().0 as usize)
        && c.after.calls()==c.before.calls().push((a.skip(9),b,k)) && c.before.allowed(a.skip(9),b,k)
        && confined_boundary::composition::response_for(a,b,k,c.record,c.live.limits().1 as usize);
    assert(a.skip(9) =~= a.subrange(9,a.len() as int));
    assert(permitted_response(c.before.weights(),c.before.shape(),a,b,k,c.record,c.live.limits().1 as usize));
}

/// A successful native model capture for this same input and capacity selects
/// exactly the response record that the live producer sealed on its session.
pub proof fn native_agreement<'a,P:Primitives,N:Initiator,F:FnMut()->bool>(
    c:Call<P,N,Producer<'a,F>>,packed:Seq<u8>,trace:app::Trace,answer:Seq<u8>)
    requires ({
        let packet=c.live.channel().incoming(c.request).unwrap();
        let physical=c.live.limits().1 as usize;
        &&& model_call(c) && c.before.weights()==bf16_weights(packed) && c.before.shape()==app::shape()
        &&& packed.len()==1192099840 && physical<=61440
        &&& c.record[9]==0
        &&& records::inference_request_valid(packet.skip(9),16384,256)
        &&& app::captured(packed,packet.skip(17),records::token_count(packet.skip(9)) as usize,trace,answer,physical as nat)
    }),
    ensures c.record==application_record::wire(c.live.channel().incoming(c.request).unwrap(),0,answer),
        c.record.skip(10)==answer,
{
    let packet=c.live.channel().incoming(c.request).unwrap();
    let physical=c.live.limits().1 as usize;
    let invocation=c.after.calls().last();
    application_record::request_record(packed,packet,trace,answer,physical);
    let expected=application_record::wire(packet,0,answer);
    assert(expected[9]==0);
    crate::response_independent_of_history(c.before.weights(),c.before.shape(),packet,
        invocation.1,invocation.2,c.record,app::workspace(answer,physical as nat),
        Completion::Complete(answer.len() as usize),expected,physical);
}

/// Run the ordinary #550 scheduling path, retaining the model record even when
/// the client receipt is refused or the scheduler stops after the response.
pub fn run_model<'a,P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,F:FnMut()->bool,W:Policy>(
    p:Local<Seed<P,J,A,N>,I,Producer<'a,F>>,address:usize,policy:&mut W)
    ->(r:Run<P,J,A,N,I,Producer<'a,F>>)
    requires p.state().provider().pending.is_none(),p.state().provider().returned@.is_none(),p.handler().ready(),
    ensures match r {
        Run::Foreign(s)=>s==p && address!=p.owner() && final(policy).calls()==old(policy).calls(),
        Run::End(end,closed,w)=>{
            &&& closed.owner()==p.owner() && final(policy).calls()==old(policy).calls()+port::plan(end,address)
            &&& p.handler().calls().len()<=closed.handler().calls().len()<=p.handler().calls().len()+1
            &&& (end==End::Matched || end==End::Stopped(Stage::Receipt) || end==End::Refused(Stage::Receipt))
                ==> (w@ matches Some(v) && model_call(v.call) && v.call.before==p.handler()
                    && v.call.after==closed.handler() && v.offer.valid::<J,A,N>() && v.offer.id()==address
                    && v.call.live.returned()==v.offer.returned())
            &&& (end==End::Matched || end==End::Stopped(Stage::Receipt)) ==> (w@ matches Some(v) &&
                port::complete::<P,Producer<'a,F>,J,A,N>(v,p.owner(),p.handler(),closed.handler(),
                    closed.input().skip(p.input().len() as int),closed.output().skip(p.output().len() as int),end==End::Matched))
        },
    },
{
    let r=port::run(p,address,policy);
    proof {
        match r {
            Run::End(end,_,w) if end==End::Matched || end==End::Stopped(Stage::Receipt) || end==End::Refused(Stage::Receipt)=>{
                let c=w@.unwrap().call;
                specialize(c);
            },
            _=>{},
        }
    }
    r
}
/// Run the causal request-header participant and its honest private peer on
/// this very producer. The public word ends in the flushed ciphertext digest.
pub fn resume_model<'a,P:Primitives,N:Initiator,D:effects::Hash,I:Io,O:Io,F:FnMut()->bool>(
    dated:confined_boundary::issued_experiment::Dated,stop:bool,
    live:Local<confined_boundary::bridge::Live<P,N>,I,Producer<'a,F>>,
    wait:confined_boundary::private_peer::PrivateWait<P>,wire:alloc::vec::Vec<u8>,out:&mut O)
    ->(r:confined_boundary::issued_experiment::End<P,N,Producer<'a,F>>)
    requires dated.valid(),old(out).observed()==dated.word(),wait.valid(),wire@==wait.cipher(),
        dated.header().packet()==wait.cipher(),
        live.state().tied(live.owner()),live.handler().ready(),
    ensures (r is Stopped)==stop, stop ==> final(out).observed()==old(out).observed(),
        r matches confined_boundary::issued_experiment::End::Complete(s) ==> {
            let v=s.audit@;
            &&& confined_boundary::issued_experiment::public_done::<P,N,Producer<'a,F>,D>(dated,v,final(out).observed())
            &&& v.call().before==live.handler() && v.call().request==wait.cipher() && model_call(v.call())
            &&& confined_boundary::issued_joint::peers(wait,v) ==> s.private.record()==v.call().record
                && s.private.status()==v.call().record[9]
                && v.call().live.channel().incoming(v.call().request)==Some(wait.clear())
                && confined_boundary::issued_joint::private_result(wait,v,s.private)
        },
{
    let r=confined_boundary::issued_experiment::resume::<P,N,Producer<'a,F>,D,I,O>(dated,stop,live,wait,wire,out);
    proof {
        if r is Complete {
            let v=(r->Complete_0).audit@;
            let c=v.call();
            specialize(c);
            if confined_boundary::issued_joint::peers(wait,v) {
                let t=c.live.channel();
                t.packet_operations(c.request,wait.clear());
                wait.original().packet_operations(c.request,wait.clear());
                assert(t.incoming(c.request)==Some(wait.clear()));
            }
        }
    }
    r
}

/// The successful private delivery and protected wire publication are the
/// same native model answer for the retained honest client's own clear input.
pub proof fn private_native_agreement<'a,P:Primitives,N:Initiator,F:FnMut()->bool>(
    wait:confined_boundary::private_peer::PrivateWait<P>,
    v:confined_boundary::bridge::Published<P,N,Producer<'a,F>>,
    d:confined_boundary::private_peer::Delivery,
    packed:Seq<u8>,trace:app::Trace,answer:Seq<u8>)
    requires ({
        let c=v.call();
        let physical=c.live.limits().1 as usize;
        &&& wait.valid() && v.authentic() && confined_boundary::issued_joint::peers(wait,v)
        &&& confined_boundary::issued_joint::private_result(wait,v,d) && d.status()==0
        &&& c.before.weights()==bf16_weights(packed) && c.before.shape()==app::shape()
        &&& packed.len()==1192099840 && physical<=61440
        &&& records::inference_request_valid(wait.clear().skip(9),16384,256)
        &&& app::captured(packed,wait.clear().skip(17),records::token_count(wait.clear().skip(9)) as usize,
                          trace,answer,physical as nat)
    }),
    ensures d.record()==application_record::wire(wait.clear(),0,answer), d.record().skip(10)==answer,
        v.call().live.channel().outgoing(v.bytes(),d.record()),
{
    let c=v.call();
    let t=c.live.channel();
    t.packet_operations(c.request,wait.clear());
    wait.original().packet_operations(c.request,wait.clear());
    assert(t.incoming(c.request)==Some(wait.clear()));
    specialize(c);
    native_agreement(c,packed,trace,answer);
}

/// Compare the two observed executions at their reached statuses. Cancellation
/// choices in other executions need no deterministic-handler hypothesis.
pub open spec fn same_model_case<'a,P:Primitives,N:Initiator,F:FnMut()->bool>(
    a:confined_boundary::issued_worlds::Run<P,N,Producer<'a,F>>,
    b:confined_boundary::issued_worlds::Run<P,N,Producer<'a,F>>)->bool {
    &&& a.cut.header().base()==b.cut.header().base() && a.cut.header().owner()==b.cut.header().owner()
    &&& a.cut.k()==b.cut.k() && a.cut.header().size()==b.cut.header().size()
    &&& match (a.path,b.path) {
        (Path::Stopped,Path::Stopped)=>true,
        (Path::Complete(x),Path::Complete(y))=>{
            let l=x.publication.call();let r=y.publication.call();
            &&& x.pair.clear()==y.pair.clear() && x.pair.original().send_key()==y.pair.original().send_key()
            &&& l.live.channel().send_key()==r.live.channel().send_key()
            &&& l.before.weights()==r.before.weights() && l.before.shape()==r.before.shape()
            &&& l.live.limits().1==r.live.limits().1 && x.delivered.status()==y.delivered.status()
        },
        _=>false,
    }
}
pub proof fn same_model_observation<'a,P:Primitives,N:Initiator,D:effects::Hash,F:FnMut()->bool>(
    a:worlds::Run<P,N,Producer<'a,F>>,b:worlds::Run<P,N,Producer<'a,F>>)
    requires worlds::reached::<P,N,Producer<'a,F>,D>(a),worlds::reached::<P,N,Producer<'a,F>,D>(b),
        same_model_case(a,b),
    ensures worlds::observation(a)==worlds::observation(b),
{
    assert(a.cut.word()==b.cut.word());
    if let worlds::Path::Complete(x)=a.path {
        let y=b.path->Complete_0;
        let l=x.publication.call();let r=y.publication.call();let packet=x.pair.clear();
        let lt=l.live.channel();let rt=r.live.channel();
        x.pair.original().packet_operations(l.request,packet);
        y.pair.original().packet_operations(r.request,packet);
        lt.packet_operations(l.request,packet);rt.packet_operations(r.request,packet);
        assert(l.request==r.request);
        assert(lt.incoming(l.request)==Some(packet) && rt.incoming(r.request)==Some(packet));
        specialize(l);specialize(r);
        let u=l.after.calls().last();let v=r.after.calls().last();
        crate::response_independent_of_history(l.before.weights(),l.before.shape(),packet,
            u.1,u.2,l.record,v.1,v.2,r.record,l.live.limits().1 as usize);
        lt.packet_operations(l.response,l.record);rt.packet_operations(r.response,r.record);
        assert(l.response==r.response);
        assert(x.end==y.end);
    }
}

pub open spec fn remaining<'a,P:Primitives,N:Initiator,D:effects::Hash,F:FnMut()->bool>(
    rows:Seq<worlds::Pair<P,N,Producer<'a,F>>>)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {
        let p=rows.last();
        let covered=worlds::reached::<P,N,Producer<'a,F>,D>(p.left)
            && worlds::reached::<P,N,Producer<'a,F>,D>(p.right) && same_model_case(p.left,p.right);
        remaining::<P,N,D,F>(rows.drop_last())+if covered{0nat}else{p.weight}
    }
}
pub proof fn model_observer_bound<'a,P:Primitives,N:Initiator,D:effects::Hash,F:FnMut()->bool>(
    rows:Seq<worlds::Pair<P,N,Producer<'a,F>>>,test:spec_fn(worlds::Visible)->bool)
    ensures ({let t=worlds::tally::<P,N,Producer<'a,F>,D>(rows,test);let u=remaining::<P,N,D,F>(rows);
        t.left<=t.right+u && t.right<=t.left+u && u<=t.total}),
    decreases rows.len(),
{
    if rows.len()>0 {
        model_observer_bound::<P,N,D,F>(rows.drop_last(),test);
        let p=rows.last();
        if worlds::reached::<P,N,Producer<'a,F>,D>(p.left) && worlds::reached::<P,N,Producer<'a,F>,D>(p.right)
            && same_model_case(p.left,p.right) {
            same_model_observation::<P,N,D,F>(p.left,p.right);
        }
    }
}

}
