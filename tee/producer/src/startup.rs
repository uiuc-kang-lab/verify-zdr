//! Verification driver for the model loader, production constructor and service.
use vstd::prelude::*;
use confined_boundary::{artifact_loader::{self,Primitives as Loader},
    composition::Handler,client,effects,policy,server,Completion};
use confined_inference::{decoder,text};
use crate::{Producer,service};

verus! {

impl<'a,F:FnMut()->bool> Producer<'a,F> {
    /// Compose the two checked operations used by the native forwarding wrappers.
    pub fn from_authenticated<B:confined_boundary::artifact_loader::Buffer>(
        model:&'a confined_boundary::artifact_loader::Authenticated<B>,cache:&'a mut[u32],
        buffers:text::Buffers<'a>,cancelled:F)->(result:Result<Self,()>)
        requires confined_inference::native_float::native_model(), forall|f:F| f.requires(()),
        ensures match result {
            Ok(p)=>p.ready() && p.calls()==Seq::<(Seq<u8>,Seq<u8>,Completion)>::empty()
                && p.weights()==confined_inference::decoder::bf16_weights(model.contents())
                && p.shape()==buffers.shape(),
            Err(_)=>true,
        },
    {
        Self::new(model.bytes(),cache,buffers,cancelled)
    }
}

pub enum Startup<E,T:confined_boundary::composition::Transport> {
    Load(artifact_loader::Error<E>),
    Model,
    Served(effects::Report<Result<(),effects::Error>,T>),
}

/// Apply actual approval of this exact offer to the digest established by the
/// owned-copy run. Equality with an independently chosen byte string would
/// require a separate hash assumption.
pub proof fn approved_model<L:Loader,P:client::Primitives>(bytes:Seq<u8>,encoded:Seq<u8>,
    expected:policy::Policy,challenge:&[u8;32],approval:client::Approval)
    requires client::approval_matches::<P>(expected,encoded,challenge,approval),
        encoded.subrange(68,100)==L::hash_model(bytes)@,
    ensures L::hash_model(bytes)==expected.deployment@[1],
        L::hash_model(bytes)==approval.deployment@[1],
{
    assert(L::hash_model(bytes) =~= approval.deployment@[1]);
}

/// Read and authenticate the deployment's model before constructing any model
/// state. The received trace includes an arbitrary prefix from earlier operations.
pub fn load_and_serve<L:Loader,I:effects::Io,P:server::Primitives,F:FnMut()->bool>(
    loader:&mut L,expected:usize,maximum:usize,deployment:&[[u8;32];4],
    cache:&mut[u32],buffers:text::Buffers<'_>,cancelled:F,io:&mut I,sp:&mut P,
    req:u32,resp:u32,offer:&mut[u8],incoming:&mut[u8],request:&mut[u8],
    response:&mut[u8],encrypted:&mut[u8])
    ->(run:(Startup<L::Error,effects::ServerTransport<P>>,Ghost<Seq<(Seq<u8>,Seq<u8>,Completion)>>))
    requires confined_inference::native_float::native_model(), forall|f:F| f.requires(()),
        req<=61440, resp<=61440,
    ensures final(loader).emitted()==old(loader).emitted(),
        run.1@.len()<=1,
        run.0 is Load ==> final(loader).clears()==old(loader).clears()
            +(final(loader).allocations()-old(loader).allocations()),
        !(run.0 is Served) ==> run.1@.len()==0 && final(io).received()==old(io).received()
            && final(io).observed()==old(io).observed(),
        !(run.0 is Load) ==> {
            let bytes=final(loader).received().skip(old(loader).received().len() as int);
            &&& final(loader).received()==old(loader).received()+bytes
            &&& bytes.len()==expected && expected<=maximum && final(loader).eof()
            &&& final(loader).allocations()==old(loader).allocations()+1
            &&& final(loader).clears()==old(loader).clears()
            &&& L::hash_model(bytes)==deployment@[1]
        },
        match run.0 {
            Startup::Served(report)=>{
                let bytes=final(loader).received().skip(old(loader).received().len() as int);
                let weights=decoder::bf16_weights(bytes);
                &&& effects::trace_of(old(io).observed(),final(io).observed(),report.events@)
                &&& report.events@.len()>0 ==> report.events@[0].bytes().subrange(68,100)==L::hash_model(bytes)@
                &&& report.result is Ok ==> service::model_delivery::<P>(report.events@,old(io).received(),
                    final(io).received(),final(incoming)@,Seq::empty(),run.1@,weights,buffers.shape(),deployment,req,resp)
                &&& forall|i:int| 0<=i<report.events@.len() && report.events@[i] is Encrypted ==>
                    exists|n:int| 25<=n<=final(incoming)@.len()
                    && service::model_exchange(report.events@[i],#[trigger] final(incoming)@.take(n),
                        Seq::empty(),run.1@,weights,buffers.shape(),req as usize,resp as usize)
            },
            _=>true,
        },
{
    let model=match artifact_loader::load(loader,expected,maximum,&deployment[1]) {
        Ok(model)=>model,
        Err(e)=>return (Startup::Load(e),Ghost(Seq::empty())),
    };
    proof {
        assert(loader.received().skip(old(loader).received().len() as int) =~= model.contents());
    }
    let mut producer=match Producer::from_authenticated(&model,cache,buffers,cancelled) {
        Ok(producer)=>producer,
        Err(())=>return (Startup::Model,Ghost(Seq::empty())),
    };
    let report=service::serve(io,sp,&mut producer,deployment,req,resp,offer,incoming,request,response,encrypted);
    proof {
        if report.events@.len()>0 {
            let encoded=report.events@[0].bytes();
            let (challenge,started)=choose|challenge:[u8;32],started:server::Started<P::Handshake>|
                server::bound::<P>(started,&challenge,deployment,req,resp) && started.encoded(encoded);
            server::offered_model_digest::<P>(started,&challenge,deployment,req,resp,encoded);
        }
    }
    (Startup::Served(report),Ghost(producer.calls()))
}
}
