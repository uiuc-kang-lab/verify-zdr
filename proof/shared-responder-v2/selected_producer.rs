//! The selected model's bytes, decoded weights and result release for the same socket.
use super::{Checkpoint,PrivateResult};
use confined_boundary::{client,composition::Handler,policy,Completion};
use confined_inference::{decoder,native_float,qwen3,text};
use confined_producer::{self as model,Producer};
use vstd::prelude::*;

verus! {
pub const MODEL_SHA256:[u8;32]=[
    0xa7,0x40,0x93,0xf6,0xd7,0x36,0x65,0x2f,0x70,0x9b,0xbf,0xd3,0x9c,0x43,0x6c,0x32,
    0x60,0x11,0x25,0xd5,0x6c,0x67,0x42,0x15,0xa4,0xb6,0x71,0x53,0xcf,0x18,0x05,0xe9,
];
pub struct Selected<'a,C:client::Primitives,F:FnMut()->bool> {
    producer:Producer<'a,F>, bytes:Ghost<Seq<u8>>, checker:core::marker::PhantomData<C>,
}
impl<'a,C:client::Primitives,F:FnMut()->bool> Selected<'a,C,F> {
    pub closed spec fn bytes(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn shape(&self)->text::Shape{self.producer.shape()}
    pub fn new(bytes:&'a[u8],cache:&'a mut[u32],buffers:text::Buffers<'a>,cancel:F)->(out:Option<Self>)
        requires native_float::native_model(),forall|f:F| f.requires(()),
        ensures out matches Some(h) ==> h.ready() && h.bytes()==bytes@ && h.shape()==buffers.shape()
            && C::digest(h.bytes())==MODEL_SHA256,
    {
        if bytes.len()!=2*qwen3::PARAMETERS {return None;}
        let d=C::sha256(bytes);
        if !policy::same_bytes(&d,&MODEL_SHA256){return None;}
        assert(d =~= MODEL_SHA256);
        let producer=Producer::new(bytes,cache,buffers,cancel).ok()?;
        Some(Self{producer,bytes:Ghost(bytes@),checker:core::marker::PhantomData})
    }
}
impl<C:client::Primitives,F:FnMut()->bool> Handler for Selected<'_,C,F> {
    closed spec fn ready(&self)->bool {
        self.producer.ready() && self.bytes().len()==2*qwen3::PARAMETERS
            && C::digest(self.bytes())==MODEL_SHA256 && self.producer.weights()==decoder::bf16_weights(self.bytes())
    }
    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{self.producer.calls()}
    closed spec fn allowed(&self,q:Seq<u8>,o:Seq<u8>,c:Completion)->bool {
        C::digest(self.bytes())==MODEL_SHA256 && model::allowed(decoder::bf16_weights(self.bytes()),self.shape(),q,o,c)
    }
    fn invoke(&mut self,q:&[u8],o:&mut[u8])->(c:Completion) {self.producer.invoke(q,o)}
}
impl<C:client::Primitives,F:FnMut()->bool> Checkpoint for Selected<'_,C,F> {
    const MODEL:Option<[u8;32]>=Some(MODEL_SHA256);
}
pub proof fn delivered<C:client::Primitives,F:FnMut()->bool>(r:&PrivateResult<Selected<'_,C,F>>)
    requires r.valid::<C>(),
    ensures ({
        let o=r.order();let p=r.response().produced();let h=p.before();
        &&& o.approval().deployment@[1]==C::digest(h.bytes()) && C::digest(h.bytes())==MODEL_SHA256
        &&& model::permitted_response(decoder::bf16_weights(h.bytes()),h.shape(),o.request(),
            p.output(),p.completion(),p.bytes(),o.ep().response as usize)
    }),
{
    let o=r.order();let g=r.grant();let response=r.response();let p=response.produced();
    assert(r.receipt().valid::<C,Selected<'_,C,F>>(o,g,response));
    assert(response.valid(o,g));
    assert(p.valid(o.request(),o.ep().response));
    assert(o.request().skip(9) =~= o.request().subrange(9,o.request().len() as int));
}
}
