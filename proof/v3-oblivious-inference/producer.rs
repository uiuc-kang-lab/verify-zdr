//! Concrete V3 producer for the checked single-request channel.
use confined_boundary::{composition::Handler, Completion};
use confined_inference::{decoder::Decoder, native_float, qwen3, v3_prompt, v3_wire as wire};
use vstd::prelude::*;

verus! {
pub struct Producer<'a,F: FnMut()->bool> {
    decoder: Decoder<'a>,
    logits: &'a mut [f32],
    cancelled: F,
    trace: Ghost<Seq<(Seq<u8>,Seq<u8>,Completion)>>,
}

impl<'a,F: FnMut()->bool> Producer<'a,F> {
    pub closed spec fn weights(&self) -> Seq<f32> { self.decoder.model_weights() }

    pub fn new(weights: &'a [u8], cache: &'a mut [u32], logits: &'a mut [f32], cancelled: F)
        -> (result: Result<Self,()>)
        requires native_float::native_model(), forall|f:F| f.requires(()),
        ensures result matches Ok(p) ==> p.ready() && p.calls().len() == 0 &&
            p.weights() == confined_inference::decoder::bf16_weights(weights@),
    {
        if logits.len() != qwen3::VOCAB { return Err(()); }
        let decoder = match Decoder::from_bf16_bytes(weights,cache,v3_prompt::PREFILL_SLOTS+2) {
            Ok(d) => d, Err(_) => return Err(()),
        };
        Ok(Self { decoder, logits, cancelled, trace: Ghost(Seq::empty()) })
    }
}

pub open spec fn permitted(weights: Seq<f32>, request: Seq<u8>, output: Seq<u8>, result: Completion) -> bool {
    if request.len() == wire::REQUEST_BYTES && output.len() == wire::RESPONSE_BYTES {
        result == Completion::Complete(wire::RESPONSE_BYTES) &&
            exists|stop: bool| #[trigger] wire::genuine(weights,request,output,stop)
    } else {
        result == Completion::Rejected && forall|j:int| 0 <= j < output.len() ==> #[trigger] output[j] == 0
    }
}

impl<'a,F: FnMut()->bool> Handler for Producer<'a,F> {
    closed spec fn ready(&self) -> bool {
        native_float::native_model() && self.decoder.valid() &&
        self.decoder.limit() == v3_prompt::PREFILL_SLOTS + 2 &&
        self.logits.len() == qwen3::VOCAB && forall|f:F| f.requires(())
    }
    closed spec fn calls(&self) -> Seq<(Seq<u8>,Seq<u8>,Completion)> { self.trace@ }
    closed spec fn allowed(&self, request: Seq<u8>, output: Seq<u8>, c: Completion) -> bool {
        permitted(self.weights(),request,output,c)
    }
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> (completion: Completion) {
        let result = if request.len() == wire::REQUEST_BYTES && output.len() == wire::RESPONSE_BYTES {
            let mut inner = [0u8; wire::REQUEST_BYTES];
            let mut reply = [0u8; wire::RESPONSE_BYTES];
            inner.copy_from_slice(request);
            let cancelled = wire::evaluate(&mut self.decoder,self.logits,&inner,&mut reply,&mut self.cancelled);
            output.copy_from_slice(&reply);
            assert(wire::genuine(self.weights(),request@,output@,cancelled));
            confined_boundary::composition::clear(&mut inner);
            confined_boundary::composition::clear(&mut reply);
            Completion::Complete(wire::RESPONSE_BYTES)
        } else {
            confined_boundary::composition::clear(output);
            Completion::Rejected
        };
        proof { self.trace = Ghost(self.trace@.push((request@,output@,result))); }
        result
    }
}
}
