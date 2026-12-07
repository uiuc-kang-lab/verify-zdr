#![no_std]
#![forbid(unsafe_code)]
//! Concrete, checked bridge from accepted request bytes to the actual text model.
//! The immutable model bytes and fixed public allocations are supplied by the
//! measured loader. Native arithmetic/compiler/hardware remain explicit premises.
use vstd::prelude::*;
use confined_boundary::{composition::Handler,Completion,records};
use confined_inference::{decoder::Decoder,generation,text,tokenizer};
pub mod service;

verus! {
pub const MAX_INPUT:usize=16384;
pub const MAX_OUTPUT:usize=61440;
pub const MAX_NEW_TOKENS:usize=256;
pub const CONTEXT:usize=2048;

pub struct Producer<'a,F:FnMut()->bool> {
    decoder:Decoder<'a>,
    buffers:text::Buffers<'a>,
    cancelled:F,
    trace:Ghost<Seq<(Seq<u8>,Seq<u8>,Completion)>>,
}

pub open spec fn limits() -> text::Limits {
    text::Limits { max_input_bytes:MAX_INPUT,max_prompt_tokens:CONTEXT,max_output_bytes:MAX_OUTPUT }
}

pub open spec fn allowed(weights:Seq<f32>,shape:text::Shape,request:Seq<u8>,output:Seq<u8>,completion:Completion)->bool {
    match completion {
        Completion::Complete(n)=>records::inference_request_valid(request,MAX_INPUT,MAX_NEW_TOKENS as u32)
            && exists|c:text::Completion| c.bytes==n && c.stop_reason!=generation::StopReason::Cancelled
                && text::authorized(weights,None,request.subrange(8,request.len() as int),shape,CONTEXT as int,
                    limits(),generation::Options { max_new_tokens:records::token_count(request) as usize },output,c),
        _=>forall|i:int| 0<=i<output.len() ==> #[trigger] output[i]==0,
    }
}

impl<'a,F:FnMut()->bool> Producer<'a,F> {
    pub closed spec fn weights(&self)->Seq<f32> { self.decoder.model_weights() }
    pub closed spec fn shape(&self)->text::Shape { self.buffers.shape() }

    pub fn new(weights:&'a[u8],cache:&'a mut[u32],buffers:text::Buffers<'a>,cancelled:F)
        ->(result:Result<Self,()> )
        requires confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
        ensures match result { Ok(p)=>p.ready() && p.calls()==Seq::<(Seq<u8>,Seq<u8>,Completion)>::empty()
            && p.weights()==confined_inference::decoder::bf16_weights(weights@)
            && p.shape()==buffers.shape(),Err(_)=>true },
    {
        let decoder=match Decoder::from_bf16_bytes(weights,cache,CONTEXT) {
            Ok(d)=>d,Err(_)=>return Err(()),
        };
        Ok(Self { decoder,buffers,cancelled,trace:Ghost(Seq::empty()) })
    }

    fn run(&mut self,request:&[u8],output:&mut[u8])->(completion:Completion)
        requires old(self).ready(),
        ensures final(self).ready(),final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),
            final(self).calls()==old(self).calls(),
            final(output).len()==old(output).len(),
            allowed(old(self).weights(),old(self).shape(),request@,final(output)@,completion),
    {
        tokenizer::clear_u8(output);
        let maximum=match records::inference_tokens(request,MAX_INPUT,MAX_NEW_TOKENS as u32) {
            Some(n)=>n as usize,None=>return Completion::Rejected,
        };
        let user=match tokenizer::utf8(&request[8..]) {
            Ok(s)=>s,Err(_)=>return Completion::Rejected,
        };
        let result=text::chat_bounded_checked(&mut self.decoder,None,user,&mut self.buffers,output,
            text::Limits { max_input_bytes:MAX_INPUT,max_prompt_tokens:CONTEXT,max_output_bytes:MAX_OUTPUT },
            generation::Options { max_new_tokens:maximum },&mut self.cancelled);
        match result {
            Ok(c)=>{
                if let generation::StopReason::Cancelled = c.stop_reason {
                    assert(allowed(old(self).weights(),old(self).shape(),request@,output@,Completion::Cancelled));
                    Completion::Cancelled
                }
                else {
                    proof {
                        assert(text::authorized(self.weights(),None,request@.subrange(8,request.len() as int),
                            self.shape(),CONTEXT as int,limits(),generation::Options { max_new_tokens:maximum },output@,c));
                    }
                    assert(allowed(old(self).weights(),old(self).shape(),request@,output@,Completion::Complete(c.bytes)));
                    Completion::Complete(c.bytes)
                }
            },
            Err(_)=>{
                assert(allowed(old(self).weights(),old(self).shape(),request@,output@,Completion::Rejected));
                Completion::Rejected
            },
        }
    }
}

impl<'a,F:FnMut()->bool> Handler for Producer<'a,F> {
    closed spec fn ready(&self)->bool {
        confined_inference::native_float::native_model() && self.decoder.valid()
            && self.decoder.limit()==CONTEXT && forall|f:F| f.requires(())
    }
    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)> { self.trace@ }
    closed spec fn allowed(&self,request:Seq<u8>,output:Seq<u8>,completion:Completion)->bool {
        allowed(self.weights(),self.shape(),request,output,completion)
    }
    fn invoke(&mut self,request:&[u8],output:&mut[u8])->(completion:Completion) {
        let completion=self.run(request,output);
        proof { self.trace=Ghost(self.trace@.push((request@,output@,completion))); }
        completion
    }
}

/// The concrete producer's successful released body is uniquely determined by
/// current request + immutable model + public capacities, even across histories.
pub proof fn successful_body_unique(weights:Seq<f32>,shape:text::Shape,request:Seq<u8>,
    left:Seq<u8>,left_n:usize,right:Seq<u8>,right_n:usize)
    requires allowed(weights,shape,request,left,Completion::Complete(left_n)),
        allowed(weights,shape,request,right,Completion::Complete(right_n)),left.len()==right.len(),
    ensures left_n==right_n,left==right,
{
    let user=request.subrange(8,request.len() as int);
    let options=generation::Options { max_new_tokens:records::token_count(request) as usize };
    let lc=choose|c:text::Completion| c.bytes==left_n && c.stop_reason!=generation::StopReason::Cancelled
        && text::authorized(weights,None,user,shape,CONTEXT as int,limits(),options,left,c);
    let rc=choose|c:text::Completion| c.bytes==right_n && c.stop_reason!=generation::StopReason::Cancelled
        && text::authorized(weights,None,user,shape,CONTEXT as int,limits(),options,right,c);
    text::success_unique(weights,None,user,shape,CONTEXT as int,limits(),options,left,lc,right,rc);
}
/// The exact plaintext record authorized by `composition::serve` for this
/// concrete producer. This relation includes the current authenticated request
/// ID and status, not just the selected model-output prefix.
pub open spec fn permitted_response(weights:Seq<f32>,shape:text::Shape,request:Seq<u8>,
    produced:Seq<u8>,completion:Completion,response:Seq<u8>,maximum:usize)->bool {
    &&& records::request_valid(request,61440)
    &&& allowed(weights,shape,request.subrange(9,request.len() as int),produced,completion)
    &&& confined_boundary::composition::response_for(request,produced,completion,response,maximum)
}

/// Responses from arbitrary prior cache/scratch histories have identical full
/// plaintext records for the same current request, model, capacities and status.
/// Status equality is deliberate: cancellation/availability remain permitted
/// observations, and the theorem does not require both executions to succeed.
pub proof fn response_independent_of_history(weights:Seq<f32>,shape:text::Shape,request:Seq<u8>,
    left_output:Seq<u8>,left_completion:Completion,left_response:Seq<u8>,
    right_output:Seq<u8>,right_completion:Completion,right_response:Seq<u8>,maximum:usize)
    requires permitted_response(weights,shape,request,left_output,left_completion,left_response,maximum),
        permitted_response(weights,shape,request,right_output,right_completion,right_response,maximum),
        left_output.len()==right_output.len(),left_response[9]==right_response[9],
    ensures left_response==right_response,
{
    if left_response[9]==0 {
        match (left_completion,right_completion) {
            (Completion::Complete(ln),Completion::Complete(rn))=>{
                successful_body_unique(weights,shape,request.subrange(9,request.len() as int),
                    left_output,ln,right_output,rn);
                assert(left_response.subrange(10,left_response.len() as int)
                    ==right_response.subrange(10,right_response.len() as int));
            },
            _=>{ assert(false); },
        }
    } else {
        records::error_response_has_no_body(left_response,request.subrange(1,9),maximum);
        records::error_response_has_no_body(right_response,request.subrange(1,9),maximum);
    }
    assert(left_response.len()==right_response.len());
    assert forall|i:int| 0<=i<left_response.len() implies left_response[i]==right_response[i] by {
        if 1<=i<9 {
            assert(left_response[i]==request.subrange(1,9)[i-1]);
            assert(right_response[i]==request.subrange(1,9)[i-1]);
        } else if i>=10 {
            assert(left_response.subrange(10,left_response.len() as int)[i-10]==left_response[i]);
            assert(right_response.subrange(10,right_response.len() as int)[i-10]==right_response[i]);
        }
    }
    assert(left_response =~= right_response);
}
} // verus!

#[cfg(verus_keep_ghost)]
pub mod client_receipt;

#[cfg(verus_keep_ghost)]
pub mod startup;
