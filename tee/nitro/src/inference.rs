//! All allocations here run inside the enclave. No model/secret mapping from host memory.
use crate::config::*;
use confined_inference::{qwen3,text,tokenizer};
use confined_boundary::{composition::Handler,Completion};
use confined_producer::Producer;
use confined_tee::channel::ServiceError;
use zeroize::Zeroizing;

/// Fixed public workspace, allocated before any application plaintext is opened.
/// The verified producer borrows it exclusively for one attested session.
pub struct Workspace {
    cache:Zeroizing<Vec<u32>>,
    generated:Zeroizing<Vec<u32>>,
    template:Zeroizing<Vec<u8>>,
    scratch:Zeroizing<Vec<u32>>,
    normalized:Zeroizing<Vec<u8>>,
    prompt:Zeroizing<Vec<u32>>,
    logits:Zeroizing<Vec<f32>>,
}
impl Workspace {
    pub fn new()->Result<Self,ServiceError> {
        let plan=qwen3::workspace_plan(CONTEXT,MAX_NEW_TOKENS,qwen3::KV_BYTES_F32+CONTEXT*4)
            .ok_or(ServiceError::Failed)?;
        let scratch_len=tokenizer::scratch_capacity(32768).map_err(|_|ServiceError::Failed)?;
        Ok(Self {
            cache:Zeroizing::new(vec![0;plan.output_start]),
            generated:Zeroizing::new(vec![0;MAX_NEW_TOKENS]),
            template:Zeroizing::new(vec![0;32768]),
            scratch:Zeroizing::new(vec![0;scratch_len]),
            normalized:Zeroizing::new(vec![0;scratch_len]),
            prompt:Zeroizing::new(vec![0;CONTEXT]),
            logits:Zeroizing::new(vec![0.0;qwen3::VOCAB]),
        })
    }
    pub fn producer<'a,F:FnMut()->bool>(&'a mut self,weights:&'a[u8],cancelled:F)
        ->Result<Producer<'a,F>,ServiceError> {
        Producer::new(weights,&mut self.cache,text::Buffers {
            template:&mut self.template,prompt_tokens:&mut self.prompt,
            generated_tokens:&mut self.generated,tokenizer_scratch:&mut self.scratch,
            normalized:&mut self.normalized,logits:&mut self.logits,
        },cancelled).map_err(|_|ServiceError::Failed)
    }
}

/// Local harness entry; production connects this same verified producer directly
/// to ServerSession::handle_producer instead of using a reported-result closure.
pub fn infer(weights:&[u8],request:&[u8],output:&mut[u8],cancelled:impl FnMut()->bool)
    ->Result<usize,ServiceError> {
    output.fill(0);
    let mut workspace=Workspace::new()?;
    let mut producer=workspace.producer(weights,cancelled)?;
    match producer.invoke(request,output) {
        Completion::Complete(n)=>Ok(n),Completion::Rejected=>Err(ServiceError::Rejected),
        Completion::Cancelled=>Err(ServiceError::Cancelled),Completion::Failed=>Err(ServiceError::Failed),
    }
}

/// Hash the exact compiled tokenizer tables, in a fixed named/length-delimited order.
pub fn tokenizer_digest() -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    hash.update(b"confined-nitro/tokenizer/v1\0");
    macro_rules! table {
        ($name:literal) => {{
            let data = include_bytes!(concat!("../../../models/tokenizer/", $name, ".bin"));
            hash.update(concat!($name, ".bin\0").as_bytes());
            hash.update((data.len() as u64).to_be_bytes());
            hash.update(data);
        }};
    }
    table!("byte_tokens");
    table!("bytes");
    table!("combining");
    table!("compositions");
    table!("decompositions");
    table!("letters");
    table!("merges");
    table!("numbers");
    table!("offsets");
    table!("spaces");
    hash.finalize().into()
}
