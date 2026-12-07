// Linked into the predecessor's local, approved dummy-wire fixture.
// Independent producer state is initialized on a separately authenticated file.
fn source_record(
    weights:&confined_boundary::artifact_loader::Authenticated<Owned>,
    cache:&mut [u32],id:&[u8;8],body:&[u8],cancel:bool,
)->Vec<u8>{
    use confined_boundary::{composition::{Handler,encode_response},Gate,RequestDisposition};
    let scratch_len=confined_inference::tokenizer::scratch_capacity(32768).unwrap();
    let mut template=vec![0u8;32768];let mut prompt=vec![0u32;2048];
    let mut generated=vec![0u32;256];let mut scratch=vec![0u32;scratch_len];
    let mut normalized=vec![0u8;scratch_len];let mut logits=vec![0.0;confined_inference::qwen3::VOCAB];
    let buffers=Buffers{template:&mut template,prompt_tokens:&mut prompt,generated_tokens:&mut generated,
        tokenizer_scratch:&mut scratch,normalized:&mut normalized,logits:&mut logits};
    let mut producer=confined_producer::Producer::from_authenticated(weights,cache,buffers,||cancel).unwrap();
    let request=[&[1u8][..],id,body].concat();
    let mut record=vec![0u8;61440+10];
    let mut gate=Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(gate.enter_handler());
    let outcome=producer.invoke(body,&mut record[10..]);
    let count=encode_response(&mut gate,&mut record,&request,outcome);
    record.truncate(count);
    record
}
