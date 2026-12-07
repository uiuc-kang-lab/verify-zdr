use confined_inference::decoder::Decoder;
use confined_inference::generation::{Completion,GenerationError,Options,StopReason};
use confined_inference::generation_verified::{generate,generate_counted};
use confined_inference::qwen3::VOCAB;
use vstd::prelude::*;

verus! {
fn measured<F:FnMut()->bool>(d:&mut Decoder,p:&[u32],out:&mut[u32],logits:&mut[f32],o:Options,f:F)
    -> Result<Completion,GenerationError>
{
    let mut trace=Ghost(Seq::<bool>::empty());
    generate_counted(d,p,out,logits,o,f,&mut trace)
}
}

fn exercise(weights:&[u8], capacity:usize, prompt:&[u32], budget:usize, cancel:usize, counted:bool)
    ->(Result<Completion,GenerationError>,usize,Vec<u32>) {
    let mut cache=vec![0;capacity*57344];
    let mut decoder=Decoder::from_bf16_bytes(weights,&mut cache,capacity).unwrap();
    let mut output=vec![u32::MAX;budget];
    let mut logits=vec![1.0f32;VOCAB];
    let mut calls=0;
    let poll=|| {calls+=1; calls==cancel};
    let options=Options{max_new_tokens:budget};
    let result=if counted {measured(&mut decoder,prompt,&mut output,&mut logits,options,poll)}
        else {generate(&mut decoder,prompt,&mut output,&mut logits,options,poll)};
    assert!(logits.iter().all(|v| v.to_bits()==0));
    (result,calls,output)
}

fn main() {
    let weights=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    for (label,capacity,prompt,budget,at,expected) in [
        ("empty",2,&[][..],1,999,0), ("zero_budget",2,&[1][..],0,999,1),
        ("full_context",1,&[1][..],1,999,1), ("first_poll",2,&[1][..],1,1,1),
        ("before_prefill",2,&[1][..],1,2,2), ("before_selection",2,&[1][..],1,3,3),
        ("one_token",2,&[1][..],1,999,3), ("after_emission",3,&[1][..],2,4,4)] {
        let original=exercise(&weights,capacity,prompt,budget,at,false);
        let counted=exercise(&weights,capacity,prompt,budget,at,true);
        assert_eq!(original,counted,"{label}");
        let (result,calls,output)=counted;
        assert_eq!(calls,expected,"{label}");
        if at<=expected {
            assert_eq!(result.unwrap(),Completion{generated:0,stop_reason:StopReason::Cancelled});
            assert!(output.iter().all(|v| *v==0));
        } else if label=="empty" {
            assert_eq!(result,Err(GenerationError::EmptyPrompt));
        } else {
            assert_eq!(result.unwrap().generated,usize::from(label=="one_token"));
        }
        println!("{label} {calls}");
    }
}
