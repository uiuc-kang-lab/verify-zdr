// The closure computes a decision when the real producer polls it.
use confined_boundary::{composition::{encode_response,Handler},Completion,Gate,RequestDisposition};
use confined_inference::{qwen3,text,tokenizer};
use confined_producer::Producer;

struct Scratch {
    cache:Vec<u32>,template:Vec<u8>,prompt:Vec<u32>,generated:Vec<u32>,
    scratch:Vec<u32>,normalized:Vec<u8>,logits:Vec<f32>,
}

fn invoke(model:&[u8],work:&mut Scratch,body:&[u8],cancel_at:Option<usize>,
          output_cap:usize,generated_cap:usize,poison:u8)->(Vec<u8>,Vec<bool>){
    work.prompt.fill(poison as u32);
    work.generated.fill(poison as u32);
    work.logits.fill(poison as f32);
    let buffers=text::Buffers{template:&mut work.template,prompt_tokens:&mut work.prompt,
        generated_tokens:&mut work.generated[..generated_cap],tokenizer_scratch:&mut work.scratch,
        normalized:&mut work.normalized,logits:&mut work.logits};
    let mut seen=Vec::new();
    let mut record=vec![poison;10+output_cap];
    let mut gate=Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(gate.enter_handler());
    let completion={
        let mut producer=Producer::new(model,&mut work.cache,buffers,||{
            let decision=cancel_at==Some(seen.len()+1);
            seen.push(decision);
            decision
        }).unwrap();
        producer.invoke(body,&mut record[10..])
    };
    let request=[&[1u8][..],b"true-ID!",body].concat();
    let status=match &completion{
        Completion::Complete(_)=>0,Completion::Rejected=>1,Completion::Cancelled=>2,Completion::Failed=>3,
    };
    let len=encode_response(&mut gate,&mut record,&request,completion);
    record.truncate(len);
    assert_eq!(record[9],status);
    (record,seen)
}

fn main(){
    let weights=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let n=tokenizer::scratch_capacity(32768).unwrap();
    let mut work=Scratch{cache:vec![0;qwen3::LAYERS*2048*2*qwen3::KV_HEADS*qwen3::HEAD_DIM],
        template:vec![0;32768],prompt:vec![0;2048],generated:vec![0;256],scratch:vec![0;n],
        normalized:vec![0;n],logits:vec![0.0;qwen3::VOCAB]};
    let valid=[&b"ZNR1"[..],&1u32.to_be_bytes(),b"hello"].concat();
    let mut compare=|body:&[u8],when,out,gen|{
        let a=invoke(&weights,&mut work,body,when,out,gen,0x52);
        let b=invoke(&weights,&mut work,body,when,out,gen,0x96);
        assert_eq!(a,b);
        a
    };
    let ok=compare(&valid,None,32,1);
    assert_eq!(ok.0,[&[2u8][..],b"true-ID!",&[0],b"Hello"].concat());
    assert_eq!(ok.1,vec![false;15]);
    let cap=compare(&valid,None,1,1);
    assert_eq!(cap.0,[&[2u8][..],b"true-ID!",&[1]].concat());
    assert_eq!(cap.1,ok.1);
    for after in [1,7,15]{
        let (record,seen)=compare(&valid,Some(after),32,1);
        assert_eq!(record,[&[2u8][..],b"true-ID!",&[2]].concat());
        assert_eq!(seen,[&vec![false;after-1][..],&[true]].concat());
    }
    assert_eq!(compare(&valid,Some(16),32,1),ok);
    for (body,gen) in [(&b"bad"[..],1),(&valid[..],0)]{
        let (record,seen)=compare(body,Some(1),32,gen);
        assert_eq!(record,cap.0);
        assert!(seen.is_empty());
    }
    println!("8 independent closure pairs: Hello in 15 polls, online cancellation on polls 1/7/15, rejection after 15 or zero polls");
}
