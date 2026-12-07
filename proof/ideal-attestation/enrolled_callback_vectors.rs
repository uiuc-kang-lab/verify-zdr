use confined_boundary::{composition::{encode_response,Handler},Gate,RequestDisposition};
use confined_inference::{qwen3,text,tokenizer};
use confined_producer::{enrolled_callback_port::{Callback,Enrollment},Producer};

struct Scratch {
    cache:Vec<u32>,template:Vec<u8>,prompt:Vec<u32>,generated:Vec<u32>,
    scratch:Vec<u32>,normalized:Vec<u8>,logits:Vec<f32>,
}
fn invoke<F:FnMut()->bool>(weights:&[u8],w:&mut Scratch,body:&[u8],out:usize,
    callback:Callback<F>,poison:u8)->(Vec<u8>,bool){
    w.generated.fill(poison as u32);w.logits.fill(poison as f32);
    let buffers=text::Buffers{template:&mut w.template,prompt_tokens:&mut w.prompt,generated_tokens:&mut w.generated,
        tokenizer_scratch:&mut w.scratch,normalized:&mut w.normalized,logits:&mut w.logits};
    let mut record=vec![poison;10+out];
    let mut p=Producer::new(weights,&mut w.cache,buffers,callback).unwrap();
    let c=p.invoke(body,&mut record[10..]);let missing=p.exhausted();
    let request=[&[1u8][..],b"true-ID!",body].concat();
    let mut gate=Gate::new();assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));assert!(gate.enter_handler());
    let len=encode_response(&mut gate,&mut record,&request,c);record.truncate(len);
    (record,missing)
}
fn main(){
    let weights=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let n=tokenizer::scratch_capacity(32768).unwrap();
    let mut w=Scratch{cache:vec![0;qwen3::LAYERS*2048*2*qwen3::KV_HEADS*qwen3::HEAD_DIM],
        template:vec![0;32768],prompt:vec![0;2048],generated:vec![0;1],scratch:vec![0;n],
        normalized:vec![0;n],logits:vec![0.0;qwen3::VOCAB]};
    let valid=[&b"ZNR1"[..],&1u32.to_be_bytes(),b"hello"].concat();
    let ordinary=vec![false;15];
    let mut early=vec![false;15];early[2]=true;early[8]=true;
    let mut after=ordinary.clone();after.push(true);
    let scenarios=[
        (&valid[..],&ordinary[..],32,15,0,false),(&valid,&early,32,3,2,false),
        (&valid,&ordinary[..2],32,3,2,true),(&valid,&ordinary[..14],32,15,2,true),
        (&valid,&after,32,15,0,false),(&valid,&ordinary,1,15,1,false),(&b"bad"[..],&[][..],32,0,1,false),
    ];
    for (body,schedule,out,expected_count,status,missing) in scenarios{
        let e=Enrollment::new((4,17),*b"true-ID!",schedule.to_vec());
        let (left,right)=e.pair::<fn()->bool,fn()->bool>();
        let x=invoke(&weights,&mut w,body,out,left,0x25);
        let y=invoke(&weights,&mut w,body,out,right,0xa2);
        assert_eq!(x,y);assert_eq!(x.1,missing);assert_eq!(x.0[9],status);
        if status==0 {assert_eq!(&x.0[10..],b"Hello");}else{assert_eq!(x.0.len(),10);}
        let mut i=0;let mut absent=false;
        let other=invoke(&weights,&mut w,body,out,Callback::Ordinary(||{
            let next=schedule.get(i).copied();i+=1;
            match next{Some(b)=>b,None=>{absent=true;true}}
        }),0xb4);
        assert_eq!(other.0,x.0);assert_eq!(i,expected_count);assert_eq!(absent,missing);
    }
    for (body,word,code) in [(&valid[..],vec![false,false],None),
        (&valid[..],vec![false,true],Some(2u8)),(&b"bad"[..],Vec::new(),Some(1u8))] {
        let e=Enrollment::new((4,17),*b"true-ID!",word);
        let callback=e.issue::<fn()->bool>();
        let buffers=text::Buffers{template:&mut w.template,prompt_tokens:&mut w.prompt,generated_tokens:&mut w.generated,
            tokenizer_scratch:&mut w.scratch,normalized:&mut w.normalized,logits:&mut w.logits};
        let mut p=Producer::new(&weights,&mut w.cache,buffers,callback).unwrap();
        let request=[&[1u8][..],b"true-ID!",body].concat();
        let mut gate=Gate::new();assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));assert!(gate.enter_handler());
        let record=confined_producer::enrolled_callback_port::guarded_record(&mut p,&mut gate,&request,32);
        assert_eq!(record.map(|r|{assert_eq!(r.len(),10);r[9]}),code);
        assert_eq!(p.exhausted(),code.is_none());
    }
    println!("7 shared-enrollment triples: exact and excess supply, early cancellation, missing third and fifteenth decisions, rendering and preflight rejection");
}
