use public_external::addressed_callback::{Available,Live,Operator,Owner,Reader};
use public_external::addressed_callback_model::{run_one,Receipt};
use public_external::poll_observations::{with_observations,Observation,ResultClass,Route,Seen,VisibleReturn};
use confined_boundary::{composition::{Handler,encode_response},Gate,RequestDisposition};
use confined_inference::scheduled_external_polls::NextPoll;
use confined_producer::{enrolled_callback_port::Callback,Producer};
use std::cell::Cell;
use std::rc::Rc;

fn admitted()->Gate{
    let mut gate=Gate::new();assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));assert!(gate.enter_handler());gate
}
fn obs(r:Route,i:usize,event:Seen)->Observation{Observation{route:r,ordinal:i,event}}
fn events(r:Route,i:usize,stop:bool)->Vec<Observation>{
    vec![obs(r,i,Seen::Enter),obs(r,i,Seen::Return(VisibleReturn{result:ResultClass::One,cancellation:stop}))]
}
#[derive(Clone,Copy)]
enum Mode{Natural,Foreign(Route),Empty,Unfinished,Late}
struct Feed{mode:Mode,count:Rc<Cell<usize>>}
impl Available for Feed{
    fn available(&mut self,r:Route,i:usize)->Vec<Observation>{
        assert_eq!(self.count.get(),i);self.count.set(i+1);
        match self.mode{
            Mode::Natural=>events(r,i,false),
            Mode::Foreign(other)=>{
                let mut batch=vec![];
                if i<2{batch.extend(events(other,i,i==1));}
                if i==0{batch.push(obs(r,0,Seen::Return(VisibleReturn{result:ResultClass::Error,cancellation:false})));}
                batch.extend(events(r,i,i==2));batch
            },
            Mode::Empty=>vec![],Mode::Unfinished=>vec![obs(r,i,Seen::Enter)],
            Mode::Late=>vec![obs(r,i,Seen::Return(VisibleReturn{result:ResultClass::Error,cancellation:true}))],
        }
    }
}
fn buffers(s:&mut Scratch)->(&mut [u32],text::Buffers<'_>){
    (&mut s.cache,text::Buffers{template:&mut s.template,prompt_tokens:&mut s.prompt,generated_tokens:&mut s.generated,
        tokenizer_scratch:&mut s.scratch,normalized:&mut s.normalized,logits:&mut s.logits})
}
fn source<'a>(h:Operator<'a>,o:Owner<'a>,w:&[u8],s:&mut Scratch,mode:Mode,req:&[u8],n:usize)
    ->(Option<Vec<u8>>,Operator<'a>,Owner<'a>){
    let count=Rc::new(Cell::new(0));let (cache,buffers)=buffers(s);
    let (record,h,o)=run_one(h,o,Feed{mode,count:count.clone()},w,cache,buffers,&mut admitted(),req,32).unwrap();
    assert_eq!(count.get(),n);(record.into_record(),h,o)
}
fn ordinary<'a>(h:Operator<'a>,o:Owner<'a>,w:&[u8],s:&mut Scratch,req:&[u8],n:usize)
    ->(Option<Vec<u8>>,Operator<'a>,Owner<'a>){
    let count=Rc::new(Cell::new(0));let r=Reader::new(&o);let mut live=Live::new(h,o,r,Feed{mode:Mode::Empty,count:count.clone()});
    let mut missing=false;let mut rec=vec![0u8;42];
    let (cache,buffers)=buffers(s);
    let done={
        let mut p=Producer::new(w,cache,buffers,Callback::Ordinary(||match live.next(){Some(b)=>b,None=>{missing=true;true}})).unwrap();
        p.invoke(&req[9..],&mut rec[10..])
    };
    assert_eq!(count.get(),n);
    let out=if missing{None}else{let len=encode_response(&mut admitted(),&mut rec,req,done);rec.truncate(len);Some(rec)};
    let (h,o,_,_)=live.split();(out,h,o)
}
fn main(){
    let weights=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let len=tokenizer::scratch_capacity(32768).unwrap();
    let mut s=Scratch{cache:vec![0;qwen3::LAYERS*2048*2*qwen3::KV_HEADS*qwen3::HEAD_DIM],template:vec![0;32768],
        prompt:vec![0;2048],generated:vec![0;1],scratch:vec![0;len],normalized:vec![0;len],logits:vec![0.0;qwen3::VOCAB]};
    let req=[&[1u8][..],b"true-ID!",b"ZNR1",&1u32.to_be_bytes(),b"hello"].concat();
    let cancel=[&[2u8][..],b"true-ID!",&[2]].concat();
    with_observations(|f|{
        let [x,y]=epochs();let mut h=Operator::new(f);let a=h.register(x,73);let b=h.register(y,29);
        let (x,h,a)=source(h,a,&weights,&mut s,Mode::Foreign(b.route()),&req,3);
        let (y,h,a)=source(h,a,&weights,&mut s,Mode::Empty,&req,3);
        let (z,h,_)=ordinary(h,a,&weights,&mut s,&req,3);
        assert_eq!(x,Some(cancel.clone()));assert_eq!(x,y);assert_eq!(z,x);
        let (x,h,b)=source(h,b,&weights,&mut s,Mode::Empty,&req,2);
        let (y,h,b)=source(h,b,&weights,&mut s,Mode::Empty,&req,2);
        let (z,_,_)=ordinary(h,b,&weights,&mut s,&req,2);
        assert_eq!(x,Some(cancel.clone()));assert_eq!(x,y);assert_eq!(z,x);
    });
    with_observations(|f|{
        let [x,y]=epochs();let mut h=Operator::new(f);let a=h.register(x,73);let b=h.register(y,29);
        let (x,h,a)=source(h,a,&weights,&mut s,Mode::Unfinished,&req,1);assert!(x.is_none());
        let (y,mut h,_)=source(h,a,&weights,&mut s,Mode::Late,&req,1);assert_eq!(y,Some(cancel.clone()));
        let r=b.route();assert!(!h.observe(obs(r,0,Seen::Stop)));assert!(!h.observe(events(r,0,true)[0]));
        assert!(!h.observe(events(r,0,true)[1]));
        let (r,_,_)=source(h,b,&weights,&mut s,Mode::Empty,&req,1);assert!(r.is_none());
    });
    with_observations(|f|{
        let [x,_]=epochs();let mut h=Operator::new(f);let a=h.register(x,73);
        let (x,h,a)=source(h,a,&weights,&mut s,Mode::Natural,&req,15);
        let (y,h,a)=source(h,a,&weights,&mut s,Mode::Empty,&req,15);
        let (z,_,_)=ordinary(h,a,&weights,&mut s,&req,15);
        assert_eq!(x,Some([&[2u8][..],b"true-ID!",&[0],b"Hello"].concat()));assert_eq!(x,y);assert_eq!(z,x);
    });
    println!("addressed public polls: two interleaved workers with independent cursors, pending and late returns, stopped worker, and Hello in 15 observed polls");
}
