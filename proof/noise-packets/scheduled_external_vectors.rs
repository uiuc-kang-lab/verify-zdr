// Staged after the frozen release/flush, digest, AEAD and model allocation fixture.
use confined_inference::scheduled_external_polls::{NextPoll,Tape};
use std::{cell::RefCell,rc::Rc};
enum Mode<'a> { Recording(Tape<'a>),Adaptive }
struct Live<'a> { mode:Mode<'a>,seen:Rc<RefCell<Vec<Option<bool>>>> }
impl NextPoll for Live<'_> {
    fn next(&mut self)->Option<bool>{
        let decision=match &mut self.mode{
            Mode::Recording(t)=>t.read(),
            Mode::Adaptive=>Some(!self.seen.borrow().is_empty()),
        };
        self.seen.borrow_mut().push(decision);decision
    }
}
#[derive(PartialEq,Clone,Copy)]
enum Case { Complete, First, Second, Third, Adaptive, MissingFirst, MissingSecond, Rejected, InvalidTag, WrongReceipt }
fn run_scheduled(case:Case,model:&PublicModel<Sha256>,s:&mut Scratch,limit:&str){
    let (tape,expected_events,status):(Vec<bool>,Vec<Option<bool>>,Option<u8>)=match case{
        Case::Complete=>(vec![false,true],vec![Some(false)],Some(0)),
        Case::First|Case::WrongReceipt=>(vec![true,false],vec![Some(true)],Some(2)),
        Case::Second|Case::Adaptive=>(vec![false,true,false],vec![Some(false),Some(true)],Some(2)),
        Case::Third=>(vec![false,false,true,false],vec![Some(false),Some(false),Some(true)],Some(2)),
        Case::MissingFirst=>(vec![],vec![None],None),
        Case::MissingSecond=>(vec![false],vec![Some(false),None],None),
        Case::Rejected=>(vec![true],vec![],Some(1)),
        Case::InvalidTag=>(vec![true],vec![],None),
    };
    let log=Rc::new(RefCell::new(vec![]));
    let source=Live{mode:if case==Case::Adaptive{Mode::Adaptive}else{Mode::Recording(Tape::new(&tape))},seen:log.clone()};
    let body=match case {Case::Rejected=>&[0xff][..],Case::Complete=>limit.as_bytes(),_=>b"hello"};
    let request=[&[1][..],b"local-id",b"ZNR1",&1u32.to_be_bytes(),body].concat();
    let c=[request.as_slice(),&[if case==Case::InvalidTag{0xff}else{0xa1};16]].concat();
    let wire=frame(&c);let mut state=ready();let mut off=0;
    while let ReadStatus::Need(n)=state.read_status(){
        let end=off+n.min(211);assert!(state.read(Transfer::Progress(&wire[off..end])));off=end;
    }
    let buffers=text::Buffers{template:&mut s.template,prompt_tokens:&mut s.prompt,generated_tokens:&mut s.generated,
        tokenizer_scratch:&mut s.scratch,normalized:&mut s.normalized,logits:&mut s.logits};
    let out=state.answer_scheduled(TestAead,model,&mut s.cache,buffers,source);
    assert_eq!(*log.borrow(),expected_events);
    let Some(status)=status else{assert!(out.is_none());return;};
    let mut out=out.unwrap().into_writer();let mut response=vec![];
    while matches!(out.status(),WriteStatus::Pending){
        let n=out.pending().len().min(7);response.extend_from_slice(out.advance(Transfer::Progress(n)));
    }
    let sealed=[&[2][..],b"local-id",&[status],&[0xb2;16]].concat();
    assert_eq!(response,frame(&sealed));
    let mut receipt=out.finish(true).unwrap();let mut digest=Sha256::digest(&sealed);
    if case==Case::WrongReceipt{digest[0]^=1;}
    let wire=frame(&digest);let mut off=0;
    while let ReadStatus::Need(n)=receipt.status(){
        let end=off+n.min(6);assert!(receipt.read(Transfer::Progress(&wire[off..end])));off=end;
    }
    assert_eq!(receipt.accept::<Sha256>(),case!=Case::WrongReceipt);
}
fn main(){
    let path=std::env::args_os().nth(1).unwrap();
    let sha=from_hex(&std::env::args().nth(2).unwrap());
    let weights=std::fs::read(path).unwrap();
    let model=PublicModel::<Sha256>::checked(&weights,sha).unwrap();
    let mut s=Scratch{cache:vec![0;28*2048*2048],template:vec![0;32768],prompt:vec![0;4096],
        generated:vec![0;256],scratch:vec![0;32768],normalized:vec![0;32768],logits:vec![0.0;qwen3::VOCAB]};
    let limit=context_limit_prompt();
    for case in [Case::Complete,Case::First,Case::Second,Case::Third,Case::Adaptive,Case::MissingFirst,Case::MissingSecond,Case::Rejected,Case::InvalidTag,Case::WrongReceipt]{
        run_scheduled(case,&model,&mut s,&limit);
    }
    println!("10 ordered poll, completion, exhaustion, adaptive, rejection and receipt cases; cancellation at poll 3 after one decoder step");
}
