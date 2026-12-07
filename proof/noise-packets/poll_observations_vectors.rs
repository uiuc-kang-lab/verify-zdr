// Staged after the predecessor's digest, fixture AEAD, oracle and scratch types.
use public_external::poll_observations::{Book,Current,Inbox,Observation,ResultClass,Route,Seen,Token,VisibleReturn,with_observations};
use public_external::ObservedEpoch;
use std::collections::VecDeque;
use std::io::{BufRead,BufReader};

fn epochs()->[ExternalReady;2]{
    let mut s=Scheduler::<Game,Identity,Sha256>::new(Game,2,0);
    assert!(matches!(s.setup(Command::Ask(Input::Start,0)),Action::Forward(_)));
    assert_eq!(s.setup(Command::Feedback(Input::Start,0,Feedback::Output)),Action::Recorded);
    let mut epochs=vec![];
    for context in 0..2 {
        assert_eq!(s.setup(Command::Epoch),Action::Enrolled(context));
        for input in [Input::Context,Input::Prologue]{
            assert!(matches!(s.setup(Command::Ask(input,context)),Action::Forward(_)));
            assert_eq!(s.setup(Command::Feedback(input,context,Feedback::Output)),Action::Recorded);
        }
        assert!(s.open_responder(context));assert!(s.read_first(context,FirstTransfer::Progress(&48u32.to_be_bytes())));
        assert!(s.read_first(context,FirstTransfer::Progress(&[0x24;48])));
        let mut cut=MissCut::capture(s,Assignment{context});let mut bytes=vec![];
        for n in [4,48]{bytes.extend(cut.write(Transfer::Progress(n)));}assert_eq!(bytes,frame(&[0x35;48]));
        let (next,ready)=cut.flush(true);s=next;epochs.push(ready.unwrap());
    }
    epochs.try_into().ok().unwrap()
}

struct Live<'io,'brand> {
    board:&'io mut Book<'brand>, queues:&'io mut Inbox<'brand>, routes:[Route;2],
    input:&'io mut BufReader<std::io::Stdin>,
}
impl<'brand> Current<'brand> for Live<'_,'brand>{
    fn now(&mut self,route:Route,ordinal:usize)->Option<Token<'brand>>{
        if let Some(t)=self.queues.claim(route,ordinal){return Some(t);}
        println!("NEED {} {}",route.row,ordinal);std::io::stdout().flush().unwrap();
        let mut line=String::new();self.input.read_line(&mut line).unwrap();
        let n=line.trim().parse::<usize>().unwrap();
        for _ in 0..n{
            line.clear();self.input.read_line(&mut line).unwrap();
            let v:Vec<usize>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
            let [row,index,result,bit]:[usize;4]=v.try_into().unwrap();let route=self.routes[row];
            assert!(self.board.observe(Observation{route,ordinal:index,event:Seen::Enter}).is_none());
            let v=VisibleReturn{result:match result {0=>ResultClass::Zero,1=>ResultClass::One,2=>ResultClass::Error,_=>panic!("bad class")},cancellation:bit==1};
            let receipt=self.board.observe(Observation{route,ordinal:index,event:Seen::Return(v)}).unwrap();
            self.queues.deposit(receipt);
        }
        self.queues.claim(route,ordinal)
    }
}
fn compute<'a,S:Current<'a>>(mut e:ObservedEpoch<'a>,source:S,model:&PublicModel<Sha256>,s:&mut Scratch,id:[u8;8],released:bool){
    let request=[&[1][..],&id,b"ZNR1",&1u32.to_be_bytes(),b"hello"].concat();
    let c=[request.as_slice(),&[0xa1;16]].concat();let wire=frame(&c);let mut off=0;
    while let ReadStatus::Need(n)=e.status(){
        let end=off+n.min(6);assert!(e.receive(Transfer::Progress(&wire[off..end])));off=end;
    }
    let buffers=text::Buffers{template:&mut s.template,prompt_tokens:&mut s.prompt,generated_tokens:&mut s.generated,
        tokenizer_scratch:&mut s.scratch,normalized:&mut s.normalized,logits:&mut s.logits};
    let answer=e.answer_observed(TestAead,model,&mut s.cache,buffers,source);if !released{assert!(answer.is_none());return;}
    let mut out=answer.unwrap().into_writer();let mut bytes=vec![];
    while matches!(out.status(),WriteStatus::Pending){let n=out.pending().len().min(5);bytes.extend_from_slice(out.advance(Transfer::Progress(n)));}
    let sealed=[&[2][..],&id,&[2],&[0xb2;16]].concat();assert_eq!(bytes,frame(&sealed));
    let mut receipt=out.finish(true).unwrap();let wire=frame(&Sha256::digest(&sealed));let mut off=0;
    while let ReadStatus::Need(n)=receipt.status(){let end=off+n.min(7);assert!(receipt.read(Transfer::Progress(&wire[off..end])));off=end;}
    assert!(receipt.accept::<Sha256>());
}
struct Queue<'a>(VecDeque<Token<'a>>);
impl<'a> Current<'a> for Queue<'a>{fn now(&mut self,_:Route,_:usize)->Option<Token<'a>>{self.0.pop_front()}}
fn prefix_cases(model:&PublicModel<Sha256>,s:&mut Scratch){
    for case in 0..5 {
        with_observations(|factory|{
            let mut board=factory.book();let [a,b]=epochs();
            let epoch=a.register_poll_worker(&mut board,501);let foreign=b.register_poll_worker(&mut board,502);
            let r=if case==1{foreign.route()}else{epoch.route()};let mut q=VecDeque::new();
            let ev=|n,event|Observation{route:r,ordinal:n,event};
            assert!(board.observe(ev(0,Seen::Enter)).is_none());
            match case{
                0=>{},
                1=>q.push_back(board.observe(ev(0,Seen::Return(VisibleReturn{result:ResultClass::Zero,cancellation:false}))).unwrap()),
                2|3=>{
                    let first=board.observe(ev(0,Seen::Return(VisibleReturn{result:ResultClass::One,cancellation:false}))).unwrap();
                    assert!(board.observe(ev(1,Seen::Enter)).is_none());
                    let second=board.observe(ev(1,Seen::Return(VisibleReturn{result:ResultClass::Error,cancellation:true}))).unwrap();
                    if case==3{q.push_back(first);}q.push_back(second);
                },
                _=>{
                    assert!(board.observe(ev(0,Seen::Return(VisibleReturn{result:ResultClass::Error,cancellation:false}))).is_none());
                    assert!(board.observe(ev(0,Seen::Stop)).is_none());
                    assert!(board.observe(ev(0,Seen::Return(VisibleReturn{result:ResultClass::Error,cancellation:true}))).is_none());
                },
            }
            compute(epoch,Queue(q),model,s,*b"row-case",case==3);
        });
    }
}
fn main(){
    let weights=std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let model=PublicModel::<Sha256>::checked(&weights,from_hex(&std::env::args().nth(2).unwrap())).unwrap();
    let mut s=Scratch{cache:vec![0;28*2048*2048],template:vec![0;32768],prompt:vec![0;4096],generated:vec![0;256],
        scratch:vec![0;32768],normalized:vec![0;32768],logits:vec![0.0;qwen3::VOCAB]};
    with_observations(|factory|{
        let mut b=factory.book();let [a,c]=epochs();
        let first=a.register_poll_worker(&mut b,100);let second=c.register_poll_worker(&mut b,101);
        let routes=[first.route(),second.route()];assert_eq!((routes[0].context,routes[1].context),(0,1));
        let mut queues=Inbox::new();let mut input=BufReader::new(std::io::stdin());
        let unexpected=VisibleReturn{result:ResultClass::One,cancellation:true};
        assert!(b.observe(Observation{route:routes[0],ordinal:0,event:Seen::Return(unexpected)}).is_none());
        assert!(b.observe(Observation{route:Route{worker:101,..routes[0]},ordinal:0,event:Seen::Enter}).is_none());
        assert!(b.observe(Observation{route:routes[1],ordinal:1,event:Seen::Enter}).is_none());
        compute(first,Live{board:&mut b,queues:&mut queues,routes,input:&mut input},&model,&mut s,*b"client-a",true);
        assert_eq!(queues.len(),1);
        compute(second,Live{board:&mut b,queues:&mut queues,routes,input:&mut input},&model,&mut s,*b"client-b",true);
        assert_eq!(queues.len(),0);
        assert!(b.observe(Observation{route:routes[1],ordinal:3,event:Seen::Enter}).is_none());
        assert!(b.observe(Observation{route:routes[1],ordinal:3,event:Seen::Return(unexpected)}).is_none());
    });
    prefix_cases(&model,&mut s);
    println!("DONE distinct model records and receipts");
}
