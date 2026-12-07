use interleaved::capture::{Op,Out};
type Capture = interleaved::driver::Driver<noise::Primitives,HashChoiceOnly,ExampleHandler,Pipe,ReturnedRaw,Watch,TestHash>;
type Address=(usize,usize);
struct ObservedRound {
    at:Address,
    signal:Vec<u8>,
    to_service:Vec<u8>,
    to_client:Vec<u8>,
    record:Option<Vec<u8>>,
}

fn hex(bytes:&[u8])->String {bytes.iter().map(|b|format!("{b:02x}")).collect()}
fn export_capture(name:&str,rows:&[ObservedRound],vote:Option<bool>,failed:Option<(&[u8],&[u8])>) {
    use std::fmt::Write;
    let mut text=String::new();
    for r in rows {
        let private=r.record.as_ref().map(|b|hex(b)).unwrap_or_else(||"-".into());
        writeln!(text,"row|{}|{}|{}|{}|{}|{}",r.at.0,r.at.1,hex(&r.signal),hex(&r.to_service),hex(&r.to_client),private).unwrap();
    }
    if let Some((client,server))=failed{writeln!(text,"uncovered|{}|{}",hex(client),hex(server)).unwrap();}
    writeln!(text,"vote|{}",match vote{Some(true)=>"1",Some(false)=>"0",None=>"?"}).unwrap();
    let path=format!("history-{name}.txt");
    if let Ok(previous)=std::fs::read_to_string(&path){assert_eq!(previous,text);}
    std::fs::write(path,text).unwrap();
}
fn capture(book:&mut Capture,address:Address,op:Op,signal:&[u8])->Out {book.run(address,op,signal)}
fn narrowed(rows:&[ObservedRound],at:Address,status:u8)->bool {
    rows.iter().any(|r|r.at==at && r.record.as_ref().is_some_and(|bytes|bytes.get(9)==Some(&status)))
}
fn capture_pair(stop:bool,fail:bool,wrong_generation:bool) {
    let tap=Rc::new(RefCell::new(Tap::new()));
    let (a,ab,ac,_)=returned_lane(19,7,1,tap.clone(),&[Step::Progress(1),Step::Progress(1)]);
    let (b,_,bc,_)=returned_lane(23,5,255,tap.clone(),&[Step::Interrupted,Step::Progress(3)]);
    ab.borrow_mut().fail_receipt=fail;
    let lanes=vec![a,b];let ka=(0,7);let kb=(1,5);
    let target=if wrong_generation{(0,8)}else{ka};
    let mut book=Capture::open(lanes,target,0);
    let mut rows=Vec::new();
    let mut calls=Vec::new();
    assert_eq!(book.observed(),Some(false));
    assert!(matches!(capture(&mut book,(1,4),Op::Raw,&[]),Out::Quiet));
    for (addr,id) in [(ka,19),(kb,23),(ka,19),(kb,23)] {
        let prior=tap.borrow().emitted(id,true).len();
        let result=match capture(&mut book,addr,Op::Raw,&[]){Out::Header(k)=>k,_=>panic!("missing return")};
        calls.push((addr,result,tap.borrow().emitted(id,true)[prior..].to_vec()));
        assert_eq!(book.observed(),None);
    }
    assert_eq!(calls.iter().map(|x|x.2.len()).collect::<Vec<_>>(),vec![1,0,1,3]);
    assert!(matches!(calls[1].1,Step::Interrupted));
    for (addr,id,signal) in [(ka,19,&[0u8][..]),(kb,23,&[0u8][..])] {
        let before=tap.borrow().ops.len();
        assert!(matches!(capture(&mut book,addr,Op::Install,signal),Out::Installed));
        assert_eq!(tap.borrow().ops.len(),before);
        let prior:Vec<_>=calls.iter().filter(|x|x.0==addr).flat_map(|x|x.2.iter().copied()).collect();
        assert_eq!(prior,tap.borrow().emitted(id,true));
        rows.push(ObservedRound{at:addr,signal:signal.to_vec(),to_service:prior,to_client:vec![],record:None});
        assert_eq!(book.observed(),if addr==ka {None}else{Some(narrowed(&rows,target,0))});
    }
    let before=tap.borrow().emitted(23,true).len();
    let rec=match capture(&mut book,kb,Op::Finish(false),&[0]){Out::Delivered(v)=>v,_=>panic!("B")};
    let signal=vec![u8::from(stop && rec[9]==0)];
    let server=tap.borrow().emitted(23,false);
    let client=tap.borrow().emitted(23,true)[before..].to_vec();
    assert_eq!(&client[client.len()-36..],frame(&digest(&server[4..])));
    rows.push(ObservedRound{at:kb,signal:vec![0],to_service:client,to_client:server,record:Some(rec)});
    let before=tap.borrow().emitted(19,true).len();
    let out=capture(&mut book,ka,Op::Finish(signal[0]==1),&signal);
    let client=tap.borrow().emitted(19,true)[before..].to_vec();
    let server=tap.borrow().emitted(19,false);
    if fail {
        assert!(matches!(out,Out::Incomplete));assert_eq!(book.observed(),None);
        assert_eq!(&client[client.len()-36..],frame(&digest(&server[4..])));
        export_capture("failed",&rows,book.observed(),Some((&client,&server)));
        let size=tap.borrow().ops.len();
        assert!(matches!(capture(&mut book,ka,Op::Raw,b"late"),Out::Quiet));
        assert_eq!(tap.borrow().ops.len(),size);
    } else {
        let record=match out {Out::Stopped=>{assert!(stop && client.is_empty() && server.is_empty());None},
            Out::Delivered(v)=>{assert!(!stop);assert_eq!(&client[client.len()-36..],frame(&digest(&server[4..])));Some(v)},
            _=>panic!("A")};
        rows.push(ObservedRound{at:ka,signal:signal.clone(),to_service:client,to_client:server,record});
        assert_eq!(book.observed(),Some(narrowed(&rows,target,0)));
        assert_eq!(book.observed(),Some(!stop && !wrong_generation));
        export_capture(if stop{"stopped"}else if wrong_generation{"stale-test"}else{"completed"},&rows,book.observed(),None);
        assert_eq!(rows.last().unwrap().signal,signal);
        assert_eq!(rows[0].to_service.len(),2);assert_eq!(rows[1].to_service.len(),3);
        assert!(rows[0].to_client.is_empty() && rows[1].to_client.is_empty());
    }
    assert_eq!(*ac.borrow(),usize::from(!stop));assert_eq!(*bc.borrow(),1);
}
fn terminal_capture(){
    for outcome in [Step::Progress(0),Step::Failed]{
        let tap=Rc::new(RefCell::new(Tap::new()));
        let (a,_,_,_)=returned_lane(19,7,1,tap,&[Step::Progress(1),outcome]);
        let lanes=vec![a];let mut book=Capture::open(lanes,(0,7),0);
        assert!(matches!(capture(&mut book,(0,7),Op::Raw,&[]),Out::Header(Step::Progress(1))));
        assert!(matches!(capture(&mut book,(0,7),Op::Raw,&[]),Out::Header(_)));
        assert_eq!(book.observed(),None);
        assert!(matches!(capture(&mut book,(0,7),Op::Install,&[]),Out::Quiet));
    }
}
fn capture_vectors(){
    capture_pair(false,false,false);capture_pair(true,false,false);
    capture_pair(false,false,true);capture_pair(false,true,false);
    terminal_capture();
}
