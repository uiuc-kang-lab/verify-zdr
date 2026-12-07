// Compiled in the scope of #305's pinned fixture with its finish calls routed
// through the tighter, vote-preserving wrapper.
fn horizon<const SIDE:u8>(limit:usize,rounds:usize,deny:bool){
    let script=Script{stop_at:2,repeat:true};
    let log=Rc::new(RefCell::new(Vec::new()));
    let port=Port::<SIDE>{log:log.clone(),silent_second:false};
    let mut issuer=Authority{deny_second:deny};
    let(r,t)=acquire::<u16,u8,Agent,_,_,_,Public>(3,1,&script,limit,&mut issuer,&mut Challenges::new(),
        port,(10..30).rev().collect());
    let bits=vec![false;rounds];
    let(vote,queue)=finish::<u16,u8,Agent,_,Authority>(r,limit,rounds,1,&bits,false);
    assert_eq!(vote,t.end==End::Terminal);
    let signed=signed_caps(3,1,limit as u64,rounds as u64);
    let order=[Input::InitiatorReceive,Input::InitiatorSend,Input::ResponderReceive,
        Input::ResponderSend,Input::InitiatorFirst,Input::ResponderFlight,Input::InitiatorFinish];
    let real=log.borrow();
    assert_eq!(queue.calls.len(),real.len());
    for (i,ch) in order.iter().enumerate(){
        let count=queue.calls.iter().filter(|call|call.channel==*ch).count();
        assert!((count as u64)<=signed[i]);
    }
    let expected=if limit==0{0}else if deny{4}else{5+usize::from(rounds>0)};
    assert_eq!(queue.calls.len(),expected);
    assert_eq!(queue.calls.iter().filter(|c|c.channel==Input::Start).count(),usize::from(limit>0));
    if !deny && limit==2 && rounds>0{
        let last=queue.calls.last().unwrap();
        assert_eq!(last.channel,Input::ResponderFlight);assert_eq!(last.context,0);
    }
}
fn main(){
    previous_vectors();
    for (k,r,deny) in [(0,0,false),(0,8,false),(2,0,false),(2,2,false),(2,2,true)] {
        horizon::<3>(k,r,deny);horizon::<7>(k,r,deny);
    }
    println!("38 whole-program executions checked across two typed ports; suffix-only traffic caps retain setup calls, terminal silence and refusal, and earlier responder slots");
}
