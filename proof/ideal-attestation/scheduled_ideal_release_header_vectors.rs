// Included after the pinned erased scheduler setup and driving helpers.
fn setup_responses()->Machine{
    let (mut s,_)=configured(&[1,0]);
    let q=first_wire(&mut s,0,true);let p=first_wire(&mut s,1,true);
    first_read(&mut s,0,&p,true);first_read(&mut s,1,&q,true);
    let p=drain(&mut s,Server,0,true);let q=drain(&mut s,Server,1,true);
    body(&mut s,Client,1,&p);body(&mut s,Client,0,&q);
    for (client,ctx,n) in [(1,0,10),(0,1,15)]{
        applied(&mut s,Client,client,Event::SendLength(17),true);
        let req=drain(&mut s,Client,client,true);body(&mut s,Server,ctx,&req);
        applied(&mut s,Server,ctx,Event::SendLength(n),true);
    }
    s
}
fn main(){
    use confined_producer::scheduled_ideal_release::with_source;
    with_source(setup_responses(),|mut board,mut source|{
        let a=source.enroll(&mut board,1,101).unwrap();let b=source.enroll(&mut board,0,102).unwrap();
        assert!(source.write(&mut board,b,Transfer::Interrupted).1.is_none());
        assert!(source.write(&mut board,a,Transfer::Progress(3)).1.is_none());
        assert!(source.write(&mut board,b,Transfer::Progress(2)).1.is_none());
        assert!(source.write(&mut board,a,Transfer::Interrupted).1.is_none());
        let (out,permit)=source.write(&mut board,a,Transfer::Progress(1));
        assert!(matches!(out,Outcome::Bytes(bytes) if bytes==[26]));
        assert_eq!(permit.unwrap().public_body(),0);
        assert!(source.write(&mut board,a,Transfer::Progress(1)).1.is_none());
        let (_,p)=source.write(&mut board,b,Transfer::Progress(2));assert_eq!(p.unwrap().public_body(),5);
        assert!(source.write(&mut board,b,Transfer::Progress(3)).1.is_none());
        assert!(!board.cancel(a,101));
    });
    with_source(setup_responses(),|mut board,mut source|{
        let a=source.enroll(&mut board,1,201).unwrap();let b=source.enroll(&mut board,0,202).unwrap();
        assert!(!board.cancel(a,202));assert!(board.cancel(b,202));assert!(!board.cancel(b,202));
        assert!(source.write(&mut board,b,Transfer::Progress(4)).1.is_none());
        assert!(source.write(&mut board,a,Transfer::Progress(2)).1.is_none());
        assert!(source.write(&mut board,a,Transfer::Stopped).1.is_none());
        assert!(source.write(&mut board,a,Transfer::Progress(2)).1.is_none());
    });
    println!("two interleaved source response writers: partial headers and interruptions suppressed; exact fourth-byte release, retry, wrong worker, cancellation and truncation checked");
}
