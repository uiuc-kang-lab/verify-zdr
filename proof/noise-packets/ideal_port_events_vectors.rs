use application_scheduler::private_ports::{with_private_ports,ideal_port_events::{Delivered,Ledger}};
type PortHub<'a>=Ledger<'a,SnowGame,Cofactor,Sha,noise::Primitives,Personal>;
// PUBLIC_HELPERS
fn execute(wrong_output:bool,cut:usize) {
    with_private_ports(|factory| {
        let mut pool=Pool::new();
        let s=bootstrap(&mut pool,&[1,0],false);
        let (mut ledger,registrar):(PortHub<'_>,_)=Ledger::bind(factory,s);
        assert!(ledger.connect(&registrar,&mut pool,1,1,Personal(0),[0;8],8,8).is_none());
        let mut a=ledger.connect(&registrar,&mut pool,0,1,Personal(7),*b"honest-A",8,8).unwrap();
        let mut b=ledger.connect(&registrar,&mut pool,1,0,Personal(15),[0;8],8,8).unwrap();
        if cut==0 {return}
        assert!(a.client.deliver(&mut ledger).is_none());
        assert!(!a.client.submit(&mut ledger,&[1;9]));
        assert!(!a.client.submit(&mut ledger,&vec![1;61441]));
        assert!(b.client.submit(&mut ledger,&[15]));
        assert!(a.client.submit(&mut ledger,&[7]));
        assert!(!a.client.submit(&mut ledger,&[8]));
        if cut==1 {return}
        let req=send_both(&mut ledger,Side::Client);
        for i in [1,0] {flush(&mut ledger,i,Side::Client,true);}
        read_both(&mut ledger,Side::Server,&req);
        ledger.serve(&b.service,if wrong_output{ReleaseMode::Length}else{ReleaseMode::Record});
        ledger.serve(&a.service,ReleaseMode::Record);
        let res=send_both(&mut ledger,Side::Server);
        for i in [1,0] {flush(&mut ledger,i,Side::Server,true);}
        read_both(&mut ledger,Side::Client,&res);
        for i in [0,1] {ledger.public(i).finish();}
        assert!(a.client.deliver(&mut ledger).is_none() && b.client.deliver(&mut ledger).is_none());
        let _receipt=send_both(&mut ledger,Side::Client);
        if cut==2{
            flush(&mut ledger,0,Side::Client,false);
            assert!(a.client.deliver(&mut ledger).is_none());
            return
        }
        flush(&mut ledger,1,Side::Client,true);
        assert!(a.client.deliver(&mut ledger).is_none());
        match b.client.deliver(&mut ledger).unwrap(){
            Delivered::Qualified(p)=>{assert!(!wrong_output);assert_eq!(&p.record[10..],&[15]);},
            Delivered::Unmatched(p)=>{assert!(wrong_output);assert_eq!(p.status,0);assert_ne!(&p.record[10..],&[15]);},
        }
        assert!(b.client.deliver(&mut ledger).is_none());
        flush(&mut ledger,0,Side::Client,true);
        let Some(Delivered::Qualified(p))=a.client.deliver(&mut ledger) else{panic!("missing exact served output")};
        assert_eq!(&p.record[10..],&[7]);
        assert!(a.client.deliver(&mut ledger).is_none());
        assert!(!a.client.submit(&mut ledger,&[7]));
    })
}
fn main(){
    for cut in 0..=3 {execute(false,cut);}
    execute(true,3);
    println!("five two-owner schedules; stopped after connect, submit and failed flush; three handler-qualified returns; one authenticated but unmatched response");
}
