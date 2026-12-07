use application_scheduler::private_ports::{with_private_ports,ideal_port_events::{Delivered,shared_port_history::Registry}};
type PortHub<'a>=Registry<'a,SnowGame,Cofactor,Sha,noise::Primitives,Personal>;
// PUBLIC_HELPERS
#[derive(Clone,Copy,PartialEq)]
enum Mode {Both, RetireBeforeFlush, DropAtConnect, Unmatched}
fn execute(mode:Mode) {
    with_private_ports(|factory| {
        let mut pool=Pool::new();
        let (mut r,registrar):(PortHub<'_>,_)=Registry::bind(factory,bootstrap(&mut pool,&[1,0],false));
        let same_id=[0u8;8];
        let a=r.connect(&registrar,&mut pool,1,0,Personal(29),same_id,8,8).unwrap();
        let mut ac=Some(a.client);
        if mode==Mode::DropAtConnect {drop(ac.take().unwrap());}
        else {assert!(ac.as_ref().unwrap().submit(&mut r,&[29]));}
        assert!(r.connect(&registrar,&mut pool,1,1,Personal(7),same_id,8,8).is_none());
        let b=r.connect(&registrar,&mut pool,0,1,Personal(11),same_id,8,8).unwrap();
        assert_eq!((a.wire,b.wire),(0,1));
        assert!(!b.client.submit(&mut r,&[0;9]));
        assert!(b.client.submit(&mut r,&[11]));
        assert!(!b.client.submit(&mut r,&[29]));
        if mode==Mode::DropAtConnect {
            single(&mut r,b.wire,Side::Client,Side::Server);
            r.serve(&b.service,ReleaseMode::Record);
            single(&mut r,b.wire,Side::Server,Side::Client);
            r.public(b.wire).finish();
            single(&mut r,b.wire,Side::Client,Side::Server);
            let Some(Delivered::Qualified(v))=b.client.deliver(&mut r) else{panic!("peer after drop")};
            assert_eq!(&v.record[10..],&[11]);return;
        }
        let req=send_both(&mut r,Side::Client);
        for i in [1,0]{flush(&mut r,i,Side::Client,true);}
        read_both(&mut r,Side::Server,&req);
        r.serve(&b.service,if mode==Mode::Unmatched{ReleaseMode::Length}else{ReleaseMode::Record});
        r.serve(&a.service,ReleaseMode::Record);
        let res=send_both(&mut r,Side::Server);
        for i in [1,0]{flush(&mut r,i,Side::Server,true);}
        read_both(&mut r,Side::Client,&res);
        for i in [0,1]{r.public(i).finish();}
        assert!(b.client.deliver(&mut r).is_none() && ac.as_ref().unwrap().deliver(&mut r).is_none());
        let _receipts=send_both(&mut r,Side::Client);
        if mode==Mode::RetireBeforeFlush{assert!(ac.take().unwrap().retire(&mut r));}
        flush(&mut r,1,Side::Client,true);
        match b.client.deliver(&mut r).unwrap(){
            Delivered::Qualified(p)=>{assert!(mode!=Mode::Unmatched);assert_eq!(&p.record[1..9],&same_id);assert_eq!(&p.record[10..],&[11]);},
            Delivered::Unmatched(p)=>{assert!(mode==Mode::Unmatched);assert_eq!(&p.record[1..9],&same_id);assert_ne!(&p.record[10..],&[11]);}
        }
        assert!(b.client.deliver(&mut r).is_none());
        assert!(b.client.retire(&mut r));
        flush(&mut r,0,Side::Client,true);
        if let Some(owner)=ac{
            let Some(Delivered::Qualified(p))=owner.deliver(&mut r) else{panic!("different owner lost")};
            assert_eq!(&p.record[1..9],&same_id);assert_eq!(&p.record[10..],&[29]);assert!(owner.retire(&mut r));
        }
    });
}
fn single(r:&mut PortHub<'_>,k:usize,from:Side,to:Side){
    let mut packet=Vec::new();
    while send_piece(r,k,from,&mut packet){}
    flush(r,k,from,true);
    let mut offset=0;
    while let Some(n)=r.public(k).next(to,false) {
        let end=offset+n.min(3);
        assert!(matches!(r.public(k).wire(to,Event::Read(Transfer::Progress(&packet[offset..end]))),(Outcome::Applied(true),None)));
        offset=end;
    }
    assert_eq!(offset,packet.len());
}
fn main(){
    for mode in [Mode::Both,Mode::RetireBeforeFlush,Mode::DropAtConnect,Mode::Unmatched]{execute(mode);}
    println!("four same-ID two-owner schedules; distinct requests and outputs, pending retirement, Rust drop, unmatched delivery and completed retirement");
}
