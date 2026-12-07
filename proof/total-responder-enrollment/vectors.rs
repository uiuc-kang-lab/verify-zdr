// Appended to the original two-identity Rust fixture; its imports and primitive adapter are reused.
use core_proof::{enrollment, generated_commit::Start, literal_decoder::{Book,ByteStop,Outcome as Observed,Row},
    ring_driver::Retained, stopped_public_observer::{Item,Transfer}};

fn transfer(dest:u8,bytes:&[u8])->Transfer {
    Transfer{kind:1,phase:1,source:0,destination:dest,bytes:bytes.to_vec()}
}
fn mark()->Item<Transfer>{
    Item{token:Transfer{kind:0,phase:1,source:0,destination:1,bytes:vec![0x42]},terminal:false}
}
fn main(){
    reference_fixture();
    let args:Vec<_>=std::env::args().skip(1).collect();
    let [a,s,e,b]=std::array::from_fn(|i|unhex(&args[i]));
    let dest:u8=args[5].parse().unwrap();
    let route=Route{id:dest as usize,to_service:false};
    let mut p=engine(a);
    let secret=p.import(&s);
    let peer=p.public(&secret);
    let mut first=[0;48];
    noise_nk::initiate(p,&peer,&b,&mut first).unwrap();
    let header=[0,0,0,48];
    let counts=[1usize,2,4];
    let token=|n:usize|(1u32<<25)|(1u32<<22)|((dest as u32)<<16)|(n as u32);
    let book=Book{rows:counts.into_iter().map(|n|Row{
        past:vec![mark()],need:token(n),value:transfer(dest,&header[..n]),
    }).collect()};
    let draws=[0,1,2,3,u32::MAX as u128,1u128<<32,(1u128<<96)+2,u128::MAX];
    let mut outcomes=Vec::new();let mut rejected32=0;
    for total in [1u32,3,17,1u32<<31,(1u32<<31)+1,u32::MAX] {
        let part=total/3;
        let masses=[part,part,total-2*part];
        let driver=Driver{total,bound:3,levels:vec![counts.iter().zip(masses).map(|(n,w)|
            Band{child:1,width:w,token:token(*n),terminal:false,present:true}).collect()]};
        for draw in draws {
            for flip in [false,true] {
                let (ticket,setup)=enrollment::install(&driver,draw,s,e,b,route,dest);
                let rule=ByteStop{limit:2,at:0,offset:0,byte:0};
                let prior=[mark()];
                let mut gate=Retained::resume(ByteStop{limit:2,at:0,offset:0,byte:0},&prior);
                let Start::Live(mut writer)=enrollment::receive(setup,&mut engine(a),&gate,&first)
                    else {panic!("positive table and valid Noise first must start");};
                let Observed::Answer(history,_)=ticket.observe(&book,&prior,&rule,&[flip])
                    else {panic!("byte-bearing observer rejected");};
                let rank=(draw%(total as u128)) as u32;
                let i=if flip{total-1-rank}else{rank};
                let n=if i<part{1}else if i<2*part{2}else{4};
                assert!(!history.missing && history.seen.len()==2);
                assert_eq!(history.seen[0].token.bytes,[0x42]);
                assert_eq!(history.seen[1].token.bytes,header[..n]);
                let mut lane=Lane::new(route,vec![0;4]);
                assert_eq!(writer.tick(&mut lane,&gate,flip,Ghost::assume_new()),Result::Committed(n));
                issue(&mut lane,route,n);
                let mut bytes=[0;4];
                assert!(generated_commit::read(&writer,&mut lane,&mut gate,n,&mut bytes,
                    Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new()));
                assert_eq!(history.seen[1].token.bytes,bytes[..n]);
                assert_eq!(writer.tick(&mut lane,&gate,!flip,Ghost::assume_new()),Result::Stopped);
                outcomes.push(n as u8);
                if (draw as u32) as u64>=(1u64<<32)/total as u64*total as u64{rejected32+=1;}
            }
        }
    }
    let zero=Driver{levels:vec![],bound:0,total:0};
    let positive=table(dest,&[1]);
    for driver in [&zero,&positive]{
        let t=enrollment::Ticket::new(driver,u128::MAX);
        let open=ByteGate::new(0,false,false);
        let stopped=ByteGate::new(0,false,true);
        assert!(matches!(enrollment::receive(t.prepare(s,e,b,route,dest),&mut engine(a),&stopped,&first[..47]),Start::Stopped));
        assert!(matches!(enrollment::receive(t.prepare(s,e,b,route,dest),&mut engine(a),&open,&first[..47]),Start::NoFlight));
        if driver.total==0{
            assert!(matches!(enrollment::receive(t.prepare(s,e,b,route,dest),&mut engine(a),&open,&first),Start::NoRank));
            let rule=ByteStop{limit:1,at:0,offset:0,byte:0};
            match t.observe(&book,&[mark()],&rule,&[true]){
                Observed::Rejected(h)=>assert_eq!(h[0].token.bytes,[0x42]),
                _=>panic!("zero mass lost rejection"),
            }
        }
    }
    // One reader can stop on its supplied history before any setup work.
    let gate=Retained::resume(ByteStop{limit:1,at:0,offset:0,byte:0},&[mark()]);
    let t=enrollment::Ticket::new(&positive,u128::MAX);
    assert!(matches!(enrollment::receive(t.prepare(s,e,b,route,dest),&mut engine(a),&gate,&first),Start::Stopped));
    println!("widths {}",hex(&outcomes));
    println!("original_refusals {rejected32}");
}
