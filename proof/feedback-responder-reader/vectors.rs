// Reuse both ordinary predecessor fixtures and the original production primitive methods.
use core_proof::{feedback_comparison,feedback_reader::{LastByte,Open,Reply,Session}};
type Observer = Retained<ByteStop>;

fn observer(limit:usize)->Observer{
    Retained::resume(ByteStop{limit,at:0,offset:0,byte:0},&[mark()])
}
struct Seeds {source:[u8;32],peer:[u8;32],binding:[u8;32],first:[u8;48],dest:u8}
fn session<'a>(table:&'a Driver,seeds:&Seeds,key:[u8;32],g:&Observer,space:usize)->Session<'a>{
    let r=Route{id:seeds.dest as usize,to_service:false};
    let (_,cfg)=enrollment::install(table,0,seeds.source,key,seeds.binding,r,seeds.dest);
    match Session::begin(cfg,&mut engine(key),g,&seeds.first,r,vec![0;space]){
        Open::Ready(s)=>s,_=>panic!("expected source flight")
    }
}
fn capture(s:&Seeds,n:usize,split:bool)->String{
    let mut groups=Vec::new();
    if n>0{
        if split && n>1 { groups.extend([n/2,n-n/2]); }else{groups.push(n);}
    }
    let d=table(s.dest,&groups);let mut g=observer(600);
    let p=LastByte{marker:48,yes:52,no:52};
    let mut cur=session(&d,s,s.peer,&g,52);let mut scratch=[0xcd;52];
    // An outstanding genuine issue predates all writes in the second replay.
    // Its absence of a return adds no public item.
    if split{
        assert_eq!(cur.next(&mut g,&p,&mut scratch),Reply::Pending);
        assert_eq!(cur.request(),4);
        assert_eq!(g.items().len(),1);
    }
    for j in groups { assert_eq!(cur.write(&g,&p),Result::Committed(j)); }
    assert!(cur.peer_close(&g));
    let mut log=Vec::new();
    loop{
        let need=cur.request();
        let r=feedback_comparison::against(&mut cur,&mut g,&p,&mut scratch,
            Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new());
        match r{
            Reply::Data(k)=>{
                assert_eq!(g.items().last().unwrap().token.bytes,scratch[..k]);
                log.push(format!("{need}:{k}:{}",hex(&scratch[..k])));
            },
            Reply::Eof=>{log.push(format!("{need}:0:-"));
                assert!(g.items().last().unwrap().token.bytes.is_empty());
                assert_eq!(cur.next(&mut g,&p,&mut scratch),Reply::Finished);break;},
            Reply::Finished=>break,
            _=>panic!("unexpected open-stream state {r:?}")
        }
    }
    log.join(",")
}
fn continuation(s:&Seeds,initial:usize)->String{
    let groups=[initial,52-initial];let d=table(s.dest,&groups);
    let mut gate=observer(600);let feedback=LastByte{marker:48,yes:52,no:52};
    let mut session=session(&d,s,s.peer,&gate,52);let mut out=[0;52];let mut seen=0;
    let mut log=Vec::new();
    assert_eq!(session.write(&gate,&feedback),Result::Committed(initial));
    loop{
        let wanted=session.request();
        match session.next(&mut gate,&feedback,&mut out){
            Reply::Data(n)=>{seen+=n;log.push(format!("{wanted}:{n}:{}",hex(&out[..n])));},
            Reply::Pending=>{
                assert_eq!(seen,initial);log.push(format!("pending:{seen}:{wanted}"));
                if initial==2{
                    let size=gate.items().len();
                    assert_eq!(session.next(&mut gate,&feedback,&mut out),Reply::Pending);
                    assert_eq!(gate.items().len(),size);log.push(format!("pending:{seen}:{wanted}"));
                }
                assert_eq!(session.write(&gate,&feedback),Result::Committed(52-initial));
                assert!(session.peer_close(&gate));
            },
            Reply::Finished=>break,
            _=>panic!("unexpected end in open continuation")
        }
    }
    assert_eq!(seen,52);log.join(",")
}
fn branch_table(dest:u8)->Driver{
    let b=|w,child,n|Band{width:w,child,token:(1<<25)|(1<<22)|((dest as u32)<<16)|n,terminal:false,present:true};
    Driver{total:2,bound:2,levels:vec![vec![b(2,1,4)],vec![b(1,2,2),b(1,2,5)]]}
}
fn mixed(s:&Seeds,alternate:[u8;32],cap:u8)->String{
    let d=branch_table(s.dest);let mut ga=observer(600);let mut gb=observer(600);
    let p=LastByte{marker:48,yes:cap,no:52};
    let mut a=session(&d,s,s.peer,&ga,8);let mut b=session(&d,s,alternate,&gb,8);
    let mut x=[0;52];let mut y=[0;52];
    assert_eq!(a.write(&ga,&p),Result::Committed(4));
    assert_eq!(b.write(&gb,&p),Result::Committed(4));
    assert_eq!(a.write(&ga,&p),Result::Committed(2)); // Before the header return.
    let hdr=feedback_comparison::pair(&mut a,&mut b,&mut ga,&mut gb,&p,&mut x,&mut y);
    assert_eq!(hdr,(Reply::Data(4),Reply::Data(4)));
    assert_eq!(&x[..4],&[0,0,0,48]);assert_eq!(x[..4],y[..4]);
    assert_eq!(b.write(&gb,&p),Result::Committed(5)); // Same source table, new visible history.
    let (Reply::Data(j),Reply::Data(k))=
        feedback_comparison::pair(&mut a,&mut b,&mut ga,&mut gb,&p,&mut x,&mut y) else{panic!("missing body");};
    format!("{j}:{k}:{}:{}",hex(&x[..j]),hex(&y[..k]))
}
fn main(){
    rank_fixture();
    let args:Vec<_>=std::env::args().skip(1).collect();
    let [a,s,e,b,other]=std::array::from_fn(|i|unhex(&args[i]));
    let mut p=engine(a);let secret=p.import(&s);let peer=p.public(&secret);
    let mut first=[0;48];noise_nk::initiate(p,&peer,&b,&mut first).unwrap();
    let seed=Seeds{source:s,peer:e,binding:b,first,dest:args[5].parse().unwrap()};
    let mut mat=Vec::new();
    for n in 0..=52{
        let whole=capture(&seed,n,false);let split=capture(&seed,n,true);
        assert_eq!(whole,split);mat.push(whole);
    }
    println!("recv_matrix {}",mat.join("|"));
    println!("stagger_2 {}",continuation(&seed,2));
    println!("stagger_17 {}",continuation(&seed,17));
    println!("match_body {}",mixed(&seed,e,2));
    println!("schedule_mismatch {}",mixed(&seed,e,3));
    println!("payload_mismatch {}",mixed(&seed,other,2));
    // A real stopped return blocks later writes, reads and the simulated peer-close.
    let d=table(seed.dest,&[4,48]);let mut g=observer(2);let mut m=session(&d,&seed,e,&g,52);
    let policy=LastByte{marker:48,yes:1,no:52};let mut buf=[0;52];
    assert_eq!(m.write(&g,&policy),Result::Committed(4));
    assert_eq!(m.next(&mut g,&policy,&mut buf),Reply::Data(4));
    assert_eq!(m.write(&g,&policy),Result::Stopped);
    assert_eq!(m.next(&mut g,&policy,&mut buf),Reply::Stopped);
    assert!(!m.peer_close(&g));
    assert_eq!(g.items().len(),2);

    // Full retains the first (two-byte) choice across the observed header that would select five.
    let d=branch_table(seed.dest);let mut g=observer(600);let mut m=session(&d,&seed,e,&g,5);
    let policy=LastByte{marker:48,yes:3,no:52};
    assert_eq!(m.write(&g,&policy),Result::Committed(4));
    assert_eq!(m.write(&g,&policy),Result::Full);assert_eq!(g.items().len(),1);
    assert_eq!(m.next(&mut g,&policy,&mut buf),Reply::Data(4));
    assert_eq!(m.write(&g,&policy),Result::Committed(2));
    assert_eq!(m.next(&mut g,&policy,&mut buf),Reply::Data(2));
}
