// Replay public archived bytes using the strictly checked source sender/reader.
use offer_prefix_observation::{capture,ReadStep};
use std::{env,fs};

fn script(groups:&[usize],limit:usize,ending:ReadStep)->Vec<ReadStep>{
    let mut left=limit;
    let mut out=vec![ReadStep::Interrupted];
    for &n in groups{
        let k=left.min(n);
        if k==0{break}
        out.push(ReadStep::Positive(k));out.push(ReadStep::Interrupted);
        left-=k;
    }
    assert_eq!(left,0);
    out.push(ending);out
}
fn groups(s:&str)->Vec<usize>{s.split(',').map(|x|x.parse().unwrap()).collect()}

fn main(){
    let args:Vec<String>=env::args().collect();
    let frame=fs::read(&args[1]).unwrap();
    let doc=fs::read(&args[2]).unwrap();
    let send=groups(&args[3]);let read=groups(&args[4]);
    let key=frame[8..40].try_into().unwrap();
    let deployment=std::array::from_fn(|i|frame[40+i*32..72+i*32].try_into().unwrap());
    assert_eq!(frame.len(),180+doc.len());assert_eq!(&frame[180..],doc);
    let n=frame.len();
    let mut buffer=vec![0;frame.len()];
    let mut cases=0usize;
    let mut one=|s:usize,a:usize,c:usize,ending:ReadStep|{
        let report=capture(key,deployment,&doc,&script(&send,s,ending),a,
                           &script(&read,c,ending),&mut buffer);
        assert_eq!(report.sent,frame[..s]);
        assert_eq!((report.reached,report.consumed),(s.min(a),c));
        assert_eq!(report.write.is_ok(),s==n);
        assert_eq!(report.read.is_ok(),c==n);
        if c>=4{assert_eq!(&buffer[..c-4],&frame[4..c]);}
        if c>=180{assert_eq!(&buffer[176..c-4],&doc[..c-180]);}
        cases+=1;
    };
    for k in 0..=n{
        one(k,n,k,ReadStep::Zero);
        one(n,k,k,ReadStep::Failed);
        one(n,n,k,ReadStep::Cancel);
    }
    for (s,a,c) in [(4575,4569,4559),(325,180,175),(181,180,179),(3,2,1),(4576,400,181)]{
        one(s,a,c,ReadStep::Cancel);
        println!("cut {s} {a} {c} {}",c.saturating_sub(180));
    }
    one(n,n,n,ReadStep::Cancel);
    // Replay the exact archived read and write groups without extra interrupts.
    let s:Vec<_>=send.iter().copied().map(ReadStep::Positive).collect();
    let r:Vec<_>=read.iter().copied().map(ReadStep::Positive).collect();
    let archived=capture(key,deployment,&doc,&s,n,&r,&mut buffer);
    assert!(archived.write.is_ok() && archived.read.is_ok());
    assert_eq!(archived.sent,frame);assert_eq!(archived.consumed,n);
    assert_eq!(&buffer[..n-4],&frame[4..]);
    println!("all {n} {} {cases}",doc.len());
}
