use native_condition::native_conditional::resume;
use native_condition::native_receipt::{encode,Seen};
use native_condition::online_prefix::{Band,Cursor,End,Last,StopAt,Turn};
use native_condition::relay_acquisition::Record;
use native_condition::stopped_public_observer::Transfer;
use std::io::{self,Read};
use vstd::prelude::Ghost;

// Rust retains zero-sized ghost wrappers in this ABI. The independent public table
// validation supplies their mathematical layout; the wrappers contain no runtime data.
macro_rules! admit { ($state:expr,$table:expr,$raw:expr) => {
    $state.record($table,$raw,Ghost::assume_new(),Ghost::assume_new(),Ghost::assume_new())
} }

fn number<'a>(fields:&mut impl Iterator<Item=&'a str>)->u32{
    fields.next().unwrap().parse().unwrap()
}

fn main(){
    let mut data=String::new();io::stdin().read_to_string(&mut data).unwrap();
    let mut f=data.split_whitespace();
    let total=number(&mut f);let bound=number(&mut f);let mut table=Vec::new();
    for _ in 0..number(&mut f){
        let mut row=Vec::new();
        for _ in 0..number(&mut f){
            row.push(Band{width:number(&mut f),child:number(&mut f) as usize,token:number(&mut f),
                          terminal:false,present:number(&mut f)==1});
        }
        table.push(row);
    }
    let mut archives=Vec::new();
    for _ in 0..number(&mut f){
        let mut word=Vec::new();
        for _ in 0..number(&mut f){
            let kind=number(&mut f) as u8;let phase=number(&mut f) as u8;
            let source=number(&mut f) as u8;let destination=number(&mut f) as u8;
            let text=f.next().unwrap();assert_eq!(text.len()%2,0);
            let bytes=(0..text.len()).step_by(2).map(|j|u8::from_str_radix(&text[j..j+2],16).unwrap()).collect();
            word.push(Transfer{kind,phase,source,destination,bytes});
        }
        archives.push(word);
    }
    for _ in 0..number(&mut f){
        let archive=number(&mut f) as usize;let n=number(&mut f) as usize;
        let threshold=number(&mut f) as usize;let mode=number(&mut f);let future_len=number(&mut f) as usize;
        let word=&archives[archive];
        let bit=|i:usize|match mode{0=>false,1=>i==77,_=>i%3!=1};
        let seed=||StopAt{depth:threshold,token:u32::MAX};
        let acquire=|| {
            let mut rec=Record::new(total,seed(),Last);
            for event in &word[..n] {assert!(matches!(admit!(rec,&table,event),Seen::Accepted(_)));}
            rec
        };
        let rec=acquire();let p=rec.node;let (seen,_,_)=rec.watch.results();
        let captured:Vec<_>=seen.iter().map(|a|a.token).collect();
        assert_eq!(captured,word[..n].iter().map(|x|encode(x).unwrap()).collect::<Vec<_>>());
        let mut preimages=Vec::new();
        for rank in 0..total {
            let mut driver=Cursor{id:0,width:total,rank};
            let mut matched=true;
            for (i,value) in captured.iter().enumerate(){
                let (next,_)=driver.advance(&table,bit(i));
                if !matches!(next,Turn::Item(x) if x.token==*value && !x.terminal){matched=false;break;}
            }
            if matched {assert_eq!(driver.id,p.id);assert_eq!(driver.width,p.mass);preimages.push((rank,driver.rank));}
        }
        let mut ranks:Vec<_>=preimages.iter().map(|v|v.1).collect();ranks.sort_unstable();
        assert_eq!(ranks,(0..p.mass).collect::<Vec<_>>());
        println!("start {} {} {}",p.mass,captured.len(),preimages.iter().map(|(j,k)|format!("{j}:{k}")).collect::<Vec<_>>().join(","));
        let bits:Vec<_>=(0..future_len).map(|i|bit(n+i)).collect();
        for rank in 0..p.mass {
            let mut held=acquire();let result=resume(&table,bound,&held.node,rank,&bits,&mut held.watch).unwrap();
            let (full,rule,term)=held.watch.results();assert!(!term);
            let end=match result.end {End::Exhausted=>"exhausted",End::Stopped=>"stop",End::Horizon=>"horizon",End::Invalid=>"invalid"};
            print!("out {end} {} {} {}",result.queries,rule as u8,full.len());
            for x in full {print!(" {}",x.token);}
            println!();
        }
        if (1u64<<32)%u64::from(p.mass)!=0 {
            let mut held=acquire();assert!(resume(&table,bound,&p,u32::MAX,&bits,&mut held.watch).is_none());
            assert_eq!(held.watch.results().0.len(),n);
        }
    }
    let mut fresh=Record::new(total,StopAt{depth:usize::MAX,token:u32::MAX},Last);
    let invalid=Transfer{kind:9,phase:0,source:0,destination:0,bytes:vec![]};
    assert!(matches!(admit!(fresh,&table,&invalid),Seen::Unsupported));
    let off_table=Transfer{kind:0,phase:0,source:1,destination:0,bytes:vec![0;65535]};
    assert!(matches!(admit!(fresh,&table,&off_table),Seen::OffTable));
    assert_eq!(fresh.watch.results().0.len(),0);
    let mut stopped=Record::new(total,StopAt{depth:0,token:u32::MAX},Last);
    assert!(matches!(admit!(stopped,&table,&invalid),Seen::Stopped));
    assert_eq!(stopped.watch.results().0.len(),0);
}
