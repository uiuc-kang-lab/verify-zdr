// A compact fixture transport. The actual Watch, Cursor and run are linked from the verified library.
use online_driver::online_prefix::{initial,run,Band,End,Last,StopAt};
use online_driver::stopped_public_observer::Watch;
use std::io::{self,Read};

fn main(){
    let mut input=String::new();io::stdin().read_to_string(&mut input).unwrap();
    let mut fields=input.split_whitespace();
    let mut number=||fields.next().unwrap().parse::<u32>().unwrap();
    let total=number();let bound=number();let rows=number();let mut table=Vec::new();
    for _ in 0..rows {
        let mut bands=Vec::new();
        for _ in 0..number(){
            bands.push(Band{width:number(),child:number() as usize,token:number(),terminal:number()!=0,present:number()!=0});
        }
        table.push(bands);
    }
    for _ in 0..number(){
        let rank=number();let depth=number();let token=number();
        let bits:Vec<_>=(0..number()).map(|_|number()!=0).collect();
        let mut w=Watch::new(StopAt{depth:depth as usize,token},Last);
        let result=run(&table,bound,0,total,rank,&bits,&mut w);
        let (seen,by_rule,terminal)=w.results();
        let end=match result.end {End::Stopped=>"stopped",End::Exhausted=>"exhausted",
            End::Horizon=>"horizon",End::Invalid=>"invalid"};
        print!("{} {} {} {} {}",end,result.queries,result.probes,by_rule as u8,terminal as u8);
        for item in seen{print!(" {},{}",item.token,item.terminal as u8);}
        println!();
    }
    if total>0 && total<100 && !table.is_empty() {
        let stop=||StopAt{depth:0,token:u32::MAX};
        let direct=online_driver::online_entropy::sample_and_run(&table,bound,total,0,&[true],stop(),Last).unwrap();
        assert!(direct.0.results().1 && direct.1.queries==0 && direct.1.probes==0);
        if (1u64<<32)%u64::from(total)>0 {
            assert!(online_driver::online_entropy::sample_and_run(&table,bound,total,u32::MAX,&[],stop(),Last).is_none());
        }
    }
    assert_eq!(initial(0,0),None);
    assert_eq!(initial(u32::MAX,6),None);
    assert_eq!(initial(u32::MAX-4,6),Some(5));
    assert_eq!(initial(u32::MAX,8),Some(7));
}
