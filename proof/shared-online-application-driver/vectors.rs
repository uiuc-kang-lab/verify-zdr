// The same installed table is exercised at every accepted residue and at first rejection.
use midpoint_public::common_driver::Driver;
use midpoint_public::online_prefix::{Band,End};
use midpoint_public::fixture_rule::UntilTerminal;

fn main() {
    let driver = Driver {
        levels:vec![vec![
            Band{width:2,child:0,token:10,terminal:true,present:true},
            Band{width:1,child:0,token:20,terminal:true,present:true},
        ]],
        bound:2,total:3,
    };
    let mut inspect = 0;
    for old in [17u32, 23u32] {
        for bit in [false,true] {
            for draw in [0u32,1,2,u32::MAX-3,u32::MAX-2,u32::MAX-1,u32::MAX] {
                let (kept,result)=driver.observe(vec![old],draw,&[bit,false],UntilTerminal);
                assert_eq!(kept,vec![old]);
                if let Some((watch,cost))=result {
                    assert_ne!(draw,u32::MAX);
                    let rank=if bit {2-draw%3} else {draw%3};
                    let expected=if rank<2 {10} else {20};
                    let (seen,by_rule,terminal)=watch.results();
                    assert!(matches!(cost.end,End::Stopped));
                    assert_eq!(seen.len(),1);
                    assert_eq!(seen[0].token,expected);
                    assert!(terminal && !by_rule);
                    assert_eq!(cost.queries,1);
                    assert_eq!(cost.probes,if rank<2 {1} else {2});
                } else { assert_eq!(draw,u32::MAX); }
                inspect+=1;
            }
        }
    }
    println!("verified {inspect} public observations");
}
