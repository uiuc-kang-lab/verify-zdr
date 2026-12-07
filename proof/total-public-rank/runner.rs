use full_socket::common_driver::Driver;
use full_socket::literal_decoder::{Book, ByteStop, Outcome, Row};
use full_socket::native_receipt::encode;
use full_socket::online_prefix::Band;
use full_socket::stopped_public_observer::{Item, Transfer};
use full_socket::total_rank::{observe_bytes, rank};

fn payload(bytes: &[u8]) -> Transfer {
    Transfer { kind: 0, phase: 1, source: 0, destination: 1, bytes: bytes.to_vec() }
}
fn item(bytes: &[u8]) -> Item<Transfer> { Item {token: payload(bytes), terminal:false} }

fn main() {
    let tokens = [payload(&[0xab]), payload(&[0xcd, 0xef])];
    let codes = [encode(&tokens[0]).unwrap(), encode(&tokens[1]).unwrap()];
    let mut rows = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        rows.push(Row {past:vec![],need:codes[i],value:payload(&token.bytes)});
        rows.push(Row {past:vec![item(&[0x42])],need:codes[i],value:payload(&token.bytes)});
    }
    let book=Book {rows};
    let driver=Driver { total:3,bound:2,levels:vec![vec![
        Band {width:1,child:1,token:codes[0],terminal:true,present:true},
        Band {width:2,child:1,token:codes[1],terminal:true,present:true}]]};
    let mut cases=0;
    for draw in [0,1,2,3,u32::MAX as u128,u32::MAX as u128+1,
                 u64::MAX as u128,(1u128<<96)+2,u128::MAX-1,u128::MAX] {
        for prior in [vec![],vec![item(&[0x42])]] {
            for limit in [0,1,4] {
                for flip in [false,true] {
                    let rule=ByteStop {limit,at:0,offset:0,byte:0};
                    let out=observe_bytes(&driver,&book,&prior,&rule,draw,&[flip]);
                    let Outcome::Answer(data,_) = out else { panic!("positive mass rejected"); };
                    let kept=prior.len().min(limit);
                    assert!(!data.missing);
                    if kept>0 { assert_eq!(data.seen[0].token.bytes,[0x42]); }
                    if kept>=limit {
                        assert_eq!(data.seen.len(),kept);
                    } else {
                        let ticket=draw%3;
                        let index=if flip {2-ticket} else {ticket};
                        assert_eq!(data.seen.len(),kept+1);
                        assert_eq!(data.seen[kept].token.bytes,tokens[(index!=0) as usize].bytes);
                    }
                    cases+=1;
                }
            }
        }
    }
    let zero=Driver {total:0,bound:0,levels:vec![]};
    let rule=ByteStop {limit:4,at:0,offset:0,byte:0};
    match observe_bytes(&zero,&book,&[item(&[0x42])],&rule,u128::MAX,&[]) {
        Outcome::Rejected(previous)=>assert_eq!(previous[0].token.bytes,[0x42]),
        _=>panic!("empty population admitted"),
    }
    for weight in [1,3,17,1<<31,(1<<31)+1,u32::MAX] {
        for draw in [0,(1u128<<96)+27,u128::MAX] {
            assert_eq!(rank(draw,weight) as u128,draw%(weight as u128));
        }
    }
    println!("{cases} decoded cases; zero mass preserves prior; 18 boundary ranks");
}
