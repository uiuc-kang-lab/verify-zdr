// Public arithmetic fixture. The evidence byte below is a labeled opaque output
// of the local table; it is never submitted to an attestation verifier.
use multi_context_setup::public_context::Claim;
use multi_context_setup::public_issuer_sampler::{Band,Event,Response,Row,Table};
use std::collections::BTreeMap;

fn claim(context:usize)->Claim {
    Claim{context,key:[(context+1) as u8;32],challenge:[3;32],deployment:[[4;32];4],
        request:257,response:4098,binding:[(10+context) as u8;32]}
}
fn band(tickets:u16,result:Response)->Band {Band{tickets,result}}
fn row(prefix:Vec<Event>,claim:Claim,bands:Vec<Band>)->Row {Row{prefix,claim,bands}}
fn label(r:&Response)->&'static str {
    match r {Response::Denied=>"denied",Response::Missing=>"missing",
        Response::Malformed=>"malformed",Response::Evidence(v)=>{assert_eq!(v,&[0x2a]);"evidence:2a"}}
}
fn main() {
    let a=claim(0);let b=claim(1);
    let table=Table{rows:vec![
        row(vec![],a,vec![band(64,Response::Denied),band(32,Response::Malformed),band(64,Response::Denied)]),
        row(vec![Event{claim:a,result:Response::Denied}],b,vec![band(192,Response::Malformed)]),
        row(vec![Event{claim:a,result:Response::Malformed}],a,vec![band(256,Response::Evidence(vec![0x2a]))]),
    ]};
    let mut counts=BTreeMap::new();
    for first in 0u16..256 {
        for second in 0u16..256 {
            let mut h=vec![];
            let n=multi_context_setup::public_issuer_sampler::play(&table,&mut h,&[first as u8,second as u8]);
            assert_eq!(n,h.len());
            let words:Vec<_>=h.iter().map(|e|format!("{}={}",e.claim.context,label(&e.result))).collect();
            *counts.entry(words.join(",")).or_insert(0u64)+=1;
        }
    }
    for (path,n) in &counts {println!("{path} {n}");}
    assert_eq!(counts.values().sum::<u64>(),65536);
    for (field,mut altered) in [a;8].into_iter().enumerate() {
        match field {
            0=>altered.context=4,
            1=>altered.challenge[0]^=1,
            2=>altered.key[0]^=1,
            3=>altered.deployment[2][7]^=1,
            4=>altered.binding[0]^=1,
            5=>altered.request+=1,
            6=>altered.response+=1,
            _=>altered.deployment[3][0]^=1,
        }
        assert_eq!(label(&table.draw(&[],&altered,0)),"missing");
    }
    let hist=vec![Event{claim:a,result:Response::Evidence(vec![0])}];
    assert!(table.next(&hist).is_none());
    let priority=Table{rows:vec![
        row(vec![],a,vec![band(256,Response::Denied)]),
        row(vec![],a,vec![band(0,Response::Denied),band(1,Response::Malformed)]),
        row(vec![],b,vec![])]};
    assert_eq!(priority.next(&[]).unwrap().context,b.context);
    assert_eq!(label(&priority.draw(&[],&a,0)),"malformed");
    assert_eq!(label(&priority.draw(&[],&a,1)),"missing");
    let mut h=vec![];
    assert_eq!(multi_context_setup::public_issuer_sampler::play(&priority,&mut h,&[]),0);
}
