// Benign comparison against actual public deployment-policy files.
use policy::release_policy_wire::{encode,recognizes,Fields};
use std::{env,fs,io::{self,Write}};

fn main(){
    let args:Vec<_>=env::args().collect();
    let a=fs::read(&args[2]).unwrap();
    assert_eq!(a.len(),240);
    let f=Fields{
        executable:a[0..32].try_into().unwrap(),model:a[32..64].try_into().unwrap(),tokenizer:a[64..96].try_into().unwrap(),
        pcrs:[a[96..144].try_into().unwrap(),a[144..192].try_into().unwrap(),a[192..240].try_into().unwrap()],
    };
    let raw=encode(&f);
    assert!(recognizes(&raw,&f));
    match args[1].as_str(){
        "encode"=>io::stdout().write_all(&raw).unwrap(),
        "recognize"=>for name in &args[3..]{println!("{}",recognizes(&fs::read(name).unwrap(),&f));},
        "alter"=>{
            let mut changed=raw.clone();let mut count=0usize;
            for i in 0..raw.len(){
                for v in 0..=255u8{
                    if v!=raw[i]{changed[i]=v;assert!(!recognizes(&changed,&f));count+=1;}
                }
                changed[i]=raw[i];
                assert!(!recognizes(&raw[..i],&f));
            }
            for byte in 0..=255u8{changed.push(byte);assert!(!recognizes(&changed,&f));changed.pop();}
            println!("{count} {} 256",raw.len());
        }
        other=>panic!("unknown fixture operation {other}")
    }
}
