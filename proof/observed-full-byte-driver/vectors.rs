use std::io::{self,Read};
use full_socket::common_driver::Driver;
use full_socket::literal_decoder::{observe,Book,ByteStop,Outcome,Row};
use full_socket::native_receipt::encode;
use full_socket::online_prefix::{Band,End};
use full_socket::stopped_public_observer::{Item,Transfer};

fn take<'a>(s:&mut impl Iterator<Item=&'a str>)->usize{s.next().unwrap().parse().unwrap()}
fn copy(a:&Transfer)->Transfer{Transfer{kind:a.kind,phase:a.phase,source:a.source,destination:a.destination,bytes:a.bytes.clone()}}
fn item(a:&Transfer)->Item<Transfer>{Item{token:copy(a),terminal:false}}
fn equal(a:&Transfer,b:&Transfer)->bool{
    (a.kind,a.phase,a.source,a.destination,&a.bytes)==(b.kind,b.phase,b.source,b.destination,&b.bytes)
}
fn ids(word:&[Item<Transfer>],atoms:&[Transfer])->String{
    word.iter().map(|x|{assert!(!x.terminal);atoms.iter().position(|a|equal(a,&x.token)).unwrap().to_string()})
        .collect::<Vec<_>>().join(",")
}

fn main(){
    let mut stdin=String::new();io::stdin().read_to_string(&mut stdin).unwrap();let mut f=stdin.split_whitespace();
    let mut atoms=Vec::new();
    for _ in 0..take(&mut f){
        let kind=take(&mut f) as u8;let phase=take(&mut f) as u8;let source=take(&mut f) as u8;let destination=take(&mut f) as u8;
        let hex=f.next().unwrap();let bytes=(0..hex.len()).step_by(2).map(|i|u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect();
        atoms.push(Transfer{kind,phase,source,destination,bytes});
    }
    let mut words=Vec::new();
    for _ in 0..take(&mut f){let word:Vec<_>=(0..take(&mut f)).map(|_|take(&mut f)).collect();words.push(word);}
    let mut book=Book{rows:Vec::new()};
    // Public model rows are laid down first, followed by short rows. On a duplicate
    // exact prefix and addressed length the checker verifies last-row priority.
    for q in [2usize,0]{
        let word=&words[q];let mut prior=Vec::new();
        for &id in word{
            let a=&atoms[id];let need=encode(a).unwrap();
            book.rows.push(Row{past:prior.iter().map(|&i: &usize|item(&atoms[i])).collect(),need,value:copy(a)});
            prior.push(id);
        }
    }
    let mut drivers=Vec::new();
    for _ in 0..take(&mut f){
        let total=take(&mut f) as u32;let bound=take(&mut f) as u32;let mut levels=Vec::new();
        for _ in 0..take(&mut f){let mut row=Vec::new();for _ in 0..take(&mut f){
            row.push(Band{width:take(&mut f) as u32,child:take(&mut f),token:take(&mut f) as u32,terminal:false,present:take(&mut f)!=0});
        }levels.push(row);}
        drivers.push(Driver{levels,total,bound});
    }
    for _ in 0..take(&mut f){
        let drv=take(&mut f);let src=take(&mut f);let n=take(&mut f);let limit=take(&mut f);let at=take(&mut f);
        let offset=take(&mut f);let byte=take(&mut f) as u8;let nbits=take(&mut f);let mode=take(&mut f);
        let held:Vec<_>=words[src][..n].iter().map(|&i|item(&atoms[i])).collect();
        let bits:Vec<_>=(0..nbits).map(|i|mode!=0 && i%3!=2).collect();
        let r=ByteStop{limit,at,offset,byte};
        for draw in (0..drivers[drv].total).chain(std::iter::once(u32::MAX)){
            match observe(&drivers[drv],&book,&held,&r,draw,&bits){
                Outcome::Rejected(v)=>println!("reject - 0 0 {}",ids(&v,&atoms)),
                Outcome::Answer(v,why)=>{
                    let status=match why {End::Stopped=>"stopped",End::Exhausted=>"exhausted",End::Horizon=>"horizon",End::Invalid=>"invalid"};
                    println!("{} {} {} {} {}",if v.missing{"missing"}else{"decoded"},status,v.by_rule as u8,v.terminal as u8,ids(&v.seen,&atoms));
                }
            }
        }
    }
}
