use std::env;
use std::io::{self, BufRead};
use stop::stopped_public_observer::{Item,Matches,Selection,Transfer,Watch};

const KINDS: [&str; 2]=["read","write"];
const PHASES: [&str; 5]=["first","second","request","response","receipt"];
const ADDRESSES: [&str; 5]=["relay","original/client","original/service","framed/client","framed/service"];

fn id(names:&[&str],text:&str)->u8 {
    u8::try_from(names.iter().position(|s| *s==text).expect("unknown public field")).unwrap()
}

fn decode(text:&str)->Vec<u8>{
    assert_eq!(text.len()%2,0);
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i+2],16).unwrap()).collect()
}

fn main(){
    let args:Vec<String>=env::args().collect();
    assert_eq!(args.len(),7);
    let seed=Selection{kind:id(&KINDS,&args[1]),phase:id(&PHASES,&args[2]),destination:id(&ADDRESSES,&args[3]),
        occurrence:args[4].parse().unwrap(),first:if args[5]=="-"{None}else{Some(u8::from_str_radix(&args[5],16).unwrap())}};
    // A nonzero index is reserved for the separate, explicitly marked synthetic terminal test.
    let terminal_index:usize=args[6].parse().unwrap();
    let mut monitor=Watch::new(seed,Matches);
    let input = io::stdin();
    let mut lines = input.lock().lines();
    let mut index = 0;
    loop {
        let (_, by_rule, terminal) = monitor.results();
        if by_rule || terminal { break; }
        let Some(line) = lines.next() else { break; };
        let line = line.unwrap();
        index += 1;
        let tokens:Vec<&str>=line.split('\t').collect();
        assert_eq!(tokens.len(),5);
        let token=Transfer{kind:id(&KINDS,tokens[0]),phase:id(&PHASES,tokens[1]),source:id(&ADDRESSES,tokens[2]),
            destination:id(&ADDRESSES,tokens[3]),bytes:decode(tokens[4])};
        monitor.observe(Item{token,terminal:terminal_index==index});
    }
    let (rows,by_rule,terminal)=monitor.results();
    println!("{} {} {}",rows.len(),by_rule,terminal);
    for item in rows{
        let r=&item.token;
        let hex:String=r.bytes.iter().map(|b|format!("{b:02x}")).collect();
        println!("{}\t{}\t{}\t{}\t{}",KINDS[r.kind as usize],PHASES[r.phase as usize],
            ADDRESSES[r.source as usize],ADDRESSES[r.destination as usize],hex);
    }
}
