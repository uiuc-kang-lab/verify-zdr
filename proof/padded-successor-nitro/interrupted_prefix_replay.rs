// Ordinary harness. The fragment comparison and header/body projection run in the verified library.
use std::{env, fs, path::Path};
use successor_prefix::returned_prefix;

fn replay(dir: &Path, journal: &str, accepted: &[u8], cut: usize) -> Result<(), &'static str> {
    let wire = fs::read(dir.join("public-frames.bin")).map_err(|_| "read frames")?;
    let mut input = wire.as_slice();
    let mut frames = Vec::new();
    while !input.is_empty() {
        let header = input.get(..4).ok_or("short frame")?.try_into().unwrap();
        let size = 4 + u32::from_be_bytes(header) as usize;
        frames.push(input.get(..size).ok_or("truncated frame")?);
        input = &input[size..];
    }
    let complete = cut == 61474;
    if frames.len() != if complete {7} else {6} || accepted.len() != cut ||
        frames[5].len() != 61474 { return Err("unexpected response or receipt extent"); }
    let mut streams = [0usize; 4];
    let mut header = [[0usize; 2]; 7];
    let mut payload = [[0usize; 2]; 7];
    let mut phase = 0;
    let mut method = 0;
    let mut eof = false;
    let mut calls = 0;
    for line in journal.lines() {
        let fields: Vec<usize> = line.split_whitespace().map(str::parse)
            .collect::<Result<_,_>>().map_err(|_| "invalid number")?;
        let [frame, leg, verb, demand, count] = fields.as_slice() else { return Err("invalid row"); };
        if eof { return Err("call after EOF"); }
        if *frame == 7 {
            if (*leg,*verb,*demand,*count)!=(0,0,1,0) || phase!=frames.len() || method!=0 {
                return Err("early or incorrect EOF");
            }
            eof = true;
        } else {
            if *frame!=phase || phase>=frames.len() || *verb!=method || *leg!=((phase%2)^method) {
                return Err("unexpected phase, socket or direction");
            }
            let full = frames[phase];
            let source = if phase==5 && method==1 {accepted} else {full};
            let at = header[phase][method]+payload[phase][method];
            let pending = if method==0 && at<4 {4-at} else {source.len()-at};
            if *demand!=pending || *count==0 || *count>pending { return Err("wrong demand or return count"); }
            let end = at+count;
            let delta = returned_prefix::check(&full[4..],at,*demand,&source[at..end])
                .ok_or("fragment differs from projected V2 frame")?;
            header[phase][method] += delta.header;
            payload[phase][method] += delta.payload;
            streams[2*leg+verb] += count;
            if end==source.len() {
                if method==1 {phase+=1;}
                method^=1;
            }
        }
        calls+=1;
    }
    if !eof { return Err("missing final client EOF"); }
    println!("{calls} {} {} {} {} {} {} {} {} {} {}", header[5][0],payload[5][0],header[5][1],
             payload[5][1],header[6][0]+payload[6][0],header[6][1]+payload[6][1],
             streams[0],streams[1],streams[2],streams[3]);
    Ok(())
}

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let directory = Path::new(&args[1]);
    let journal = fs::read_to_string(&args[2]).unwrap();
    let accepted = fs::read(&args[3]).unwrap();
    let cut = args[4].to_str().unwrap().parse().unwrap();
    if let Err(error) = replay(directory,&journal,&accepted,cut) {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
