// Independent byte-stream reconstruction, adaptive reference and online continuation checks.
use std::collections::BTreeMap;
use receipt_observer::Released;
use receipt_prefix_simulator::{complete,poll,FoldTest,Reply,Step};

type Lane=(u64,bool);
fn bytes(outputs:&[Released],lane:Lane)->Vec<u8> {
    let raw=outputs.iter().find_map(|field| match field {
        Released::Request{session,reverse,raw,..} if (*session,*reverse)==lane=>Some(*raw), _=>None});
    let frame=outputs.iter().find_map(|field| match field {
        Released::Receipt{session,reverse,frame} if (*session,*reverse)==lane=>Some(*frame), _=>None});
    let mut out=Vec::new();
    if let Some(b)=raw {
        out.extend((b.len() as u32).to_be_bytes());out.extend(b);
        if let Some(f)=frame {out.extend(32u32.to_be_bytes());out.extend(f.iter().skip(4).take(32));}
    }
    out
}
fn signature(row:&Reply)->(Lane,usize,Vec<u8>) {((row.lane,row.reverse),row.limit,row.bytes.clone())}
fn want(test:&FoldTest,outputs:&[Released],max:usize,cap:usize)->(Vec<Reply>,bool) {
    let mut history=Vec::new();let mut offsets=BTreeMap::new();let mut acc=test.seed;
    for _ in 0..max.min(test.steps) {
        let lane=(if acc&1==0 {3} else {5},acc&2!=0);
        let limit=cap.min(test.limit);let cursor=offsets.entry(lane).or_insert(0usize);
        let mut stream=bytes(outputs,lane);stream.truncate(usize::try_from(test.announced).unwrap_or(usize::MAX));
        let end=(*cursor).saturating_add(limit).min(stream.len());
        let part=stream[*cursor..end].to_owned();
        for &b in &part {acc^=b;}
        history.push(Reply{lane:lane.0,reverse:lane.1,limit,bytes:part});*cursor=end;
    }
    (history,acc==test.target)
}
fn request(id:u64,reverse:bool,b:&[u8])->Released<'_> {
    Released::Request{session:id,reverse,counter:[173;8],raw:b,frame:&[250,111,59]}
}
fn main() {
    let payload:Vec<u8>=(0..257).map(|i|(i*13+2) as u8).collect();
    let digest:Vec<u8>=(0..40).map(|i|(i*11+5) as u8).collect();
    let (mut cases,mut rows,mut checked_bytes,mut advances,mut waits,mut early,mut accepts,mut short)=(0,0,0,0,0,0,0,0);
    for n in [0usize,1,13,256] {for m in [0usize,3,4,5,35,36,40] {
        let all=[Released::Receipt{session:5,reverse:true,frame:&digest[..m]},
            request(3,false,&payload[..n]),request(5,false,&[0xfa,1,13]),request(3,true,&[7,84,1,5]),
            Released::Receipt{session:3,reverse:false,frame:&digest[..m]},
            request(5,true,&[121,3,27]),request(3,false,&[255,242]),
            Released::Receipt{session:3,reverse:false,frame:&[4,3,2,1,9]}];
        for settings in 0..16usize {for seed in 0..4u8 {
            let max=[0usize,1,2,7,19,41,37,9][settings%8];
            let cap=[usize::MAX,1,0,9,33,257,15,3][settings%8];
            let w=[0u64,1,2,7,11,258,u64::MAX,36][(settings+seed as usize)%8];
            let t=FoldTest{seed,target:if settings%2==0 {seed} else {0},steps:if settings<8 {17}else{39},
                limit:[3,7,23,258,usize::MAX][(settings+1)%5],announced:w};
            for k in [0usize,2,5,8] {
                let outputs=&all[..k];
                let (expected,bit)=want(&t,outputs,max,cap);
                let run=complete(&t,outputs,max,cap,false);
                let opposite=complete(&t,outputs,max,cap,true);
                assert_eq!(run.guess,bit);assert_eq!(opposite.guess,!bit);
                assert_eq!(run.replies.len(),expected.len());assert_eq!(opposite.replies.len(),expected.len());
                cases+=1;accepts+=usize::from(bit);
                for ((a,b),c) in run.replies.iter().zip(&opposite.replies).zip(&expected) {
                    assert_eq!(signature(a),signature(c));assert_eq!(signature(b),signature(c));
                    rows+=1;checked_bytes+=c.bytes.len();short+=usize::from(c.bytes.len()<c.limit);
                }
                let mut seen=0;let mut committed=vec![];
                loop {
                    let closed=seen==outputs.len();
                    match poll(&t,&committed,&outputs[..seen],max,cap,closed) {
                        Step::Wait=>{assert!(!closed);seen+=1;waits+=1;}
                        Step::Done(g)=>{assert_eq!(g,bit);early+=usize::from(!closed);break;}
                        Step::Reply(actual)=>{
                            let i=committed.len();assert_eq!(signature(&actual),signature(&expected[i]));
                            // Also compare the complete bytes against immediate closure on the current prefix.
                            let (now,_)=want(&t,&outputs[..seen],max,cap);
                            assert_eq!(signature(&actual),signature(&now[i]));
                            committed.push(actual);advances+=1;
                        }
                    }
                }
            }
        }}
    }}
    // Each byte (including bytes a one-offset test would skip) can alter the callback's route and guess.
    let mut changed=0;
    for pos in 0..32 {
        let a=[0u8;32];let mut b=a;b[pos]=1;
        let t=FoldTest{seed:0,target:32,steps:2,limit:36,announced:36};
        let x=complete(&t,&[request(3,false,&a)],2,36,false);
        let y=complete(&t,&[request(3,false,&b)],2,36,false);
        assert!(x.guess && !y.guess);assert_eq!(x.replies[1].lane,3);assert_eq!(y.replies[1].lane,5);changed+=1;
    }
    assert!(0<accepts && accepts<cases && advances>0 && waits>0 && early>0 && short>0);
    println!("{{\"cases\":{cases},\"complements\":{cases},\"histories_accepted\":{accepts},\"replies\":{rows},\
        \"returned_bytes\":{checked_bytes},\"short_replies\":{short},\"causal_steps\":{advances},\
        \"waits\":{waits},\"early_guesses\":{early},\"different_byte_decisions\":{changed}}}");
}
