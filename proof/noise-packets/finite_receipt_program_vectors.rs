// Independent materialized stream and program semantics.
use finite_receipt_program::{guess,Entry,Node,Program,Read};
use receipt_observer::Released;
use std::collections::BTreeMap;

fn materialize(outputs: &[Released<'_>], lane: (u64,bool), written: u64) -> Vec<u8> {
    let raw = outputs.iter().find_map(|field| match field {
        Released::Request{session,reverse,raw,..} if (*session,*reverse)==lane => Some(*raw),
        _ => None,
    });
    let frame = outputs.iter().find_map(|field| match field {
        Released::Receipt{session,reverse,frame} if (*session,*reverse)==lane => Some(*frame),
        _ => None,
    });
    let mut bytes = Vec::new();
    if let Some(raw) = raw {
        bytes.extend((raw.len() as u32).to_be_bytes());
        bytes.extend(raw);
        if let Some(frame) = frame {
            bytes.extend(32u32.to_be_bytes());
            bytes.extend(frame.iter().skip(4).take(32));
        }
    }
    bytes.truncate(usize::try_from(written).unwrap_or(usize::MAX));
    bytes
}

#[derive(Default)]
struct Counts {guesses:u64,accepted:u64,visits:u64,revisits:u64,ignored_changes:u64,absent:u64,yes:u64,halts:u64,budgets:u64,node_caps:u64}

fn reference(outputs:&[Released<'_>], p:&Program<'_>, upper:usize, c:&mut Counts)->(bool, Vec<(u64,bool,usize,u64)>) {
    let mut lanes = BTreeMap::new();
    let mut history = Vec::new();
    let mut pc=p.start;
    for _ in 0..upper.min(p.budget) {
        let op=match p.code.get(pc) {
            Some(Node::Read(op)) => op,
            _ => break,
        };
        if history.len()>=op.poll_before {c.node_caps+=1;break;}
        let lane=(op.session,op.reverse);
        if let Some((_,_,first_cut))=lanes.get(&lane) {
            c.revisits+=1;
            if *first_cut!=op.first_cut {c.ignored_changes+=1;}
        }
        let (bytes,cursor,first_cut)=lanes.entry(lane).or_insert_with(||(materialize(outputs,lane,op.first_cut),0usize,op.first_cut));
        let end=cursor.saturating_add(usize::try_from(op.limit).unwrap_or(usize::MAX)).min(bytes.len());
        let delivered=&bytes[*cursor..end];
        let byte=usize::try_from(op.offset).ok().and_then(|at| delivered.get(at)).copied();
        let hit=byte==op.expected;
        c.absent+=u64::from(byte.is_none()); c.yes+=u64::from(hit); c.visits+=1;
        *cursor=end;
        history.push((lane.0,lane.1,end,*first_cut));
        pc=if hit {op.yes} else {op.no};
    }
    let answer=match p.code.get(pc) {
        Some(Node::Halt(b))=>{c.halts+=1;*b},
        Some(Node::Read(_))=>{c.budgets+=1;p.fallback},
        None=>p.fallback,
    };
    (answer,history)
}
fn check(outputs:&[Released<'_>],p:&Program<'_>,cap:usize,c:&mut Counts) {
    let (expected,h)=reference(outputs,p,cap,c);
    for flip in [false,true] {
        let sentinel=Entry{session:999,reverse:true,cursor:123,written:177};
        let mut scratch=vec![sentinel;cap.min(p.budget)+2];
        assert_eq!(guess(outputs,p,cap,&mut scratch,flip),flip!=expected);
        for (i,&(id,reverse,cursor,written)) in h.iter().enumerate() {
            let row=scratch[i];
            assert_eq!((row.session,row.reverse,row.cursor,row.written),(id,reverse,cursor as u64,written));
        }
        assert!(scratch[h.len()..].iter().all(|e|e.session==999 && e.cursor==123 && e.written==177 && e.reverse));
    }
    c.guesses+=1;c.accepted+=u64::from(expected);
}
fn random(seed:&mut u64)->u64 {
    *seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *seed ^ (*seed>>31)
}
fn request(session:u64, reverse:bool, raw:&[u8])->Released<'_> {
    Released::Request{session,reverse,counter:[17;8],raw,frame:&[255,7,9]}
}
fn main() {
    let mut seed=17428;
    let mut c=Counts::default();
    let digest:Vec<u8>=(0..41).map(|k|(k*11+59) as u8).collect();
    let raw:Vec<u8>=(0..258).map(|k|(k*13) as u8).collect();
    for m in [0,2,3,4,5,35,36,41] {
        for n in [0usize,1,17,255,256,258] {
            let out=[request(1,false,&raw[..n]),request(4,true,&[8,9]),
                Released::Receipt{session:1,reverse:false,frame:&digest[..m]},
                request(1,false,&[66]),Released::Receipt{session:1,reverse:false,frame:&digest},
                Released::Receipt{session:3,reverse:false,frame:&digest}];
            for version in 0..20 {
                let mut ops=vec![];
                for i in 0..13usize {
                    let next=random(&mut seed);
                    let (session,reverse)=match next%6 {0=>(4,true),1=>(1,true),2=>(3,false),_=>(1,false)};
                    let limit=[0,1,3,7,n as u64,37,u64::MAX][(next/6%7) as usize];
                    let offset=[0,1,3,4,n as u64,25,u64::MAX][(next/42%7) as usize];
                    let expected=match (next/294)%5 {0=>None,1=>Some(0),2=>Some(32),_=>Some((next>>48) as u8)};
                    let first_cut=[0,1,4,5,n as u64+7,n as u64+10,511,u64::MAX][((next>>17)%8) as usize];
                    let yes=if i==0 {1} else {(next>>22) as usize%17};
                    let no=if i==0 {2} else {(next>>41) as usize%17};
                    ops.push(Node::Read(Read{session,reverse,limit,offset,expected,first_cut,poll_before:if next%4==0 {((next>>39)%8) as usize} else {usize::MAX},yes,no}));
                }
                ops.extend([Node::Halt(false),Node::Halt(true)]);
                for (budget,max) in [(0,0),(0,8),(1,100),(2,7),(8,0),(17,19),(31,13),(128,128)] {
                    let p=Program{code:&ops,start:if version==0 {800} else {version%3},budget,fallback:version%2==1};
                    check(&out,&p,max,&mut c);
                }
            }
            // Interleave a second lane every four polls. Write cuts after the initial
            // announcement alternate between zero and MAX; only the first one applies.
            let wind=|i:usize|Node::Read(Read{session:if i%4==2 {4} else {1},reverse:i%4==2,
                poll_before:usize::MAX,limit:if i%3==0 {0} else {1},offset:0,expected:Some(32),first_cut:if i==0 {n as u64+10} else if i%2==0 {0} else {u64::MAX},
                yes:if i==6 {0} else {i+1},no:if i==6 {0} else {i+1}});
            let cycle:Vec<_>=(0..7).map(wind).collect();
            for limit in [0usize,1,7,8,29,67,331] {
                check(&out,&Program{code:&cycle,start:0,budget:488,fallback:true},limit,&mut c);
            }
        }
    }
    // Force a third poll to inspect each digest byte after a first partial write and
    // an intervening session. Changing just the visible byte must flip the answer.
    let mut boundary_cases=0usize;
    for n in [0usize,17,256] {
        let header=(8+n) as u64;
        for index in 0..32usize {
            for accepted in [index,index+1] {
                for flip in [false,true] {
                    let mut frame=digest.clone();
                    if flip {frame[index+4]^=255;}
                    let out=[request(7,false,&raw[..n]),Released::Receipt{session:7,reverse:false,frame:&frame},
                             request(8,true,&[47])];
                    let ops=[
                        Node::Read(Read{session:7,reverse:false,limit:header,offset:0,expected:None,
                            poll_before:3,first_cut:header+accepted as u64,yes:1,no:1}),
                        Node::Read(Read{session:8,reverse:true,limit:5,offset:4,expected:Some(47),poll_before:3,first_cut:5,yes:2,no:4}),
                        Node::Read(Read{session:7,reverse:false,limit:(index+1) as u64,offset:index as u64,
                            expected:Some(digest[4+index]),poll_before:3,first_cut:u64::MAX,yes:3,no:4}),
                        Node::Halt(true),Node::Halt(false)];
                    let p=Program{code:&ops,start:0,budget:3,fallback:false};
                    let mut tmp=[Entry::default();3];
                    assert_eq!(guess(&out,&p,3,&mut tmp,false),!flip && accepted>index);
                    check(&out,&p,3,&mut c);
                    boundary_cases+=1;
                }
            }
        }
    }
    assert!(c.accepted>0 && c.accepted<c.guesses && c.halts>0 && c.budgets>0 && c.node_caps>0);
    assert!(c.revisits>0 && c.ignored_changes>0 && c.absent>0 && c.yes<c.visits);
    println!("{{\"digest_boundaries\":{boundary_cases},\"guesses\":{},\"complements\":{},\"accepted\":{},\"polls\":{},\"revisits\":{},\"ignored_cut_changes\":{},\"absent\":{},\"yes\":{},\"halts\":{},\"budget_stops\":{},\"instruction_cap_stops\":{}}}",
        c.guesses,c.guesses,c.accepted,c.visits,c.revisits,c.ignored_changes,c.absent,c.yes,c.halts,c.budgets,c.node_caps);
}
