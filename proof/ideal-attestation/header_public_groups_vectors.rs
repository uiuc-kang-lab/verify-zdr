use header_public_groups::header_round::{acknowledged, commit};
use header_public_groups::ordinary::{FrameWrite, Phase, Transfer};
use header_public_groups::ordinary::header_deadline::Observation;

const OWNER: (usize,usize)=(1,9);
const CAP:u32=230;
const SETUP:[(u8,u64);5]=[(0,3),(1,1),(2,2),(3,1),(0,0)];

fn source(z:u8,p:bool)->(u32,usize) {
    if z==0 && p { (230,2) } else { (0,1) }
}
fn before(body:u32)->(FrameWrite,Vec<u8>){
    let mut w=FrameWrite::new(Phase::Response,vec![0;(body+26) as usize]).unwrap();
    let prefix=w.advance(Transfer::Progress(2)).to_vec();
    (w,prefix)
}

fn main() {
    let (_,prefix)=before(0);
    let mut expanded=Vec::new();
    let mut individual_scores=Vec::new();
    for (z,weight) in SETUP {
        if weight==0 || z>=2 {continue;}
        for p in [false,true] {
            let mut zeros=0;
            for _ in [false,true] {
                let (body,count)=source(z,p);
                let (mut w,seen)=before(body);
                assert_eq!(seen,prefix);
                let chunk=w.advance(Transfer::Progress(count)).to_vec();
                zeros+=u64::from(chunk[0]==0);
                expanded.push(Observation{chunk,tickets:weight});
            }
            individual_scores.push(zeros);
        }
    }
    // This published table reorders and merges labels, splits an atom and
    // carries a zero-ticket chunk which no classified write emits.
    let profile=[
        Observation{chunk:vec![1,0],tickets:4},
        Observation{chunk:vec![99],tickets:0},
        Observation{chunk:vec![0],tickets:10},
        Observation{chunk:vec![1,0],tickets:2},
    ];
    assert_eq!((expanded.len(),profile.len()),(8,4));
    assert_ne!(expanded[0].chunk,profile[0].chunk);
    let frequency=|rows:&[Observation],chunk:&[u8]| rows.iter()
        .filter(|r|r.chunk==chunk).map(|r|r.tickets).sum::<u64>();
    for r in expanded.iter().chain(profile.iter()) {
        assert_eq!(frequency(&expanded,&r.chunk),frequency(&profile,&r.chunk));
    }
    for body in 0..=CAP {
        let word=(body+26).to_be_bytes();
        let suffix=&word[prefix.len()..];
        let score=|rows:&[Observation]|rows.iter().filter(|r|suffix.starts_with(&r.chunk))
            .map(|r|r.tickets).sum::<u64>();
        assert_eq!(score(&expanded),score(&profile));
    }
    let total:u64=profile.iter().map(|r|r.tickets).sum();
    let winner=commit(OWNER,CAP,&prefix,&profile).unwrap();
    assert_eq!(winner.published(),[0,26]);
    let score:u64=profile.iter().filter(|r|winner.published().starts_with(&r.chunk)).map(|r|r.tickets).sum();
    assert_eq!((total,score),(16,10));
    assert!(individual_scores.contains(&0) && individual_scores.contains(&2));
    assert!(individual_scores.iter().all(|s|s*total != score*2));
    let (mut misses,mut feedback,mut private_only,mut stopped)=(0,0,0,0);
    let (mut extra_public,mut extra_private,mut public,mut private,mut tapes)=(0,0,0,0,0);
    for (z,weight) in SETUP {
        for p in [false,true] {
            for b in [false,true] {
                tapes+=weight;
                if z==2 {stopped+=weight;continue;}
                let (changed,recipient_changed)=if z==3 {
                    // Distinct public signal selects an uncovered public key.
                    extra_public+=if b {weight}else{0};
                    extra_private+=if b {0}else{weight};
                    (b,true)
                } else {
                    let (body,count)=source(z,p);
                    let (mut real,l)=before(body);let (mut peer,r)=before(0);
                    assert_eq!((&l,&r),(&prefix,&prefix));
                    let sent=acknowledged(&mut real,&mut peer,count,CAP,&winner);
                    assert_eq!(sent.owner,OWNER);
                    let fail=sent.source!=sent.peer;
                    let different_feedback=z==1 && p && !b;
                    let left_recipient=OWNER;
                    let right_recipient=if z==0 && b {(1,8)}else{OWNER};
                    misses+=if fail {weight}else{0};
                    feedback+=if !fail && different_feedback {weight}else{0};
                    private_only+=if !fail && !different_feedback && left_recipient!=right_recipient {weight}else{0};
                    (fail||different_feedback,left_recipient!=right_recipient)
                };
                public+=if changed {weight}else{0};
                private+=if !changed && recipient_changed {weight}else{0};
            }
        }
    }
    assert_eq!((misses,feedback,private_only,stopped),(6,1,3,8));
    assert_eq!((extra_public,extra_private,public,private,tapes),(2,2,9,5,28));
    assert_eq!(public,total-score+feedback+extra_public);
    assert_eq!(private,private_only+extra_private);
    println!("4 histogram rows replaced 8 hidden rows; 231 offer scores agree; single pooled offer scored 10/16 on four individually miscalibrated prefixes; 28 full tickets: 9 public, 5 private, 8 stopped");
}
