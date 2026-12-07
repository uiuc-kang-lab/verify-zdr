use header_robust_calibration::header_round::{acknowledged, commit};
use header_robust_calibration::ordinary::header_deadline::Observation;
use header_robust_calibration::ordinary::{FrameWrite, Phase, Transfer};
use std::collections::BTreeMap;

type Histogram = BTreeMap<Vec<u8>, u64>;
const OWNER: (usize, usize) = (1, 9);
const CAP: u32 = 230;
const SETUP: [(u8, u64); 5] = [(0,3), (1,1), (2,2), (3,1), (0,0)];

fn at_cut(body: u32) -> FrameWrite {
    let mut writer = FrameWrite::new(Phase::Response, vec![0; (body+26) as usize]).unwrap();
    assert_eq!(writer.advance(Transfer::Progress(2)), [0,0]);
    writer
}
fn source(z: u8, prior: bool) -> (u32, usize) {
    if z==0 && prior { (230,2) } else { (0,1) }
}
fn histogram(rows: &[Observation]) -> Histogram {
    let mut result = Histogram::new();
    for row in rows { *result.entry(row.chunk.clone()).or_default() += row.tickets; }
    result
}
fn score(h: &Histogram, action: Option<&[u8]>) -> u64 {
    h.iter().filter(|(chunk,_)| action.is_some_and(|b| b.starts_with(chunk)))
        .map(|(_,w)| w).sum()
}
fn excess(a: &Histogram, r: &Histogram) -> u64 {
    let aw: u64 = a.values().sum();
    let rw: u64 = r.values().sum();
    a.iter().map(|(c,&w)| (w*rw).saturating_sub(r.get(c).copied().unwrap_or(0)*aw)).sum()
}
fn cap(a: &Histogram, r: &Histogram, offer: Option<&[u8]>, e: u64) -> u64 {
    let aw: u64 = a.values().sum();
    let rw: u64 = r.values().sum();
    if rw==0 { aw } else { aw.min((aw*(rw-score(r,offer))+e)/rw) }
}

fn main() {
    let mut real = Histogram::new();
    for (z,w) in SETUP {
        if z>=2 || w==0 { continue; }
        for prior in [false,true] {
            for _ in [false,true] {
                let (body,n)=source(z,prior);
                let mut writer = at_cut(body);
                let bytes = writer.advance(Transfer::Progress(n)).to_vec();
                *real.entry(bytes).or_default()+=w;
            }
        }
    }
    let profile = [
        Observation {chunk:vec![1,0],tickets:2}, Observation {chunk:vec![99],tickets:0},
        Observation {chunk:vec![0],tickets:4}, Observation {chunk:vec![1,0],tickets:3}
    ];
    let reference = histogram(&profile);
    assert_eq!((real.values().sum::<u64>(),reference.values().sum::<u64>()),(16,9));
    let (forward,reverse)=(excess(&real,&reference),excess(&reference,&real));
    let error=forward.max(reverse);
    assert_eq!((forward,reverse),(26,26));
    // The total variation certificate holds for every subset of the public support.
    let labels:[&[u8];3]=[&[0],&[1,0],&[99]];
    for mask in 0..8 {
        let hits=|h:&Histogram| labels.iter().enumerate().filter(|(i,_)|mask & (1<<i)!=0)
            .map(|(_,bytes)|h.get(*bytes).copied().unwrap_or(0)).sum::<u64>();
        assert!((9*hits(&real)).abs_diff(16*hits(&reference))<=error);
    }
    let winner=commit(OWNER,CAP,&[0,0],&profile).unwrap();
    assert_eq!(winner.published(),[1,0]);
    for offer in (0..=CAP).map(|body| Some((body+26).to_be_bytes()[2..].to_vec())).chain([None]) {
        let b=offer.as_deref();
        assert!((9*score(&real,b)).abs_diff(16*score(&reference,b))<=error);
        assert!(16-score(&real,b)<=cap(&real,&reference,b,error));
    }
    let b=Some(winner.published());
    assert_eq!((score(&reference,b),score(&real,b),cap(&real,&reference,b,error)),(5,6,10));
    // The bound uses only these lower counts, the eligible total and the reference.
    let known:Histogram=[(vec![0],7),(vec![1,0],5)].into();
    assert!(known.iter().all(|(x,w)|*w<=real.get(x).copied().unwrap_or(0)));
    let common:u64=known.iter().map(|(x,&w)| (w*9).min(reference.get(x).copied().unwrap_or(0)*16)).sum();
    let coverage_allowance=16*9-common;
    assert_eq!((common,coverage_allowance),(108,36));
    assert!(error<=coverage_allowance);
    assert_eq!(cap(&real,&reference,b,coverage_allowance),11);
    assert_eq!(cap(&real,&Histogram::new(),b,0),16);
    let scaled:Histogram=[(vec![0],5),(vec![1,0],3)].into();
    assert_eq!((excess(&real,&scaled),excess(&scaled,&real)),(0,0));

    let (mut misses,mut feedback,mut private_only,mut stopped)=(0,0,0,0);
    let (mut fallback_public,mut fallback_private,mut public,mut private)=(0,0,0,0);
    for (z,w) in SETUP {
        for p in [false,true] {
            for fresh in [false,true] {
                if z==2 { stopped+=w; continue; }
                let (changed,wrong_recipient)=if z==3 {
                    if fresh {fallback_public+=w;}else{fallback_private+=w;}
                    (fresh,true)
                } else {
                    let (body,n)=source(z,p);
                    let pair=acknowledged(&mut at_cut(body),&mut at_cut(CAP),n,CAP,&winner);
                    assert_eq!(pair.owner,OWNER);
                    let miss=pair.source!=pair.peer;
                    let different_feedback=z==0 && p && !fresh;
                    let recipient=if z==0 && fresh {(1,8)}else{OWNER};
                    if miss {misses+=w;}else if different_feedback {feedback+=w;}else if recipient!=OWNER {private_only+=w;}
                    (miss||different_feedback,recipient!=OWNER)
                };
                if changed {public+=w;}else if wrong_recipient {private+=w;}
            }
        }
    }
    assert_eq!((misses,feedback,private_only,stopped),(10,3,3,8));
    assert_eq!((fallback_public,fallback_private,public,private),(2,2,15,5));
    assert_eq!(cap(&real,&reference,b,coverage_allowance)+feedback+fallback_public,16);
    println!("9 reference vs 16 actual tickets, excess 26, 231 suffixes and wait checked; partial overlap 108/144, allowance 36; 10 header misses, public 15 (cap 16), private 5, stopped 8 of 28");
}
