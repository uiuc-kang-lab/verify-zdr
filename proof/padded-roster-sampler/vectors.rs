use sampled::factor::{pick,roster,Input};
use vstd::prelude::Ghost;
fn main() {
    let a=vec![vec![0],vec![2],vec![0],vec![3]];
    let b=vec![vec![1],vec![0],vec![2]];
    let limit=vec![vec![4]];
    let mut hist=[[0usize;12];16];
    for ra in 0..5u8 { for ka in 0..4u8 {for rb in 0..3u8 {for kb in 0..4u8 {
        let inputs=vec![
            Input{weights:a.clone(),rank:vec![ra],limit:limit.clone(),key:vec![ka]},
            Input{weights:b.clone(),rank:vec![rb],limit:limit.clone(),key:vec![kb]},
        ];
        let chosen=roster(&inputs,Ghost::assume_new()).unwrap();
        hist[chosen[0]*4+ka as usize][chosen[1]*4+kb as usize]+=1;
    }}}}
    for i in 0..16 {for j in 0..12 {assert_eq!(hist[i][j],(a[i/4][0]*b[j/4][0]) as usize);}}
    assert!(pick(Ghost::assume_new(),&a,&[5],&limit,&[0]).is_none());
    assert!(pick(Ghost::assume_new(),&a,&[0],&limit,&[4]).is_none());
    assert_eq!(roster(&[],Ghost::assume_new()),Some(vec![]));
    let invalid=Input{weights:vec![vec![0]],rank:vec![0],limit:limit.clone(),key:vec![0]};
    assert!(roster(&[invalid],Ghost::assume_new()).is_none());
    let mut width=vec![0u8;97]; width[96]=1;
    let mut key=vec![255u8;97];key[96]=0;
    let limits=vec![width];
    let picked=pick(Ghost::assume_new(),&a,&[3],&limits,&key).unwrap();
    assert_eq!((picked.context,picked.coordinate),(3,key.as_slice()));
}
