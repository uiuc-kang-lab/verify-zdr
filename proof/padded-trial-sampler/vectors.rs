// Run the qualified byte-rank selector with erased row labels.
use sampled::wide::select;
use vstd::prelude::Ghost;
fn pick(weights:&[Vec<u8>],rank:&[u8])->Option<usize>{
    select::<()>(weights,rank,Ghost::assume_new())
}
fn main(){
    let weights=vec![vec![0],vec![2],vec![0],vec![3]];
    for i in 0u8..=255 {
        let want=match i {0..=1=>Some(1),2..=4=>Some(3),_=>None};
        assert_eq!(pick(&weights,&[i]),want);
    }
    let mut high=vec![0u8;97];high[96]=1; // 2^768
    let mut small=vec![0u8;97];small[0]=2;
    let wide=vec![small.clone(),high.clone(),vec![0u8;97],small.clone()];
    let mut rank=high.clone();
    for (offset,want) in [(0,Some(1)),(1,Some(1)),(2,Some(3)),(3,Some(3)),(4,None)]{
        rank[0]=offset;assert_eq!(pick(&wide,&rank),want);
    }
    let mut borrowed=vec![255u8;97];borrowed[96]=0;
    assert_eq!(pick(&wide,&borrowed),Some(1));
    assert_eq!(pick(&[],&[0]),None);
    assert_eq!(pick(&[vec![],vec![]],&[]),None);
}
