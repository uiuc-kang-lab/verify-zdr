mod read;
use vstd::prelude::*;
verus! {
pub struct Marker(pub u8);
impl read::Stop for Marker {
    open spec fn rule(&self)->read::Rule {|s:Seq<u8>|s.len()>0 && s.last()==self.0}
    fn stop(&self,seen:&[u8])->(yes:bool) {
        if seen.len()==0 {false} else {seen[seen.len()-1]==self.0}
    }
}
}
fn main() {
    for payload in [vec![],vec![9,8,7],vec![5;61_470]] {
        let frame:Vec<u8>=(payload.len() as u32).to_be_bytes().into_iter().chain(payload.iter().copied()).collect();
        for marker in [0,5,255] {
            for budget in [0,1,3,4,frame.len()] {
                let got=read::read(&Marker(marker),&payload,budget);
                let n=frame[..budget].iter().position(|b|*b==marker).map_or(budget,|i|i+1);
                assert_eq!(got.bytes,&frame[..n]);assert_eq!(got.body_reads,n.saturating_sub(4));
            }
        }
    }
}
