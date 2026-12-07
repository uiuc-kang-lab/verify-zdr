use vstd::prelude::*;
use crate::blocks::{Oracle,Table,Point};

verus! {
pub struct PublicTable(pub Vec<(u128,u32)>);
pub open spec fn uniform(a:[u8;64],n:nat,c:u32)->bool { forall|i:int| 0<=i<64 ==> #[trigger] a@[i]==((n as u8)^(c as u8)) }
pub open spec fn fixture_block(n:nat,c:u32)->[u8;64] {
    choose|a:[u8;64]| #[trigger] uniform(a,n,c)
}
impl Oracle for PublicTable {
    open spec fn table(&self)->Table { |n:nat,c:u32| fixture_block(n,c) }
    open spec fn calls(&self)->Seq<Point> { self.0@.map(|i:int,x:(u128,u32)| (x.0 as nat,x.1)) }
    fn fetch(&mut self,n:u128,c:u32)->(out:[u8;64]) {
        let ghost before=self.calls();
        self.0.push((n,c));
        assert(self.calls()=~=before.push((n as nat,c)));
        let out=[(n as u8)^(c as u8);64];
        assert(forall|i:int| 0<=i<64 ==> #[trigger] out@[i]==((n as u8)^(c as u8)));
        assert(uniform(out,n as nat,c));
        assert(exists|a:[u8;64]| #[trigger] uniform(a,n as nat,c));
        assert(out=~=fixture_block(n as nat,c));
        out
    }
}
}
