use vstd::prelude::*;
use crate::{cuts,observer::{self,Reading}};

verus! {
pub open spec fn at_cut(word:Seq<u8>,end:Option<usize>,k:int)->Reading {
    let early=match end {
        Some(j) if 88<=j<=word.len()=>observer::latch(word.subrange(88,j as int),k),
        _=>None,
    };
    Reading{early,final_bytes:word}
}

// The evaluator takes just one directed byte stream and a recorded checkpoint
// offset. It rejects an absent, short, or out-of-range checkpoint.
pub fn verdict(word:&[u8],end:Option<usize>,bits:u16,k:usize)->(accepted:bool)
    requires bits<8192,k<=4,
    ensures accepted==observer::vote((bits>>8) as u8,bits as u8,k as int,at_cut(word@,end,k as int)),
{
    let x=(bits>>8) as u8;let y=bits as u8;
    assert(x<32 && bits as int==(x as int)*256+y as int) by(bit_vector)
        requires bits<8192u16,x==(bits>>8) as u8,y==bits as u8;
    proof {cuts::family(x,y);}
    let j=match end {None=>return false,Some(j)=>j};
    if j<88+k || j>word.len() || word.len()!=153+231+bits as usize {return false;}
    let ghost g=word@.subrange(88,j as int).take(k as int);
    proof {
        assert(g =~= word@.subrange(88,88+k as int));
        cuts::fibers(x,y,k as int,Some(g));
    }
    (k<1 || word[88]==0) && (k<2 || word[89]==0)
        && (k<3 || word[90]==1+x) && (k<4 || word[91]==y)
}
}
