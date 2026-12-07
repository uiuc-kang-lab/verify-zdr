//! Fixed-width token copying for the bounded (261-word) encoder.
use vstd::prelude::*;

verus! {
#[inline(always)]
fn select(active:bool, yes:u32, no:u32)->(word:u32)
    ensures word==if active {yes} else {no},
{
    let mask=core::hint::black_box(0u32.wrapping_sub(active as u32));
    assert(mask==if active {u32::MAX} else {0});
    let word=no ^ ((yes ^ no) & mask);
    assert(word==if active {yes} else {no}) by(bit_vector)
        requires word==no ^ ((yes ^ no) & mask), mask==if active {u32::MAX} else {0};
    word
}

// A source past the array selects the supplied literal token. A destination
// past the array preserves all output words. One credit pays
// for one full gather and one full output sweep, including a padding call.
#[inline(never)]
pub fn transfer(scratch:&[u32;261], source:usize, literal:u32, out:&mut [u32;261], dest:usize, left:&mut usize)
    requires *old(left)>0,
    ensures *final(left)+1==*old(left),
        forall|j:int| 0<=j<261 ==> #[trigger] final(out)@[j]==
            if j==dest {if source<261 {scratch@[source as int]} else {literal}} else {old(out)@[j]},
{
    let mut token=literal;
    let mut i=0usize;
    while i<261
        invariant i<=261,token==if source<i {scratch@[source as int]} else {literal},
        decreases 261-i,
    {
        token=select(i==source,scratch[i],token);
        i+=1;
    }
    i=0;
    while i<261
        invariant i<=261,
            forall|j:int| 0<=j<261 ==> #[trigger] out@[j]==if j<i && j==dest {token} else {old(out)@[j]},
        decreases 261-i,
    {
        out[i]=select(i==dest,token,out[i]);
        i+=1;
    }
    *left-=1;
}

// Preserve all previous output on capacity failure. A failed piece consumes
// no credit, leaving its unused operations for the record finalizer.
pub fn append(scratch:&[u32;261], len:usize, out:&mut [u32;261], used:usize, left:&mut usize)->(fits:bool)
    requires len<=261,used<=261,used+len<=261 ==> len<=*old(left),
    ensures fits==(used+len<=261),
        *final(left)==if fits {*old(left)-len} else {*old(left) as int},
        forall|j:int| 0<=j<261 ==> #[trigger] final(out)@[j]==
            if fits && used<=j<used+len {scratch@[j-used]} else {old(out)@[j]},
{
    if len>261-used { return false; }
    let mut i=0usize;
    while i<len
        invariant i<=len,used+len<=261,len<=*old(left),*left+i==*old(left),
            forall|j:int| 0<=j<261 ==> #[trigger] out@[j]==
                if used<=j<used+i {scratch@[j-used]} else {old(out)@[j]},
        decreases len-i,
    {
        transfer(scratch,i,0,out,used+i,left);
        i+=1;
    }
    true
}

pub fn finish(scratch:&[u32;261], out:&mut [u32;261], left:&mut usize)
    ensures *final(left)==0,final(out)@==old(out)@,
{
    while *left>0
        invariant out@==old(out)@,
        decreases *left,
    {
        transfer(scratch,261,0,out,261,left);
        assert(out@ =~= old(out)@);
    }
}
}
