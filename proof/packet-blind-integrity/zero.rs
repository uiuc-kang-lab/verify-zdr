// Included in the same module as the byte-for-byte numerical source excerpt.
verus! {
pub proof fn block_zero_equation(key:Seq<u8>)
    ensures block(key,0)==Seq::new(64,|i:int|{
        let s=initial(key,0);
        let w=rounds(s,10)[i/4].wrapping_add(s[i/4]);
        (w>>(8*(i%4)) as u32) as u8
    }) { reveal(block); }
}
