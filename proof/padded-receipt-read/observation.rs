// Proof-only observation added to the original padded receipt module.
pub open spec fn observation(before:Seq<u8>,after:Seq<u8>,expected:Seq<u8>,ok:bool)->bool {
    let delta=after.skip(before.len() as int);
    &&& after==before+delta && delta.len()<=36
    &&& ok==(delta==effects::frame(expected))
    &&& exists|r:Result<usize,effects::Error>,b:Seq<u8>| b.len()==32 &&
        #[trigger] effects::frame_read(r,delta,b,32) && ok==(r==Ok(32usize) && b==expected)
}

proof fn observe(before:Seq<u8>,after:Seq<u8>,expected:Seq<u8>,result:Result<usize,effects::Error>,b:Seq<u8>)
    requires expected.len()==32,b.len()==32,
        exists|w:Seq<u8>| after==before+w && #[trigger] effects::frame_read(result,w,b,32),
    ensures observation(before,after,expected,result==Ok(32usize) && b==expected),
{
    let w=choose|w:Seq<u8>| after==before+w && #[trigger] effects::frame_read(result,w,b,32);
    assert(w =~= after.skip(before.len() as int));
    if let Ok(n)=result {
        assert(w.skip(4) =~= b.take(n as int));
        assert(effects::frame(expected).skip(4) =~= expected);
        if n==32 {assert(b.take(n as int) =~= b);}
    }
    assert(w.len()<=36);
    assert((w==effects::frame(expected))==(result==Ok(32usize) && b==expected));
}
