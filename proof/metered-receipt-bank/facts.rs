verus! {
pub proof fn capture_facts<D:Hash>(c:&Capture)
    requires c.valid::<D>(),
    ensures 26<=c.limit()<=61466,c.bytes().len()<=c.limit(),c.published()<=36,
        c.published()>0 ==> c.bytes().len()==c.limit(),c.hashed()==(c.published()>4) {}
}
