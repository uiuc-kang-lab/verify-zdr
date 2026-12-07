// This endpoint-side operation can emit only the buffer already owned by the continuation.
verus! {
impl Buffer {
    pub(crate) fn publish<I:Io>(&self,io:&mut I)->(flushed:bool)
        ensures final(io).received()==old(io).received(),
            confined_boundary::effects::extension(old(io).observed(),final(io).observed(),self.wire()),
            flushed ==> final(io).observed()==old(io).observed()+self.wire(),
    {
        io.write_all(&self.wire) && io.flush()
    }
}
}
