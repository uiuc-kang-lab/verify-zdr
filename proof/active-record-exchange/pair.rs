// This proof-only accessor is checked in the source module defining Pair::valid.
verus! {
impl<P: Primitives> Pair<P> {
    pub proof fn active_handshake(&self)
        requires self.valid(),
        ensures crate::handshake::matching(self.client(), self.server()),
    {}
}
}
