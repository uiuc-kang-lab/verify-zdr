// Read the same public key and prologue retained on the resident channel.
verus! {
impl<P:Primitives> Channel<P> {
    pub fn checkpoint_session(&self)->(s:Session)
        ensures s==self.session(),
    {self.session}
}
}
