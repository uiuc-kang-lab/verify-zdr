// Appended inside the source handoff module, where the pair retains both channels.
verus! {
impl<P: Primitives> Pair<P> {
    pub fn borrow_channels(&self)->(v:(&Channel<P>,&Channel<P>))
        ensures *v.0==self.client(), *v.1==self.server(),
    { (&self.client,&self.server) }
}
}
