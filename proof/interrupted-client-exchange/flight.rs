// Appended as a ghost lemma inside the pinned concrete Noise module.
verus! {
impl<P:Primitives> Channel<P> {
    pub proof fn interrupted_flight_lengths(&self)
        ensures self.transcript().len()==2,self.transcript()[0].len()==48,self.transcript()[1].len()==48,
    {}
}
}
