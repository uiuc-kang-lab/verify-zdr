// Expose the already-proved initial directional facts while borrowing the pair.
verus! {
impl<P:Primitives> Pair<P> {
    pub proof fn real_initial(&self)
        requires self.valid(),self.stage()==Phase::Request,
        ensures crate::handshake::matching(self.client(),self.server()),
            self.client().send_key()==self.server().receive_key(),self.server().send_key()==self.client().receive_key(),
            self.client().send_counter()==0,self.server().send_counter()==0,
            self.client().receive_counter()==0,self.server().receive_counter()==0,
    {self.client.handoff_counters();self.server.handoff_counters();}
}
}
