// Executable projection of the two wire packets already retained in Channel.
verus! {
impl<P:Primitives> Channel<P> {
    pub fn handshake_packets(&self)->(packets:[[u8;48];2])
        ensures self.transcript()==seq![packets[0]@,packets[1]@],
    { [self.first,self.second] }
}
}
