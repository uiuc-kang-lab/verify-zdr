// Included in sequential_driver. This borrow exposes just the public Format output.
verus! {
impl<V,P:PacketPort> Reached<V,P> {
    pub fn public_label(&self)->(out:&[V])
        ensures out@==self.row().start.0,
    { self.history.as_slice() }
}
}
