verus! {
impl<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor> Lane<P,N,H,I,S,M>{
    pub fn committed_tail(&self,n:usize)->(part:alloc::vec::Vec<u8>)
        requires self.valid(),self.active().is_some(),n<=self.active().unwrap().ticket().head().done(),
        ensures ({
            let h=self.active().unwrap().ticket().head();
            part@==h.wire().subrange(h.done() as int-n as int,h.done() as int)
        }),
    {proof{active_guard(*self);}self.pending.as_ref().unwrap().session.committed_tail(n)}
}
}
