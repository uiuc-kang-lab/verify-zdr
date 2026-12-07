verus! {
impl<S:Raw,M:Monitor> Session<S,M>{
    pub fn committed_tail(&self,n:usize)->(part:alloc::vec::Vec<u8>)
        requires self.valid(), n<=self.ticket().head().done(),
        ensures ({
            let h=self.ticket().head();part@==h.wire().subrange(h.done() as int-n as int,h.done() as int)
        }),
    { self.active.h.committed_tail(n) }
}
}
