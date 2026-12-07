// The encoder's actual retained record and the last concrete handler invocation.
verus! {
impl<T:Transport,A:Handler> ServiceEndpoint<T,A> {
    pub open spec fn delivery_backed(&self)->bool {
        self.source_open() matches Some(w) ==> {
            &&& self.spent() && w.selected.len()>=10
            &&& exists|output:Seq<u8>,done:Completion|
                self.producer().last_observed()==Some((w.record.skip(9),output,done))
                && composition::selected(done,output,w.selected[9],w.selected.skip(10))
        }
    }
}
impl LiveOrigins {
    pub open spec fn current<T:Transport,A:Handler>(&self,s:ServiceEndpoint<T,A>,pending:Option<PrivateResponse>)->bool {
        &&& self.qopen matches Some(q) ==> (s.source_open() matches Some(w) && q.wire==w.wire && q.record==w.record)
        &&& self.rsend matches Some(r) ==> (match (s.source_open(),r.service_input) {
            (Some(w),Some(q)) => r.named==w.selected && q.wire==w.wire && q.record==w.record,
            _=>false,
        })
        &&& self.ropen matches Some(o) ==> (pending matches Some(p) && p.record@==o.record)
    }
}
}
