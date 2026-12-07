// This module is staged inside the private functionality. Its caller can
// retain the public count, but submission consumes the original response gate.
pub mod v3 {
use super::*;
verus! {
pub struct Disclosure {
    pub address: (usize, usize),
    pub record_bytes: usize,
}
pub struct Prepared<'a,L:Loader,K:Selection,C:nk::Primitives> {
    held: PrivateResult<'a,L,K>,
    gate: ReplyGate<'a,C>,
}
impl<'a,L:Loader,K:Selection,C:nk::Primitives> Prepared<'a,L,K,C> {
    pub closed spec fn result(&self)->Pending<'a,L,K> { self.held.pending() }
    pub closed spec fn gate(&self)->ReplyGate<'a,C> { self.gate }
    pub open spec fn valid(&self)->bool {
        self.result().valid() && self.gate().request().valid()
            && self.gate().address()==self.result().answer().address
    }

    // The simulator chooses whether to submit this length. A wrong choice
    // cannot produce a response or authorize a private delivery.
    pub fn submit<I:Io>(self, io:&mut I, choice:Disclosure)
        ->(r:Result<(PrivateResult<'a,L,K>,ReplySent<'a>),Error>)
        requires self.valid(),
        ensures final(io).received()==old(io).received(),
            choice.address!=self.gate().address() || choice.record_bytes!=self.result().answer().record@.len()
                ==> r is Err && final(io).observed()==old(io).observed(),
            r matches Ok((held,sent)) ==> held.pending()==self.result()
                && sent.address()==self.gate().address() && sent.bytes()==self.result().answer().record@.len()
                && final(io).observed()==old(io).observed()+peer::response(self.gate().request().original(),(sent.bytes()-10) as nat),
    {
        if choice.record_bytes!=self.held.pending.value.record.len() {return Err(Error::Protocol);}
        let sent=self.gate.emit(io,PublicResponseCopy{address:choice.address,record_bytes:choice.record_bytes})?;
        Ok((self.held,sent))
    }
}
impl<'a,'q,K:Selection,C:nk::Primitives> Received<'a,'q,K,C> {
    pub fn prepare_v3<L:Loader,F:FnMut()->bool>(self,checkpoint:&Checkpoint<L,K>,cache:&mut[u32],
        buffers:text::Buffers<'_>,cancelled:F)->(out:Option<(Disclosure,Prepared<'a,L,K,C>)>)
        requires checkpoint.valid(), self.witness().valid(), confined_inference::native_float::native_model(),
            forall|f:F| f.requires(()),
        ensures out matches Some((d,p)) ==> p.valid() && d.address==self.owner().address()
            && d.address==p.result().answer().address && d.record_bytes==p.result().answer().record@.len()
            && p.gate().request()==self.witness()
            && p.result().claim().source==checkpoint.bytes()
            && p.result().claim().request==seq![1u8]+self.id()+self.body(),
    {
        let (held,gate)=self.evaluate(checkpoint,cache,buffers,cancelled)?;
        let event=Disclosure{address:gate.address,record_bytes:held.pending.value.record.len()};
        Some((event,Prepared{held,gate}))
    }
}
}
}
