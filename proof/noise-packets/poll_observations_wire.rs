pub mod poll_observations;
use poll_observations::{Book as PollBook,Grant,Route,Stamp,Current,Projected};
#[cfg(verus_keep_ghost)] use poll_observations::certified;
verus! {
pub struct ObservedEpoch<'a>{ready:ExternalReady,grant:Grant<'a>}
impl ExternalReady {
    /// The scheduling registrar associates a public worker with the actual
    /// addressed, released-key continuation. It acquires no private owner.
    pub fn register_poll_worker<'a>(self,book:&mut PollBook<'a>,worker:usize)->(e:ObservedEpoch<'a>)
        requires self.valid(),old(book).valid(),
        ensures final(book).valid(),e.ready()==self,e.key().context==self.assignment().context,e.key().worker==worker,
            e.key().row==old(book).rows().len(),final(book).rows()==old(book).rows().push(final(book).rows().last()),
            final(book).rows().last().key()==e.key(),
    {
        let grant=book.register(self.assignment.context,worker);
        ObservedEpoch{ready:self,grant}
    }
}
impl<'a> ObservedEpoch<'a>{
    pub closed spec fn ready(&self)->ExternalReady{self.ready}
    pub closed spec fn key(&self)->Route{self.grant.key()}
    pub fn route(&self)->(r:Route) ensures r==self.key(),{self.grant.public()}
    pub fn status(&self)->(r:ReadState) requires self.ready().valid(), ensures r==self.ready().state(),{self.ready.read_status()}
    pub fn receive(&mut self,t:Transfer<&[u8]>)->(b:bool)
        requires old(self).ready().valid(),
        ensures final(self).ready().valid(),final(self).key()==old(self).key(),final(self).ready().assignment()==old(self).ready().assignment(),
            final(self).ready().material()==old(self).ready().material(),
            b==(old(self).ready().state() is Need),
    {self.ready.read(t)}
}
pub struct ObservedAnswer{answer:ScheduledAnswer,stamps:Ghost<Seq<Stamp>>}
impl ObservedAnswer{
    pub closed spec fn answer(&self)->ScheduledAnswer{self.answer}
    pub closed spec fn returns(&self)->Seq<Stamp>{self.stamps@}
    pub fn into_writer(self)->(w:ExternalWriter) ensures w==self.answer().answer().writer(),{self.answer.into_writer()}
}
}
