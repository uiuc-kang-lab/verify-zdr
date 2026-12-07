use confined_inference::scheduled_external_polls::{NextPoll,Polls,Phase as PollPhase};
#[cfg(verus_keep_ghost)]
use confined_inference::scheduled_external_polls::{trace_ok,recorded};
use confined_producer::ScheduledProducer;
verus! {
/// Only the inherited one-use ciphertext writer is executable.
pub struct ScheduledAnswer {
    answer:PublicAnswer, seen:Ghost<Seq<Option<bool>>>, issued:Ghost<Seq<Option<bool>>>, state:Ghost<PollPhase>,
}
impl ScheduledAnswer {
    pub closed spec fn answer(&self)->PublicAnswer {self.answer}
    pub closed spec fn seen(&self)->Seq<Option<bool>> {self.seen@}
    pub closed spec fn issued(&self)->Seq<Option<bool>> {self.issued@}
    pub closed spec fn state(&self)->PollPhase {self.state@}
    pub fn into_writer(self)->(w:ExternalWriter) ensures w==self.answer().writer(),{self.answer.into_writer()}
}
}
