// Users can schedule either endpoint but cannot access the game or driver fields.
pub use flight_stream::flight_history::{AppResult, In, Out, TrafficOracle};
use flight_stream::flight_history::query_driver::Input;

verus! {
impl<G: HandshakeOracle, P: PublicProjection> Sessions<G, P> {
    pub closed spec fn applications(&self) -> Seq<(Call, In, Out)> { self.readers.applications() }
    pub closed spec fn application_label(&self, ch: Input, id: usize) -> Call { self.readers.application_label(ch,id) }
    pub closed spec fn application_phase(&self, ch: Input, id: usize) -> flight_stream::flight_history::query_driver::AppPhase { self.readers.application_phase(ch,id) }
    pub closed spec fn application_spent(&self, ch: Input, id: usize) -> bool { self.readers.application_spent(ch,id) }
}

impl<G: TrafficOracle, P: PublicProjection> Sessions<G, P> {
    pub fn application(&mut self, id: usize, input: In) -> (result: Option<AppResult>)
        requires old(self).valid(),
        ensures final(self).valid(),
            (result matches Some(r) ==> final(self).application_phase(input.channel_spec(), id) == r.output.phase(input.channel_spec())), final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(), final(self).sent() == old(self).sent(),
            final(self).registered() == old(self).registered(), final(self).read_bytes() == old(self).read_bytes(),
            final(self).writer_slots() == old(self).writer_slots(), final(self).limit() == old(self).limit(),
            final(self).epoch_limit() == old(self).epoch_limit(),
            forall|i: usize| #[trigger] final(self).cursor(i) == old(self).cursor(i),
            forall|c: usize| #[trigger] final(self).slot(c) == old(self).slot(c),
            flight_stream::flight_history::exact_transition(old(self).applications(), final(self).applications(),
                old(self).ready_for(input.channel_spec(), id), old(self).application_label(input.channel_spec(), id),
                final(self).application_spent(input.channel_spec(), id), id, input, result),
    {
        self.readers.application(id, input)
    }
}
}
