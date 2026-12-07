// ReadPool keeps its input slots and invokes the history that allocated them.
use flight_stream::flight_history::{AppResult, In, Out, TrafficOracle};

verus! {
impl<G: HandshakeOracle, P: PublicProjection> ReadPool<G, P> {
    pub closed spec fn applications(&self) -> Seq<(Call, In, Out)> { self.history.applications() }
    pub closed spec fn application_label(&self, ch: Input, id: usize) -> Call { self.history.application_label(ch,id) }
    pub closed spec fn application_phase(&self, ch: Input, id: usize) -> flight_stream::flight_history::query_driver::AppPhase { self.history.application_phase(ch,id) }
    pub closed spec fn application_spent(&self, ch: Input, id: usize) -> bool { self.history.application_spent(ch,id) }
}

impl<G: TrafficOracle, P: PublicProjection> ReadPool<G, P> {
    pub fn application(&mut self, id: usize, input: In) -> (result: Option<AppResult>)
        requires old(self).valid(),
        ensures final(self).valid(),
            (result matches Some(r) ==> final(self).application_phase(input.channel_spec(), id) == r.output.phase(input.channel_spec())), final(self).limits_unchanged(old(self)),
            final(self).outputs() == old(self).outputs(), final(self).exchanges() == old(self).exchanges(),
            final(self).registered() == old(self).registered(), final(self).stored_bytes() == old(self).stored_bytes(),
            forall|c: usize| #[trigger] final(self).slot(c) == old(self).slot(c),
            flight_stream::flight_history::exact_transition(old(self).applications(), final(self).applications(),
                old(self).permitted(input.channel_spec(), id), old(self).application_label(input.channel_spec(), id),
                final(self).application_spent(input.channel_spec(), id), id, input, result),
    {
        self.history.application(id, input)
    }
}
}
