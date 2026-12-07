verus! {
impl<G: TrafficOracle, P: PublicProjection, H: Digest> Scheduler<G,P,H> where G::Reply: SecondReply {
    fn consume_request(&mut self, ctx: usize) -> (r: Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),
            r.is_none() ==> final(self).applications() == old(self).applications(),
            r matches Some(v) ==> {
                let entry = final(self).applications().last();
                &&& final(self).applications() == old(self).applications().push(entry)
                &&& entry.0.channel == Input::ResponderReceive && entry.0.context == ctx
                &&& (entry.1 matches In::ReceiveRequest(u) && u@ == v@) && entry.2 == Out::Silent
                &&& v@ == old(self).prefix(Side::Server,ctx).skip(4)
                &&& old(self).position(Side::Server,ctx) == Position::Application(Stage::Reading(application_frame::Phase::Request))
                &&& final(self).position(Side::Server,ctx) == Position::Application(Stage::ResponseInput)
            },
    {
        if ctx >= self.services.seats.len() { return None; }
        assert(self.services.seats@[ctx as int].fits(Side::Server,ctx));
        let Seat::Application(l) = &self.services.seats[ctx] else { return None; };
        let Some(ciphertext) = l.ready_request() else { return None; };
        let Seat::Application(mut lane) = self.services.replace(ctx,Seat::Closed) else { return None; };
        lane.received::<G,P,H>(&mut self.sessions);
        let consumed = matches!(lane.status(),Stage::ResponseInput);
        self.services.replace(ctx,Seat::Application(lane));
        if consumed { Some(ciphertext) } else { None }
    }
}
}
