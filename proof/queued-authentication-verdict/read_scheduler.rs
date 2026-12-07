verus! {
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub fn ready_client_response(&self,id:usize)->(out:Option<Vec<u8>>) requires self.valid(),
        ensures out matches Some(v) ==> self.position(Side::Client,id)==Position::Application(Stage::Reading(application_frame::Phase::Response))
            && v@==self.prefix(Side::Client,id).skip(4) &&
            (self.owned_lane(Side::Client,id) matches Some(l) && l.read_cut()==Some(ReadStatus::Ready)),
    {
        if id>=self.clients.seats.len() {return None;}
        assert(self.clients.seats@[id as int].fits(Side::Client,id));
        match &self.clients.seats[id] {Seat::Application(l)=>l.ready_response(),_=>None}
    }
}
}
