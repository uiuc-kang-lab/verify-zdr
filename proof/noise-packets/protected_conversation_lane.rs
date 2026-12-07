verus! {
impl Lane {
    pub(crate) fn ready_response(&self)->(v:Option<Vec<u8>>)
        requires self.valid(),
        ensures v.is_some()==(self.stage()==Stage::Reading(Phase::Response) && self.read_cut()==Some(ReadStatus::Ready)),
            v matches Some(b) ==> b@==self.prefix().skip(4),
    {
        match &self.state { State::Read(Phase::Response,r)=>r.ready_payload(), _=>None }
    }
}
}
