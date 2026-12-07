verus! {
impl Lane {
    pub fn ready_response(&self)->(out:Option<Vec<u8>>) requires self.valid(),
        ensures out matches Some(v) ==> self.stage()==Stage::Reading(Phase::Response)
            && self.read_cut()==Some(ReadStatus::Ready) && v@==self.prefix().skip(4),
    {
        match &self.state {
            State::Read(Phase::Response,r)=>r.body_when_ready(),
            _=>None,
        }
    }
}
}
