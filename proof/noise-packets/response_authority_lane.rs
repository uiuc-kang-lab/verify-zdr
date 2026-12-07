verus! {
impl Lane {
    pub(crate) fn ready_request(&self) -> (v: Option<Vec<u8>>)
        requires self.valid(),
        ensures v.is_some() == (self.stage() == Stage::Reading(Phase::Request)
            && self.read_cut() == Some(ReadStatus::Ready)),
            v matches Some(b) ==> b@ == self.prefix().skip(4),
    {
        match &self.state {
            State::Read(Phase::Request, r) => r.ready_payload(),
            _ => None,
        }
    }
}
}
