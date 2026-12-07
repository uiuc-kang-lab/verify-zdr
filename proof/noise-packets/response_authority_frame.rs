verus! {
impl FrameRead {
    pub(crate) fn ready_payload(&self) -> (v: Option<Vec<u8>>)
        requires self.valid(),
        ensures v.is_some() == (self.state() == ReadStatus::Ready),
            v matches Some(b) ==> b@ == self.prefix().skip(4),
    {
        if !matches!(self.status(), ReadStatus::Ready) { return None; }
        let mut b = Vec::new();
        b.extend_from_slice(&self.bytes[4..]);
        Some(b)
    }
}
}
