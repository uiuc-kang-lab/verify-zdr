//! A response-ready ordinary initiator. The caller registers its private callback state.
pub struct Enrolled<S> {
    pub owner: usize,
    pub local: S,
    pub transport: snow::TransportState,
    pub id: [u8; 8],
    pub cap: usize,
    pub padded: bool,
}
impl<S> Enrolled<S> {
    pub fn receive<T>(mut self, frame: &[u8], step: impl FnOnce(usize, S, &[u8]) -> T) -> Option<T> {
        if !self.transport.is_initiator() || self.transport.receiving_nonce() != 0 {
            return None;
        }
        let (header, ct) = frame.split_at_checked(4)?;
        if ct.len() != u32::from_be_bytes(header.try_into().ok()?) as usize || !(16..=65535).contains(&ct.len()) {
            return None;
        }
        let mut plain = vec![0; ct.len() - 16];
        let n = self.transport.read_message(ct, &mut plain).ok()?;
        let raw = plain.get(..n)?;
        let record = if self.padded {
            if !(1..=61440).contains(&self.cap) || raw.len() != 14 + self.cap {
                return None;
            }
            let n = u32::from_be_bytes(raw[..4].try_into().ok()?) as usize;
            let (record, padding) = raw[4..].split_at_checked(n)?;
            if padding.iter().any(|&b| b != 0) { return None; }
            record
        } else { raw };
        if record.len() < 10 || record.len() - 10 > self.cap || record[0] != 2 ||
            record[1..9] != self.id || record[9] > 3 || (record[9] != 0 && record.len() != 10) {
            return None;
        }
        Some(step(self.owner, self.local, record))
    }
}
