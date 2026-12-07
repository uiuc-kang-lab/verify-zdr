//! Enrollment consumes the pre-command roster and retains its own full NK transport.
use crate::adapter::Enrolled;
use std::collections::BTreeMap;

type Callback<S> = fn(&mut S, Option<&[u8]>) -> Vec<u8>;

pub struct Entry<S> {
    pub private: S,
    pub callback: Callback<S>,
}

pub struct Reservation<S> {
    roster: BTreeMap<usize, Entry<S>>,
    who: usize,
    id: [u8; 8],
    cap: usize,
    padded: bool,
}

pub struct Running<S> {
    roster: BTreeMap<usize, Entry<S>>,
    who: usize,
    response: Option<Enrolled<()>>,
}

impl<S> Reservation<S> {
    pub fn reserve(roster: BTreeMap<usize, Entry<S>>, who: usize, id: [u8; 8], cap: usize, padded: bool) -> Option<Self> {
        roster.contains_key(&who).then_some(Self { roster, who, id, cap, padded })
    }

    pub fn provision(self, mut transport: snow::TransportState, prompt: &[u8], request_cap: usize) -> Option<(Running<S>, Vec<u8>)> {
        if !transport.is_initiator() || transport.receiving_nonce() != 0 || transport.sending_nonce() != 0 ||
            prompt.len() > request_cap || request_cap > 61440 || self.cap > 61440 {
            return None;
        }
        let record = [&[1u8], self.id.as_slice(), prompt].concat();
        let plain = if self.padded {
            if request_cap == 0 || self.cap == 0 { return None; }
            let mut raw = (record.len() as u32).to_be_bytes().to_vec();
            raw.extend_from_slice(&record);
            raw.resize(13 + request_cap, 0);
            raw
        } else { record };
        let mut wire = vec![0; 4 + plain.len() + 16];
        let n = transport.write_message(&plain, &mut wire[4..]).ok()?;
        if n != wire.len()-4 { return None; }
        wire[..4].copy_from_slice(&(n as u32).to_be_bytes());
        let response = Enrolled { owner: self.who, local: (), transport, id: self.id, cap: self.cap, padded: self.padded };
        Some((Running { roster: self.roster, who: self.who, response: Some(response) }, wire))
    }
}

impl<S> Running<S> {
    pub fn call(&mut self, who: usize, frame: &[u8]) -> Option<Vec<u8>> {
        let entry = self.roster.get_mut(&who)?;
        let response = if who == self.who {
            self.response.take().and_then(|held| held.receive(frame, |_, (), record| record.to_vec()))
        } else { None };
        Some((entry.callback)(&mut entry.private, response.as_deref()))
    }
    pub fn private(&self, who: usize) -> Option<&S> {
        self.roster.get(&who).map(|entry| &entry.private)
    }
}
