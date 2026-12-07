//! Bounded, append-only records of K/V bit patterns, one record per decode position.
//! The caller chooses the ordering of layers, heads, K and V inside a record.
use vstd::prelude::*;
use crate::session::{Session, SessionError};
verus! {
pub struct KvCache<'a> {
    storage: Session<'a>,
    width: usize,
}
impl<'a> KvCache<'a> {
    pub closed spec fn valid(&self) -> bool { self.storage.valid() && self.width > 0 }
    pub closed spec fn written(&self) -> Seq<u32> { self.storage.written() }
    pub closed spec fn is_active(&self) -> bool { self.storage.is_active() }
    pub closed spec fn record_words(&self) -> int { self.width as int }
    pub closed spec fn capacity_words(&self) -> int { self.storage.contents().len() as int }
    pub closed spec fn cleared(&self) -> bool {
        forall|i: int| 0 <= i < self.storage.contents().len()
            ==> #[trigger] self.storage.contents()[i] == 0
    }

    pub proof fn properties(&self)
        requires self.valid(),
        ensures self.record_words() > 0,
            0 <= self.written().len() <= self.capacity_words() <= usize::MAX,
    { self.storage.properties(); }

    pub fn new(cells: &'a mut [u32], record_words: usize)
        -> (result: Result<Self, SessionError>)
        ensures match result {
            Ok(c) => c.valid() && c.written().len() == 0 && !c.is_active()
                && c.record_words() == record_words && c.capacity_words() == old(cells)@.len(),
            Err(_) => record_words == 0,
        },
    {
        if record_words == 0 { return Err(SessionError::InvalidRecord); }
        let storage = Session::new(cells);
        proof { storage.properties(); }
        Ok(Self { storage, width: record_words })
    }

    pub fn begin(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active(), final(self).written().len() == 0,
            final(self).cleared() == old(self).cleared(),
            final(self).record_words() == old(self).record_words(),
            final(self).capacity_words() == old(self).capacity_words(),
    { self.storage.begin(); }

    pub fn append(&mut self, record: &[u32]) -> (result: Result<(), SessionError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active() == old(self).is_active(),
            final(self).record_words() == old(self).record_words(),
            final(self).capacity_words() == old(self).capacity_words(),
            (result is Ok) <==> (old(self).is_active() && record@.len() == old(self).record_words()
                && record@.len() <= old(self).capacity_words() - old(self).written().len()),
            match result {
                Ok(()) => final(self).written() == old(self).written() + record@,
                Err(_) => final(self).written() == old(self).written(),
            },
    {
        proof { self.storage.properties(); }
        if record.len() != self.width { return Err(SessionError::InvalidRecord); }
        self.storage.append_record(record)
    }

    pub fn read(&self, position: usize, channel: usize) -> (result: Result<u32, SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active() && channel < self.record_words()
                && position as int * self.record_words() + channel < self.written().len()),
            match result {
                Ok(word) => word == self.written()[position as int * self.record_words() + channel],
                Err(_) => true,
            },
    {
        proof { self.storage.properties(); }
        if channel >= self.width { return Err(SessionError::InvalidRecord); }
        let base = match position.checked_mul(self.width) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        let index = match base.checked_add(channel) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        self.storage.read(index)
    }

    /// Borrow one complete current-request record without exposing unused capacity.
    pub fn record<'b>(&'b self, position: usize) -> (result: Result<&'b [u32], SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active()
                && (position as int + 1) * self.record_words() <= self.written().len()),
            match result {
                Ok(words) => words@ == self.written().subrange(
                    position as int * self.record_words(),
                    (position as int + 1) * self.record_words()),
                Err(_) => true,
            },
    {
        proof { self.storage.properties(); }
        assert(position as int * self.record_words()
            < (position as int + 1) * self.record_words()) by (nonlinear_arith)
            requires self.record_words() > 0;
        let start = match position.checked_mul(self.width) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        assert((position as int + 1) * self.record_words()
            == start as int + self.record_words()) by (nonlinear_arith)
            requires start as int == position as int * self.record_words();
        self.storage.initialized_range(start, self.width)
    }

    /// Use for both completion and rejection. No automatic cleanup on Drop.
    pub fn finish(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), !final(self).is_active(), final(self).written().len() == 0,
            final(self).cleared(), final(self).record_words() == old(self).record_words(),
            final(self).capacity_words() == old(self).capacity_words(),
    { self.storage.finish(); proof { self.storage.properties(); } }
}
}
