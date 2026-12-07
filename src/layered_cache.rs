//! Request-local K/V records in token-major, then layer-major order.
//! Every record is published atomically; reads cannot expose a previous request.
use vstd::prelude::*;
use crate::cache::KvCache;
use crate::session::SessionError;
verus! {
pub struct LayeredCache<'a> {
    storage: KvCache<'a>,
    layers: usize,
    capacity: usize,
    position: usize,
    next_layer: usize,
}
impl<'a> LayeredCache<'a> {
    pub closed spec fn valid(&self) -> bool {
        self.storage.valid()
            && self.layers > 0 && self.capacity > 0
            && self.storage.record_words() > 0
            && 0 <= self.storage.capacity_words() <= usize::MAX
            && self.position <= self.capacity && self.next_layer < self.layers
            && (self.position == self.capacity ==> self.next_layer == 0)
            && self.storage.capacity_words() == self.capacity as int * self.layers as int * self.storage.record_words()
            && self.storage.written().len() == (self.position as int * self.layers as int + self.next_layer as int) * self.storage.record_words()
            && (!self.storage.is_active() ==> self.position == 0 && self.next_layer == 0)
    }
    pub closed spec fn written(&self) -> Seq<u32> { self.storage.written() }
    pub closed spec fn is_active(&self) -> bool { self.storage.is_active() }
    pub closed spec fn layer_count(&self) -> int { self.layers as int }
    pub closed spec fn record_words(&self) -> int { self.storage.record_words() }
    pub closed spec fn capacity_words(&self) -> int { self.storage.capacity_words() }
    pub closed spec fn cleared(&self) -> bool { self.storage.cleared() }
    pub closed spec fn completed_positions(&self) -> int { self.position as int }
    pub closed spec fn pending_layer(&self) -> int { self.next_layer as int }
    pub closed spec fn position_capacity(&self) -> int { self.capacity as int }

    pub fn new(cells: &'a mut [u32], layers: usize, capacity: usize, record_words: usize)
        -> (result: Result<Self, SessionError>)
        ensures result.is_ok() == (layers > 0 && capacity > 0 && record_words > 0 &&
                layers as int * capacity <= usize::MAX &&
                (layers as int * capacity) * record_words == old(cells).len()),
            match result {
            Ok(c) => c.valid() && !c.is_active() && c.written().len() == 0
                && c.layer_count() == layers && c.position_capacity() == capacity
                && c.record_words() == record_words,
            Err(_) => true,
        },
    {
        if layers == 0 || capacity == 0 || record_words == 0 {
            return Err(SessionError::InvalidRecord);
        }
        let records = match layers.checked_mul(capacity) {
            Some(n) => n, None => return Err(SessionError::InvalidRecord),
        };
        let words = match records.checked_mul(record_words) {
            Some(n) => n, None => return Err(SessionError::InvalidRecord),
        };
        if cells.len() != words { return Err(SessionError::InvalidRecord); }
        let storage = match KvCache::new(cells, record_words) {
            Ok(s) => s, Err(e) => return Err(e),
        };
        proof { storage.properties(); }
        assert(capacity as int * layers as int == layers as int * capacity as int) by (nonlinear_arith);
        assert(storage.capacity_words() == capacity as int * layers as int * storage.record_words());
        assert((0int * layers as int + 0int) * storage.record_words() == 0) by (nonlinear_arith);
        Ok(Self { storage, layers, capacity, position: 0, next_layer: 0 })
    }

    pub fn capacity(&self) -> (n: usize)
        ensures n == self.position_capacity(),
    { self.capacity }

    pub fn position(&self) -> (n: usize)
        ensures n == self.completed_positions(),
    { self.position }

    pub fn next_layer(&self) -> (n: usize)
        ensures n == self.pending_layer(),
    { self.next_layer }

    pub fn begin(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active(), final(self).written().len() == 0,
            final(self).cleared() == old(self).cleared(),
            final(self).layer_count() == old(self).layer_count(),
            final(self).position_capacity() == old(self).position_capacity(),
            final(self).record_words() == old(self).record_words(),
            final(self).completed_positions() == 0, final(self).pending_layer() == 0,
    {
        self.storage.begin();
        self.position = 0;
        self.next_layer = 0;
        assert((0int * self.layers as int + 0int) * self.storage.record_words() == 0) by (nonlinear_arith);
    }

    /// Only the next layer of the current token can be appended.
    pub fn append(&mut self, layer: usize, record: &[u32]) -> (result: Result<(), SessionError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active() == old(self).is_active(),
            final(self).layer_count() == old(self).layer_count(),
            final(self).position_capacity() == old(self).position_capacity(),
            final(self).record_words() == old(self).record_words(),
            (result is Ok) <==> (old(self).is_active()
                && old(self).completed_positions() < old(self).position_capacity()
                && layer == old(self).pending_layer() && record@.len() == old(self).record_words()),
            match result {
                Ok(()) => final(self).written() == old(self).written() + record@
                    && final(self).completed_positions() ==
                        (if old(self).pending_layer() == old(self).layer_count() - 1 {
                            old(self).completed_positions() + 1
                        } else { old(self).completed_positions() })
                    && final(self).pending_layer() ==
                        (if old(self).pending_layer() == old(self).layer_count() - 1 {
                            0
                        } else { old(self).pending_layer() + 1 }),
                Err(_) => final(self).written() == old(self).written()
                    && final(self).completed_positions() == old(self).completed_positions()
                    && final(self).pending_layer() == old(self).pending_layer(),
            },
    {
        if self.position == self.capacity { return Err(SessionError::Full); }
        if layer != self.next_layer { return Err(SessionError::InvalidRecord); }
        let ghost old_position = self.position as int;
        let ghost old_layer = self.next_layer as int;
        let ghost layers = self.layers as int;
        let ghost width = self.storage.record_words();
        let ghost capacity = self.capacity as int;
        assert((old_position * layers + old_layer + 1) * width <= capacity * layers * width) by (nonlinear_arith)
            requires old_position < capacity, old_layer < layers, 0 < layers, 0 < width;
        assert(width <= self.storage.capacity_words() - self.storage.written().len()) by (nonlinear_arith)
            requires (old_position * layers + old_layer + 1) * width <= capacity * layers * width,
                self.storage.capacity_words() == capacity * layers * width,
                self.storage.written().len() == (old_position * layers + old_layer) * width;
        match self.storage.append(record) {
            Ok(()) => (), Err(e) => return Err(e),
        }
        if self.next_layer == self.layers - 1 {
            self.position += 1;
            self.next_layer = 0;
            assert((old_position + 1) * layers * width == (old_position * layers + old_layer) * width + width) by (nonlinear_arith)
                requires old_layer == layers - 1;
        } else {
            self.next_layer += 1;
            assert((old_position * layers + old_layer + 1) * width == (old_position * layers + old_layer) * width + width) by (nonlinear_arith);
        }
        Ok(())
    }

    pub fn read(&self, layer: usize, position: usize, channel: usize) -> (result: Result<u32, SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active() && layer < self.layer_count()
                && position < self.position_capacity() && channel < self.record_words()
                && (position as int * self.layer_count() + layer) * self.record_words() + channel < self.written().len()),
            match result {
                Ok(word) => word == self.written()[(position as int * self.layer_count() + layer) * self.record_words() + channel],
                Err(_) => true,
            },
    {
        if layer >= self.layers { return Err(SessionError::InvalidRecord); }
        if position >= self.capacity { return Err(SessionError::Uninitialized); }
        let ghost cap = self.capacity as int;
        let ghost layers = self.layers as int;
        let ghost width = self.storage.record_words();
        assert(position as int * layers + layer < cap * layers * width) by (nonlinear_arith)
            requires position < cap, layer < layers, layers > 0, width > 0;
        let base = match position.checked_mul(self.layers) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        let record = match base.checked_add(layer) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        self.storage.read(record, channel)
    }

    /// Borrow a complete layer record, tied to this immutable cache borrow.
    /// Its contents are exactly the K/V words appended for this request and token.
    pub fn record<'b>(&'b self, layer: usize, position: usize)
        -> (result: Result<&'b [u32], SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active() && layer < self.layer_count()
                && position < self.position_capacity()
                && (position as int * self.layer_count() + layer + 1) * self.record_words() <= self.written().len()),
            match result {
                Ok(words) => words@ == self.written().subrange(
                    (position as int * self.layer_count() + layer) * self.record_words(),
                    (position as int * self.layer_count() + layer + 1) * self.record_words()),
                Err(_) => true,
            },
    {
        if layer >= self.layers { return Err(SessionError::InvalidRecord); }
        if position >= self.capacity { return Err(SessionError::Uninitialized); }
        let ghost cap = self.capacity as int;
        let ghost layers = self.layers as int;
        let ghost width = self.storage.record_words();
        assert(position as int * layers + layer < cap * layers * width) by (nonlinear_arith)
            requires position < cap, layer < layers, layers > 0, width > 0;
        let first_layer = match position.checked_mul(self.layers) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        let record_index = match first_layer.checked_add(layer) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        self.storage.record(record_index)
    }

    /// Clears every backing word, including records not used in this request.
    pub fn finish(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), !final(self).is_active(), final(self).written().len() == 0,
            final(self).cleared(), final(self).layer_count() == old(self).layer_count(),
            final(self).position_capacity() == old(self).position_capacity(),
            final(self).record_words() == old(self).record_words(),
            final(self).completed_positions() == 0, final(self).pending_layer() == 0,
    {
        self.storage.finish();
        self.position = 0;
        self.next_layer = 0;
        assert((0int * self.layers as int + 0int) * self.storage.record_words() == 0) by (nonlinear_arith);
    }
}
}
