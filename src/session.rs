//! Request-local initialized-prefix storage for KV words or output token IDs.
//! Words preserve arbitrary f32 bit patterns without making arithmetic assumptions.
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum SessionError { Inactive, Full, Uninitialized, InvalidRecord }

/// Exclusively owns its backing memory; only initialized immutable ranges escape.
pub struct Session<'a> {
    cells: &'a mut [u32],
    used: usize,
    active: bool,
    _history: Ghost<Seq<u32>>,
}

impl<'a> Session<'a> {
    pub closed spec fn valid(&self) -> bool {
        self.used <= self.cells@.len() && (!self.active ==> self.used == 0)
            && self._history@.len() == self.used
            && forall|i: int| 0 <= i < self.used ==> self._history@[i] == #[trigger] self.cells@[i]
    }
    pub closed spec fn written(&self) -> Seq<u32> { self._history@ }
    pub closed spec fn contents(&self) -> Seq<u32> { self.cells@ }
    pub closed spec fn initialized(&self) -> int { self.used as int }
    pub closed spec fn is_active(&self) -> bool { self.active }

    pub proof fn properties(&self)
        requires self.valid(),
        ensures self.written().len() == self.initialized(),
            0 <= self.initialized() <= self.contents().len() <= usize::MAX,
            self.initialized() <= usize::MAX,
    { assert(self.cells.len() <= usize::MAX); }

    /// Construction invalidates all old contents without exposing them.
    pub fn new(cells: &'a mut [u32]) -> (s: Self)
        ensures s.valid(), s.initialized() == 0, !s.is_active(),
            s.contents().len() == old(cells)@.len(),
    {
        Self { cells, used: 0, active: false, _history: Ghost(Seq::empty()) }
    }

    /// Start or restart a request. Old contents are inaccessible, even before wipe.
    pub fn begin(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).initialized() == 0, final(self).is_active(),
            final(self).written() == Seq::<u32>::empty(),
            final(self).contents() == old(self).contents(),
    {
        self.used = 0;
        proof { self._history = Ghost(Seq::empty()); }
        self.active = true;
    }

    pub fn append(&mut self, word: u32) -> (result: Result<(), SessionError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active() == old(self).is_active(),
            final(self).contents().len() == old(self).contents().len(),
            match result {
                Ok(()) => old(self).is_active()
                    && old(self).initialized() < old(self).contents().len()
                    && final(self).initialized() == old(self).initialized() + 1
                    && final(self).written() == old(self).written().push(word)
                    && final(self).contents() == old(self).contents().update(old(self).initialized(), word),
                Err(_) => final(self).contents() == old(self).contents()
                    && final(self).written() == old(self).written()
                    && final(self).initialized() == old(self).initialized(),
            },
            (result is Ok) <==> (old(self).is_active()
                && old(self).initialized() < old(self).contents().len()),
    {
        if !self.active { return Err(SessionError::Inactive); }
        if self.used == self.cells.len() { return Err(SessionError::Full); }
        self.cells[self.used] = word;
        self.used += 1;
        proof { self._history = Ghost(self._history@.push(word)); }
        Ok(())
    }

    /// Append one complete record, or leave all state unchanged on error.
    pub fn append_record(&mut self, words: &[u32]) -> (result: Result<(), SessionError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).is_active() == old(self).is_active(),
            final(self).contents().len() == old(self).contents().len(),
            (result is Ok) <==> (old(self).is_active()
                && words@.len() <= old(self).contents().len() - old(self).initialized()),
            match result {
                Ok(()) => final(self).written() == old(self).written() + words@
                    && final(self).initialized() == old(self).initialized() + words@.len(),
                Err(_) => final(self).contents() == old(self).contents()
                    && final(self).written() == old(self).written()
                    && final(self).initialized() == old(self).initialized(),
            },
    {
        if !self.active { return Err(SessionError::Inactive); }
        if words.len() > self.cells.len() - self.used { return Err(SessionError::Full); }
        let _start = self.used;
        let mut i = 0usize;
        while i < words.len()
            invariant
                self.valid(), self.active,
                self.cells@.len() == old(self).cells@.len(),
                _start == old(self).used,
                i <= words@.len(),
                words@.len() <= self.cells@.len() - _start,
                self.used == _start + i,
                self._history@.len() == old(self)._history@.len() + i,
                forall|j: int| 0 <= j < _start ==> self._history@[j] == old(self)._history@[j],
                forall|j: int| 0 <= j < i ==> self._history@[_start + j] == words@[j],
            decreases words.len() - i,
        {
            let _result = self.append(words[i]);
            assert(_result is Ok);
            i += 1;
        }
        proof { assert(self._history@ =~= old(self)._history@ + words@); }
        Ok(())
    }

    pub fn read(&self, index: usize) -> (result: Result<u32, SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active() && index < self.initialized()),
            match result { Ok(word) => word == self.written()[index as int], Err(_) => true },
    {
        if !self.active { return Err(SessionError::Inactive); }
        if index >= self.used { return Err(SessionError::Uninitialized); }
        Ok(self.cells[index])
    }

    /// Borrow only a checked range already initialized in this request.
    /// The shared borrow prevents append, begin, and finish while the view is used.
    pub fn initialized_range<'b>(&'b self, start: usize, count: usize)
        -> (result: Result<&'b [u32], SessionError>)
        requires self.valid(),
        ensures
            (result is Ok) <==> (self.is_active()
                && start as int + count <= self.initialized()),
            match result {
                Ok(words) => words@ == self.written().subrange(start as int, start as int + count),
                Err(_) => true,
            },
    {
        if !self.active { return Err(SessionError::Inactive); }
        let end = match start.checked_add(count) {
            Some(n) => n, None => return Err(SessionError::Uninitialized),
        };
        if end > self.used { return Err(SessionError::Uninitialized); }
        let words = &self.cells[start..end];
        proof {
            assert(words@ =~= self.written().subrange(start as int, end as int));
        }
        Ok(words)
    }

    /// Explicit completion or rejection. Clears the entire capacity, including tails.
    /// Drop, process abort, and hardware erasure are outside this contract.
    pub fn finish(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), !final(self).is_active(), final(self).initialized() == 0,
            final(self).contents().len() == old(self).contents().len(),
            forall|i: int| 0 <= i < final(self).contents().len() ==> #[trigger] final(self).contents()[i] == 0,
    {
        let mut i = 0usize;
        while i < self.cells.len()
            invariant i <= self.cells@.len(),
                self.cells@.len() == old(self).cells@.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] self.cells@[j] == 0,
            decreases self.cells.len() - i,
        {
            self.cells[i] = 0;
            i += 1;
        }
        self.used = 0;
        proof { self._history = Ghost(Seq::empty()); }
        self.active = false;
    }
}
}
