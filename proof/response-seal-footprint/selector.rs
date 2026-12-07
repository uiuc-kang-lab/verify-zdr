//! Public length calculation on the supplied stores for one certified invocation.
use super::Store;
#[cfg(verus_keep_ghost)]
use super::{confined, covered, hits, precise, touched};
use vstd::prelude::*;

verus! {

pub enum WindowEnd { CopyReturned, Stopped }

pub struct Lengths {
    pub body: u32,
    pub ciphertext: u32,
}

pub struct Extent {
    bounds: Option<(u64, u128)>,
    trace: Ghost<Seq<Store>>,
}

impl Extent {
    pub closed spec fn rows(&self) -> Seq<Store> { self.trace@ }
    pub closed spec fn span(&self) -> Option<(u64, u128)> { self.bounds }

    pub open spec fn valid(&self) -> bool {
        match self.span() {
            None => self.rows().len() == 0,
            Some((lo, hi)) => {
                &&& lo < hi
                &&& confined(self.rows(), lo as int, hi as int)
                &&& touched(self.rows(), lo as int) && touched(self.rows(), hi - 1)
            },
        }
    }

    pub fn new() -> (s: Self)
        ensures s.valid(), s.rows().len() == 0, s.span().is_none(),
    {
        Self { bounds: None, trace: Ghost(Seq::empty()) }
    }

    /// The exclusive end can be 2^64 when the last byte is at u64::MAX.
    pub fn observe(&mut self, address: u64, width: u8)
        requires old(self).valid(), width > 0,
        ensures final(self).valid(),
            final(self).rows() == old(self).rows().push(Store { address: address as int, width: width as nat }),
    {
        let end = address as u128 + width as u128;
        let (lower, upper) = match self.bounds {
            Some((lo, hi)) => (if lo < address { lo } else { address }, if hi > end { hi } else { end }),
            None => (address, end),
        };
        let ghost s = self.rows();
        let ghost row = Store { address: address as int, width: width as nat };
        let ghost next = s.push(row);
        proof {
            assert(next[s.len() as int] == row);
            assert forall|i: int| 0 <= i < next.len() implies
                lower <= #[trigger] next[i].address && next[i].address + next[i].width <= upper by {
                if i < s.len() {
                    let (lo, hi) = self.span().unwrap();
                    assert(self.span().is_some());
                    assert(s[i].address >= lo && s[i].address + s[i].width <= hi);
                }
            }
            if lower < address {
                let k = choose|k: int| 0 <= k < s.len() && #[trigger] hits(s[k], lower as int);
                assert(hits(next[k], lower as int));
            } else {
                assert(hits(next[s.len() as int], lower as int));
            }
            if upper > end {
                let k = choose|k: int| 0 <= k < s.len() && #[trigger] hits(s[k], upper - 1);
                assert(hits(next[k], upper - 1));
            } else {
                assert(hits(next[s.len() as int], upper - 1));
            }
            assert(touched(next, lower as int) && touched(next, upper - 1));
            self.trace = Ghost(next);
        }
        self.bounds = Some((lower, upper));
    }

    /// The caller supplies the completed, attributed copy under the fixed public policy.
    /// The bounds alone cannot authenticate that event or its publication time.
    pub fn finish(self, event: WindowEnd) -> (answer: Option<Lengths>)
        requires self.valid(),
        ensures (self.span().is_none() || event is Stopped) ==> answer.is_none(),
            event is CopyReturned ==> (self.span() matches Some((lo, hi)) ==> ({
                let width = hi - lo;
                &&& answer.is_some() == (10 <= width <= 61450)
                &&& answer matches Some(n) ==> n.body == width - 10 && n.ciphertext == width + 16
            })),
            forall|base: int, length: nat| event is CopyReturned && 10 <= length <= 61450
                && #[trigger] confined(self.rows(), base, base + length) && covered(self.rows(), base, base + length)
                ==> answer == Some(Lengths { body: (length - 10) as u32, ciphertext: (length + 16) as u32 }),
    {
        proof {
            assert forall|base: int, length: nat| event is CopyReturned && 10 <= length <= 61450
                && #[trigger] confined(self.rows(), base, base + length) && covered(self.rows(), base, base + length)
                implies self.span().is_some() && self.span().unwrap().0 == base && self.span().unwrap().1 == base + length by {
                precise(self.rows(), base, base + length, base);
                precise(self.rows(), base, base + length, base + length - 1);
                let first = choose|i: int| 0 <= i < self.rows().len() && #[trigger] hits(self.rows()[i], base);
                let last = choose|i: int| 0 <= i < self.rows().len() && #[trigger] hits(self.rows()[i], base + length - 1);
                let (lo, hi) = self.span().unwrap();
                assert(self.span().is_some());
                assert(lo <= self.rows()[first].address);
                assert(self.rows()[last].address + self.rows()[last].width <= hi);
                precise(self.rows(), base, base + length, lo as int);
                precise(self.rows(), base, base + length, hi - 1);
            }
        }
        if matches!(event, WindowEnd::Stopped) { return None; }
        let Some((lo, hi)) = self.bounds else { return None; };
        let width = hi - lo as u128;
        if width < 10 || width > 61450 {
            None
        } else {
            Some(Lengths { body: (width - 10) as u32, ciphertext: (width + 16) as u32 })
        }
    }
}
}
