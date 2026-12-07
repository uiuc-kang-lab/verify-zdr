//! Portable byte accounting and request-buffer cleanup primitives.
//!
//! A budget is an accounting input, not a measurement of peak resident or
//! protected memory. Each backend must measure its additional runtime and
//! paging requirements and supply appropriate headroom. Allocating a
//! `SecretBuffer` does not place it inside a TEE: the trusted service must use
//! these buffers only from within its selected platform's protected boundary.

use core::fmt;
use zeroize::{Zeroize, Zeroizing};

/// Clear every initialized byte while preserving the slice's length and address.
///
/// This is the shared native operation for explicit byte-slice cleanup. It
/// retains `zeroize`'s volatile writes and compiler fence; native execution and
/// compiled preservation still require their own proof. Spare allocation
/// capacity, other copies and cleanup after abort are outside this operation.
#[inline(never)]
pub fn clear_bytes(bytes: &mut [u8]) {
    bytes.zeroize();
}

/// Bytes occupied by the current FP32 Qwen model's weights.
pub const QWEN_WEIGHTS_BYTES: usize = 2_384_199_680;

/// Bytes occupied by the current Qwen KV cache at the initial token limit.
pub const QWEN_KV_BYTES: usize = 469_762_048;

/// Non-overlapping byte allowances for a single trusted service instance.
///
/// Populate every category from the actual backend and inference configuration.
/// The model constants alone do not establish a minimum machine or enclave size.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MemoryBudget {
    pub weights: usize,
    pub kv: usize,
    pub tokenizer: usize,
    pub scratch: usize,
    pub stacks: usize,
    pub runtime: usize,
    pub staging: usize,
    pub headroom: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BudgetError {
    /// The requested sum cannot be represented on this target.
    Overflow,
    /// The requested sum is representable but exceeds the supplied capacity.
    InsufficientCapacity { required: usize, capacity: usize },
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => f.write_str("memory budget overflows target address size"),
            Self::InsufficientCapacity { required, capacity } => write!(
                f,
                "memory budget requires {required} bytes, capacity is {capacity} bytes"
            ),
        }
    }
}

impl std::error::Error for BudgetError {}

impl MemoryBudget {
    /// Sum all byte allowances without wrapping.
    pub fn total(&self) -> Result<usize, BudgetError> {
        [
            self.weights,
            self.kv,
            self.tokenizer,
            self.scratch,
            self.stacks,
            self.runtime,
            self.staging,
            self.headroom,
        ]
        .into_iter()
        .try_fold(0usize, |total, bytes| {
            total.checked_add(bytes).ok_or(BudgetError::Overflow)
        })
    }

    /// Return the checked total if it fits within `capacity` bytes.
    ///
    /// This checks accounting only. It does not reserve memory or establish
    /// that a platform can provide or protect the requested capacity.
    pub fn check_capacity(&self, capacity: usize) -> Result<usize, BudgetError> {
        let required = self.total()?;
        if required > capacity {
            Err(BudgetError::InsufficientCapacity { required, capacity })
        } else {
            Ok(required)
        }
    }
}

/// A fixed-length, initially zeroed, uniquely owned request buffer.
///
/// Contents are redacted from `Debug` output and explicitly overwritten by
/// `clear` and on normal drop. The allocation cannot be resized through this
/// interface; callers can borrow its initialized contents as a slice.
///
/// This is software clearing, not a physical-erasure claim. Copies created by
/// callers, compiler spills, registers, backend snapshots, and abrupt process
/// termination or abort are outside this type's cleanup guarantee. In
/// particular, abort does not run Rust destructors. Platform memory protection
/// and teardown remain necessary even when this type is used.
pub struct SecretBuffer {
    bytes: Zeroizing<Vec<u8>>,
}

impl SecretBuffer {
    /// Allocate exactly `len` initialized bytes, all initially zero.
    ///
    /// Call only after applying the service's request and memory limits.
    /// Allocation failure follows the allocator's normal failure behavior;
    /// this constructor does not turn allocation failure into a recoverable
    /// service error.
    pub fn new(len: usize) -> Self {
        Self {
            bytes: Zeroizing::new(vec![0; len]),
        }
    }

    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        self.bytes.as_mut_slice()
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Overwrite the initialized contents while preserving length for reuse.
    pub fn clear(&mut self) {
        // Zeroize the slice: Vec::zeroize may truncate the vector.
        clear_bytes(self.bytes.as_mut_slice());
    }
}

impl fmt::Debug for SecretBuffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretBuffer")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_slice_clear_preserves_guards_and_slice_identity() {
        for len in [0, 1, 7, 8, 9, 32, 33, 64] {
            let mut storage = [0xa5; 80];
            let selected = &mut storage[4..4 + len];
            let address = selected.as_ptr();
            clear_bytes(selected);
            assert_eq!(selected.len(), len);
            assert_eq!(selected.as_ptr(), address);
            assert!(selected.iter().all(|&byte| byte == 0));
            assert_eq!(&storage[..4], &[0xa5; 4]);
            assert!(storage[4 + len..].iter().all(|&byte| byte == 0xa5));
        }
    }

    #[test]
    fn budget_sums_every_category_and_accepts_exact_capacity() {
        let budget = MemoryBudget {
            weights: 1,
            kv: 2,
            tokenizer: 3,
            scratch: 4,
            stacks: 5,
            runtime: 6,
            staging: 7,
            headroom: 8,
        };
        assert_eq!(budget.total(), Ok(36));
        assert_eq!(budget.check_capacity(36), Ok(36));
        assert_eq!(budget.check_capacity(37), Ok(36));
        assert_eq!(
            budget.check_capacity(35),
            Err(BudgetError::InsufficientCapacity {
                required: 36,
                capacity: 35,
            })
        );
    }

    #[test]
    fn overflowing_budget_is_distinct_from_insufficient_capacity() {
        let budget = MemoryBudget {
            weights: usize::MAX,
            headroom: 1,
            ..MemoryBudget::default()
        };
        assert_eq!(budget.total(), Err(BudgetError::Overflow));
        assert_eq!(
            budget.check_capacity(usize::MAX),
            Err(BudgetError::Overflow)
        );
        assert_eq!(budget.check_capacity(0), Err(BudgetError::Overflow));
    }

    #[test]
    fn zero_budget_fits_zero_capacity() {
        assert_eq!(MemoryBudget::default().check_capacity(0), Ok(0));
    }

    #[test]
    fn clearing_poisoned_buffer_preserves_its_length_and_allocation() {
        let mut buffer = SecretBuffer::new(64);
        assert_eq!(buffer.as_slice(), &[0; 64]);
        assert!(!buffer.is_empty());
        let allocation = buffer.as_slice().as_ptr();
        buffer.as_mut_slice().fill(0xa5);
        buffer.clear();
        assert_eq!(buffer.len(), 64);
        assert_eq!(buffer.as_slice(), &[0; 64]);
        assert_eq!(buffer.as_slice().as_ptr(), allocation);
        // Reuse cannot observe the preceding request's poisoned bytes.
        buffer.as_mut_slice()[0] = 1;
        assert_eq!(buffer.as_slice()[1..], [0; 63]);
    }

    #[test]
    fn empty_buffer_can_be_cleared() {
        let mut buffer = SecretBuffer::new(0);
        buffer.clear();
        assert!(buffer.is_empty());
        assert_eq!(buffer.len(), 0);
        assert_eq!(buffer.as_slice(), &[]);
    }

    #[test]
    fn debug_reports_length_but_redacts_contents() {
        let mut buffer = SecretBuffer::new(9);
        buffer.as_mut_slice().copy_from_slice(b"sensitive");
        assert_eq!(format!("{buffer:?}"), "SecretBuffer { len: 9, .. }");
        buffer.as_mut_slice().fill(0xa5);
        assert_eq!(format!("{buffer:?}"), "SecretBuffer { len: 9, .. }");
    }
}
