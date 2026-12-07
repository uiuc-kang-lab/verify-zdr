//! Bounded client phase. Pack scalars first, then sweep every public slot.
use super::{decomposition_scan::scan, push_ordered, TokenizerError, DECOMPOSITIONS};
use crate::v3_prompt::TEMPLATE_BYTES;

#[derive(Clone, Copy)]
#[repr(C)]
struct Slot {
    scalar: u32,
    length: u32,
    parts: [u32; 4],
}

const EMPTY: Slot = Slot { scalar: 0, length: 0, parts: [0; 4] };
struct Batch([Slot; TEMPLATE_BYTES]);

impl Drop for Batch {
    fn drop(&mut self) {
        self.0.fill(EMPTY);
        core::hint::black_box(&self.0);
    }
}

#[inline(never)]
fn scan_all(batch: &mut Batch) {
    for slot in &mut batch.0 {
        slot.length = scan(DECOMPOSITIONS, slot.scalar, &mut slot.parts) as u32;
    }
}

pub(super) fn bounded(text: &str, chars: &mut [u32]) -> Result<usize, TokenizerError> {
    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);
    let mut count = 0;
    for scalar in text.chars() {
        let slot = batch.0.get_mut(count).ok_or(TokenizerError::ScratchTooSmall)?;
        slot.scalar = scalar as u32;
        count += 1;
    }
    scan_all(&mut batch);
    let mut used = 0;
    for slot in &batch.0[..count] {
        let length = slot.length as usize;
        if length > chars.len() - used {
            return Err(TokenizerError::ScratchTooSmall);
        }
        for &part in &slot.parts[..length] {
            push_ordered(part, chars, &mut used);
        }
    }
    Ok(used)
}
