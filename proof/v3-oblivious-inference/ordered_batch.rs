//! Consume every part of every public byte slot in the formatted client.
use super::{byte_slots, pack, scan_all, Batch, EMPTY, TEMPLATE_BYTES, TokenizerError};
use super::super::combining;
#[path = "fixed_order.rs"]
mod fixed_order;

struct Ordered([u64; 165]);

impl Drop for Ordered {
    fn drop(&mut self) {
        self.0.fill(0);
        core::hint::black_box(&self.0);
    }
}

#[inline(never)]
pub(crate) fn formatted(bytes: &[u8; TEMPLATE_BYTES + 3], length: usize, chars: &mut [u32])
    -> Result<usize, TokenizerError>
{
    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);
    pack(bytes, length, &mut batch);
    scan_all(&mut batch);
    let mut ordered = Ordered([0; 165]);
    let mut used = 0usize;
    let mut overflow = false;
    for slot in &batch.0 {
        for (index, &cp) in slot.parts.iter().enumerate() {
            let present = (slot.scalar != byte_slots::INACTIVE) & (index < slot.length as usize);
            let (next, full) = fixed_order::part(&mut ordered.0, used, cp, combining(cp), present);
            overflow |= full;
            used = next;
        }
    }
    for (i, (dest, &row)) in chars.iter_mut().zip(&ordered.0).enumerate() {
        let mask = core::hint::black_box(0u32.wrapping_sub((i < used) as u32));
        *dest ^= ((*dest ^ row as u32) & mask);
    }
    if overflow || used > chars.len() { Err(TokenizerError::ScratchTooSmall) } else { Ok(used) }
}
