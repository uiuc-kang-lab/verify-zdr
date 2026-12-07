// Included in the staged channel module to keep the authenticated prefix private.
impl Response {
    pub fn from_padded_adapter_parts(storage: SecretBuffer, code: u8, used: usize) -> Result<Self, Error> {
        let representable = (code <= 3)
            & (used >= RESPONSE_HEADER)
            & (used <= storage.len())
            & ((code == 0) | (used == RESPONSE_HEADER));
        if !representable {
            return Err(Error::Protocol);
        }
        let status = match code {
            0 => ResponseStatus::Complete,
            1 => ResponseStatus::Rejected,
            2 => ResponseStatus::Cancelled,
            _ => ResponseStatus::Failed,
        };
        Ok(Self { storage, status, used })
    }

    /// For an exact-width body, copy the authenticated bytes into the caller's
    /// fixed workspace. All other logical lengths produce an all-zero record.
    #[inline(never)]
    pub fn copy_fixed_body<const N: usize>(&self, out: &mut [u8; N]) -> bool {
        let backing = &self.storage.as_slice()[RESPONSE_HEADER..];
        let source = backing.first_chunk::<N>().unwrap_or(&[0u8; N]);
        let exact = self.used - RESPONSE_HEADER == N;
        let mask = core::hint::black_box(0u8.wrapping_sub(exact as u8));
        for (to, from) in out.iter_mut().zip(source) {
            *to = *from & mask;
        }
        exact
    }
}
