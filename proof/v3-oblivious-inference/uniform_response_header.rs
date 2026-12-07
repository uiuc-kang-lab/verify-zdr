// Staged inside records.rs. Both length guards concern the received frame.
#[inline(never)]
pub fn validate_response(bytes: &[u8], expected_id: &[u8; 8], maximum: usize) -> (status: Option<u8>)
    ensures
        status.is_some() == response_valid(bytes@, expected_id@, maximum),
        match status {
            Some(s) => s == bytes@[9] && s <= 3
                && (s != 0 ==> bytes@.len() == RESPONSE_HEADER),
            None => !response_valid(bytes@, expected_id@, maximum),
        },
{
    if bytes.len() < RESPONSE_HEADER || bytes.len() - RESPONSE_HEADER > maximum {
        return None;
    }
    let mut same_id = true;
    let mut i = 0usize;
    while i < 8
        invariant
            i <= 8, bytes.len() >= RESPONSE_HEADER,
            same_id == (forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j+1] == expected_id@[j]),
        decreases 8 - i,
    {
        same_id = same_id & (bytes[i+1] == expected_id[i]);
        i += 1;
    }
    let code = bytes[9];
    let valid = same_id & (bytes[0] == 2)
        & (code <= 3) & ((code == 0) | (bytes.len() == RESPONSE_HEADER));
    if valid { Some(code) } else { None }
}
