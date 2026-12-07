// The private owner supplies the client's fixed 65-byte prompt envelope.
fn read_request() -> Result<[u8; v3_wire::REQUEST_BYTES], String> {
    use zeroize::Zeroizing;
    let mut record = Zeroizing::new([0u8; 65]);
    io::stdin().lock().read_exact(record.as_mut_slice()).map_err(|e| e.to_string())?;
    let length = usize::from(record[0]);
    let bounded = length <= v3_prompt::INPUT_BYTES;
    let mut template = Zeroizing::new([0u8; 136]);
    template[17..81].copy_from_slice(&record[1..]);
    let mut ids = Zeroizing::new([0; v3_prompt::PREFILL_SLOTS]);
    let selected = if bounded { length } else { 0 };
    let result = v3_prompt::prepare_padded_read(&mut template, selected, &mut ids);
    let accepted = bounded & result.is_ok();
    let mut request = [0u8; v3_wire::REQUEST_BYTES];
    v3_wire::encode_request(&ids, result.unwrap_or(0) as u32, &mut request);
    let mask = core::hint::black_box(0u8.wrapping_sub(accepted as u8));
    for byte in &mut request {
        *byte &= mask;
    }
    Ok(request)
}
