mod preloaded_request_proof;

fn read_request() -> Result<[u8; v3_wire::REQUEST_BYTES], String> {
    use zeroize::Zeroizing;
    let mut record = Zeroizing::new([0u8; 65]);
    io::stdin().lock().read_exact(record.as_mut_slice()).map_err(|e| e.to_string())?;
    let mut template = Zeroizing::new([0u8; 136]);
    let mut ids = Zeroizing::new([0u32; v3_prompt::PREFILL_SLOTS]);
    let mut request = [0u8; v3_wire::REQUEST_BYTES];
    preloaded_request_proof::prepare(&record, &mut request, &mut template, &mut ids);
    Ok(request)
}
