//! Development ideal-port workload. Only the private driver receives these bytes.
use confined_inference::{decoder::Decoder, qwen3, v3_prompt, v3_wire};
use std::{env, fs, io::{self, Read, Write}};

fn prepare(path: &str) -> Result<[u8; v3_wire::RESPONSE_BYTES], String> {
    let request = read_request()?;
    let weights = fs::read(path).map_err(|e| e.to_string())?;
    let capacity = v3_prompt::PREFILL_SLOTS + 2;
    let plan = qwen3::workspace_plan(capacity, 2, usize::MAX).ok_or("workspace")?;
    let mut cache = vec![0; plan.cache_words];
    let mut logits = vec![0.0; qwen3::VOCAB];
    let mut decoder = Decoder::from_bf16_bytes(&weights, &mut cache, capacity)
        .map_err(|e| format!("{e:?}"))?;
    let mut record = [0; v3_wire::RESPONSE_BYTES];
    v3_wire::evaluate(&mut decoder, &mut logits, &request, &mut record, &mut || false);
    Ok(record)
}

#[cfg(target_os = "linux")]
fn standby(weights_path: &str, prompt_path: &str, grant_path: &str, retirement: Option<&str>) -> Result<(),String> {
    // The supervisor starts one process for one epoch, before launching the relay.
    let weights = fs::read(weights_path).map_err(|e| e.to_string())?;
    let capacity = v3_prompt::PREFILL_SLOTS + 2;
    let plan = qwen3::workspace_plan(capacity,2,usize::MAX).ok_or("workspace")?;
    let mut cache = vec![0;plan.cache_words];
    let mut logits = vec![0.0;qwen3::VOCAB];
    let mut decoder = Decoder::from_bf16_bytes(&weights,&mut cache,capacity).map_err(|e| format!("{e:?}"))?;
    let mut grant = fs::OpenOptions::new().read(true).write(true).open(grant_path).map_err(|e| e.to_string())?;
    let retirement = retirement.map(|path| fs::OpenOptions::new().read(true).write(true).open(path))
        .transpose().map_err(|e| e.to_string())?;
    // The designated public retirement read is independent of inference.
    // The supervisor witnesses it before admitting this epoch.
    let retirement = retirement.map(|mut port| {
        std::thread::Builder::new().name("v3-retire".into()).spawn(move || {
            let mut command = [0];
            port.read_exact(&mut command).map_err(|e| e.to_string())?;
            if command != [2] { return Err(String::from("invalid worker retirement")); }
            Ok(())
        })
    }).transpose().map_err(|e| e.to_string())?;
    let mut prompt = fs::File::open(prompt_path).map_err(|e| e.to_string())?;
    unsafe extern "C" { fn mlockall(flags: i32) -> i32; }
    // Linux MCL_CURRENT prefaults and locks current mappings. Later tokenizer
    // allocations remain subject to the worker's separate memory cgroup.
    if unsafe { mlockall(1) } != 0 { return Err(io::Error::last_os_error().to_string()); }
    let mut output=io::stdout().lock();
    output.write_all(b"R").and_then(|_| output.flush()).map_err(|e| e.to_string())?;
    let mut signal=[0];
    grant.read_exact(&mut signal).map_err(|e| e.to_string())?;
    if signal!=[1] {return Err("invalid work grant".into());}
    let mut request = [0; v3_wire::REQUEST_BYTES];
    prompt.read_exact(&mut request).map_err(|e| e.to_string())?;
    let mut record = [0; v3_wire::RESPONSE_BYTES];
    v3_wire::evaluate(&mut decoder, &mut logits, &request, &mut record, &mut || false);
    output.write_all(&record).and_then(|_| output.flush()).map_err(|e| e.to_string())?;
    if let Some(reader) = retirement {
        reader.join().map_err(|_| String::from("retirement reader failed"))??;
    }
    Ok(())
}

// The trusted input owner prepares the same bounded token envelope as the
// client before the supervisor admits the reservation.
fn read_request() -> Result<[u8; v3_wire::REQUEST_BYTES], String> {
    let mut input = Vec::new();
    io::stdin().take(65).read_to_end(&mut input).map_err(|e| e.to_string())?;
    let mut ids = [0; v3_prompt::PREFILL_SLOTS];
    let mut request = [0; v3_wire::REQUEST_BYTES];
    if let Some(used) = std::str::from_utf8(&input).ok().and_then(|s| v3_prompt::prepare(s,&mut ids).ok()) {
        v3_wire::encode_request(&ids,used as u32,&mut request);
    }
    Ok(request)
}

fn main() -> Result<(), std::borrow::Cow<'static, str>> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        #[cfg(target_os = "linux")]
        [op,weights,prompt,grant] if op=="standby" => standby(weights,prompt,grant,None),
        #[cfg(target_os = "linux")]
        [op,weights,prompt,grant,retire] if op=="standby" => standby(weights,prompt,grant,Some(retire)),
        [op] if op=="encode-input" => io::stdout().write_all(&read_request()?).map_err(|e| e.to_string()),
        [op,path] if op=="prepare" => io::stdout().write_all(&prepare(path)?).map_err(|e| e.to_string()),
        [op] if op=="open" => {
            let mut record = [0;v3_wire::RESPONSE_BYTES];
            io::stdin().read_exact(&mut record).map_err(|e| e.to_string())?;
            let mut bytes = [0;v3_wire::DELIVERY_CAPACITY];
            let reply = v3_wire::decode_for_delivery(&record, &mut [0;2], &mut bytes);
            if reply.disposition != v3_wire::ReplyDisposition::Answer {
                return Err(std::borrow::Cow::Borrowed("no answer"));
            }
            io::stdout().write_all(&bytes[..reply.len]).map_err(|e| e.to_string())
        }
        _ => Err("expected prepare WEIGHTS or open".into()),
    }.map_err(std::borrow::Cow::Owned)
}
