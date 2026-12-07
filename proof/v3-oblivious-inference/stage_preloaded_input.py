"""Install fixed-size local stdin records on the staged stack-latch client."""


def install(dest):
    path = dest / "tee/nitro/src/bin/client.rs"
    src = path.read_text()
    changes = [
        ("struct ClientOutput<W>(W);", '''// Both local owners preload one length byte and 64 payload bytes. Keep the
// stream open for the existing cover coordination after this record.
#[inline(never)]
fn read_preloaded(input: &mut impl Read) -> std::io::Result<PromptInput> {
    let mut record = Zeroizing::new([0u8; 65]);
    input.read_exact(record.as_mut_slice())?;
    let filled = usize::from(record[0]);
    if filled > 64 { return Err(std::io::Error::other("input too large")); }
    let mut template = Box::new(Zeroizing::new([0u8; 136]));
    template[17..81].copy_from_slice(&record[1..]);
    Ok(PromptInput { template, filled })
}

struct ClientOutput<W>(W);'''),
        ("read_prompt(unbuffered(&std::io::stdin())?)?", "read_preloaded(&mut unbuffered(&std::io::stdin())?)?"),
        ('    owner.write_all(b"P")?;', '    let mut input = read_preloaded(&mut owner)?;\n    owner.write_all(b"P")?;'),
        ('    let mut input = read_prompt(b"hello".as_slice())?;\n', ''),
    ]
    if "public_notification::dispatcher::ReleaseSlot::new()" not in src:
        raise ValueError("expected the stack-latch client")
    for old, new in changes:
        if src.count(old) != 1:
            raise ValueError(f"unexpected staged client at {old}")
        src = src.replace(old,new)
    path.write_text(src)


def install_early_cutoff(dest):
    root = dest / "tee/nitro/src/bin"
    release = root / "request_release/mod.rs"
    marker = "    pub fn after_authentication()"
    method = '''    #[inline(never)]
    pub fn check_entry_window(&self) -> io::Result<()> {
        let deadline: u64 = std::env::var("V3_CHECKPOINT_MONOTONIC_NS").ok()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| io::Error::other("missing public checkpoint"))?;
        // Compare the normalized absolute wait target without nanosecond overflow.
        let cutoff = ((deadline / 1_000_000_000) as i64, (deadline % 1_000_000_000) as i64);
        if (self.0.tv_sec, self.0.tv_nsec) >= cutoff {
            self.wait()?;
            return Err(io::Error::other("checkpoint already passed"));
        }
        Ok(())
    }

'''
    client = root / "client.rs"
    arm = "    let release = request_release::RequestRelease::after_authentication()?;"
    code, clock = client.read_text(), release.read_text()
    if code.count(arm)!=1 or clock.count(marker)!=1 or "fn read_preloaded(" not in code:
        raise ValueError("expected fixed-input client and authenticated wait target")
    release.write_text(clock.replace(marker,method+marker))
    client.write_text(code.replace(arm,arm+"\n    release.check_entry_window()?;"))
